import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s32480 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309929) (lf 111063023042628) (lf 155653)) (node (lf 1026915284114751620) (lf 954848888546885656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714383) (lf 116554675683380) (lf 16040714383) (lf 16040714383)) (node (lf 2007157) (lf 9002956938666584981512) (lf 2007157) (lf 2007157))) (node (node (lf 92368171745412) (lf 136352529055768) (lf 1098989367538319434) (lf 92368171745412)) (node (lf 8633913991695816810658) (lf 9150359765465805717532) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1794139) (lf 860285395295158292) (lf 1794139) (lf 1794139)) (node (lf 16712016057) (lf 8117513229723985657876) (lf 16712016057) (lf 16712016057))) (node (node (lf 1812111379) (lf 837765199141748782) (lf 1812111379) (lf 1812111379)) (node (lf 1089971177395601554) (lf 7822203205952626606120) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1925351) (lf 1098983324385181746) (lf 1925351) (lf 1925351)) (node (lf 1056865) (lf 1044925280752042020) (lf 1056865) (lf 1056865))) (node (node (lf 14698373275) (lf 1135043458626453624) (lf 14698373275) (lf 14698373275)) (node (lf 11658900732827557789724) (lf 1080958476085690412) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 1117024664621449384) (lf 738665110243147784) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3227955) (lf 8117477213021594533930) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1597587) (lf 3375481) (lf 1098989372101787722) (lf 1597587)) (node (lf 127005875364007) (lf 954857684640038936) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605092925651) (lf 1135009369000837178) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664576213) (lf 738671709997269012) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13624369291) (lf 774711497837576227) (lf 13624369291) (lf 13624369291)) (node (lf 11611226276) (lf 85768349843484) (lf 11611226276) (lf 11611226276)) (node (lf 1810525) (lf 105014366863396) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 765702099828031524) (lf 2072701) (lf 2072701))) (node (node (lf 15944596496403) (lf 117660831105076) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424633258023) (lf 9298113868637915480104) (lf 65424633258023) (lf 65424633258023)) (node (lf 7315693637) (lf 115461539381316) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 8560090982201348735014) (lf 3178761) (lf 3178761))) (node (node (lf 10551960966120767406094) (lf 756683905725431824) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 5704818693) (lf 9298140892434703007788) (lf 5704818693) (lf 5704818693)) (node (lf 8389500973) (lf 9002758780282980319240) (lf 8389500973) (lf 8389500973)) (node (lf 3178821) (lf 127555697705008) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617319431) (lf 878287698908119056) (lf 990902974870536260) (lf 2617319431)) (node (lf 57727112224777) (lf 131948911951896) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327672045589) (lf 9298239993616737894484) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986896951) (lf 990873288056373268) (lf 7986896951) (lf 7986896951))) (node (node (lf 3154255887) (lf 1135014319756378152) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 1134992876326420508) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725987057693) (lf 1044940128051331110) (lf 68725987057693) (lf 68725987057693)) (node (lf 140754468896988) (lf 8117369123332002562084) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 116558702747794) (lf 954870335869190202) (lf 116558702747794) (lf 116558702747794)) (node (lf 136901614297257) (lf 837764092583641132) (lf 136901614297257) (lf 136901614297257)) (node (lf 16577798375) (lf 1044946177043005514) (lf 16577798375) (lf 16577798375)) (node (lf 3490073) (lf 8560181054193896308774) (lf 3490073) (lf 3490073))) (node (node (lf 270365) (lf 6715398548333900709904) (lf 270365) (lf 270365)) (node (lf 57729259987013) (lf 8855274920576303972398) (lf 57729259987013) (lf 57729259987013)) (node (lf 8855513644349823500462) (lf 1098953083654111240) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3457359) (lf 990902974870536240) (lf 3457359) (lf 3457359)))) (node (node (node (lf 40133852209159) (lf 107212852920344) (lf 8560199086184591867974) (lf 40133852209159)) (node (lf 1044928033423917192) (lf 6862945485923151052828) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12618104422856248672278) (lf 105012487651336) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1693423836756607080) (lf 1098979474081218580) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 26940249612297) (lf 94568939520044) (lf 26940249612297) (lf 26940249612297)) (node (lf 62125695639569) (lf 774711498374479912) (lf 62125695639569) (lf 62125695639569)) (node (lf 778319) (lf 12818350128) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 90167201792036) (lf 2023663) (lf 2023663))) (node (node (lf 1261025489527685128) (lf 981901280086278228) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1126004372998078618) (lf 819749696624312364) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 108807751488355205487820840) (lf 6124985639985762959368) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211559) (lf 1044928579018031146) (lf 3211559) (lf 3211559))) (node (node (lf 1400995) (lf 954842291477479440) (lf 1400995) (lf 1400995)) (node (lf 1053962173196812426) (lf 102259413696564) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255348851) (lf 990866690986770440) (lf 8255348851) (lf 8255348851)) (node (lf 3539291) (lf 1044936280565940274) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1106053) (lf 3260781) (lf 12348915780) (lf 1106053)) (node (lf 56628540203047) (lf 774711497837576216) (lf 56628540203047) (lf 56628540203047)) (node (lf 1687696) (lf 1117010363385823284) (lf 1687696) (lf 1687696)) (node (lf 68727597867093) (lf 1044909887589253128) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2885804043) (lf 783715955829489692) (lf 1044956067077619804) (lf 2885804043)) (node (lf 1417261) (lf 783712101901647900) (lf 1417261) (lf 1417261)) (node (lf 121510733439131) (lf 909832138022010900) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 990873289130475540) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570453523) (lf 963877534318641198) (lf 5570453523) (lf 5570453523)) (node (lf 3557187605) (lf 92363808997416) (lf 3557187605) (lf 3557187605)) (node (lf 1990891) (lf 122608835559494) (lf 1990891) (lf 1990891)) (node (lf 141304157634800) (lf 765703200681836582) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 2214830101) (lf 954842291477086224) (lf 2214830101) (lf 2214830101)) (node (lf 401441) (lf 8855364991469339918380) (lf 401441) (lf 401441)) (node (lf 7181262891) (lf 8560027915313891016712) (lf 7181262891) (lf 7181262891)) (node (lf 3424567) (lf 1044928579286925354) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 120958627971164) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 1080958476085461016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8929188018558074372242) (lf 9298239979323086733370) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 7748380189865518874644) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11611119755) (lf 783718705078321192) (lf 11611119755) (lf 11611119755)) (node (lf 25841409253391) (lf 6863008536317934354460) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332555816989) (lf 990896932388569124) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366109) (lf 801730896981262372) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 46731190542357) (lf 136350381572148) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 9298275998224501112872) (lf 101717107957927) (lf 101717107957927)) (node (lf 6778560549) (lf 127550328922180) (lf 6778560549) (lf 6778560549)) (node (lf 3375377) (lf 909828290939273254) (lf 3375377) (lf 3375377))) (node (node (lf 1564833) (lf 9297915697060171284496) (lf 1564833) (lf 1564833)) (node (lf 56630151028807) (lf 9150666019036560490540) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584210991) (lf 7453250292487068925960) (lf 7584210991) (lf 7584210991)) (node (lf 3293509) (lf 111055641018416) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597689991) (lf 878297594512916496) (lf 990907372917112900) (lf 9597689991)) (node (lf 101716168335525) (lf 6443040792) (lf 101716168335525) (lf 101716168335525)) (node (lf 14832804051) (lf 1135039055815114848) (lf 14832804051) (lf 14832804051)) (node (lf 16712130775) (lf 828760197903564820) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956875) (lf 107213926858796) (lf 9731956875) (lf 9731956875)) (node (lf 3288719401) (lf 954848889352650780) (lf 3288719401) (lf 3288719401)) (node (lf 8389369885) (lf 860285396771553322) (lf 8389369885) (lf 8389369885)) (node (lf 1007735) (lf 101166076166180) (lf 1007735) (lf 1007735))) (node (node (lf 1237015) (lf 1135014320964337722) (lf 1237015) (lf 1237015)) (node (lf 136351858475176) (lf 963864884029063212) (lf 136351858475176) (lf 136351858475176)) (node (lf 16040911015) (lf 1098989372571549770) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 9002920926362240368678) (lf 3391773) (lf 3391773))) (node (node (lf 6509830169) (lf 8855220860888101011472) (lf 6509830169) (lf 6509830169)) (node (lf 1477237857281687620) (lf 954858784957300782) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 70926084186217) (lf 9002812823478508863496) (lf 70926084186217) (lf 70926084186217)) (node (lf 3227987) (lf 990907372917112880) (lf 3227987) (lf 3227987)))) (node (node (node (lf 40133852274697) (lf 107214061027352) (lf 9002956972751445442630) (lf 40133852274697)) (node (lf 90068884532267570048622626) (lf 8855193845887406506012) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 14430134423) (lf 105012487815176) (lf 14430134423) (lf 14430134423)) (node (lf 16712130793) (lf 990873288056537108) (lf 16712130793) (lf 16712130793))) (node (node (lf 1225005489071464462) (lf 1080971124496269356) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 32439284441139) (lf 7600833269868454576168) (lf 32439284441139) (lf 32439284441139)) (node (lf 1585337444088922204) (lf 120959097602096) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1958079) (lf 8560181053094384680996) (lf 1958079) (lf 1958079))) (node (node (lf 6107144219) (lf 117660831187030) (lf 6107144219) (lf 6107144219)) (node (lf 483373) (lf 837764093523214380) (lf 483373) (lf 483373)) (node (lf 136905372803303) (lf 666607516205088776) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424553) (lf 101166478819370) (lf 3424553) (lf 3424553))) (node (node (lf 88253503491431971867082756) (lf 9298113855443775946768) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7315628101) (lf 1080966172666970164) (lf 7315628101) (lf 7315628101)) (node (lf 8255332403) (lf 7453376393276635529224) (lf 8255332403) (lf 8255332403)) (node (lf 3440993) (lf 1044932977064706098) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 990900782021443654) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 92365419511832) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1966224) (lf 131948912312372) (lf 1966224) (lf 1966224)) (node (lf 112434676557187077582389332) (lf 6567779561946705330196) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5033517067) (lf 107212853280796) (lf 5033517067) (lf 5033517067)) (node (lf 3020251173) (lf 9297942725255005323292) (lf 3020251173) (lf 3020251173)) (node (lf 138003407855819) (lf 1098983322371915796) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 1098959680724369428) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161191059) (lf 1135014320159031342) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412501) (lf 1116985074618105896) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990819) (lf 120959098355804) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 801731996492890150) (lf 3219847) (lf 3219847))) (node (node (lf 14832345243) (lf 6346382602065745772560) (lf 14832345243) (lf 14832345243)) (node (lf 565315) (lf 8855392013067104190508) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 747672308155727880) (lf 16846250155) (lf 16846250155)) (node (lf 3277117) (lf 1044932977064558640) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 134152767570028) (lf 4630814725)) (node (lf 26940786663461) (lf 954858784151683096) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132995625029) (lf 119853210615880) (lf 51132995625029) (lf 51132995625029)) (node (lf 1117027414004498644) (lf 765693305077186580) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 11611119749) (lf 107213658587176) (lf 11611119749) (lf 11611119749)) (node (lf 11142328842320922066958) (lf 7822257242551085383708) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8389369947) (lf 1099000915631702052) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419804) (lf 909817289648767012) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 83418980840616371656237074) (lf 107214598111286) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 135802102669479) (lf 783720897994670124) (lf 135802102669479) (lf 135802102669479)) (node (lf 134155989721252) (lf 909835989198389318) (lf 134155989721252) (lf 134155989721252)) (node (lf 3178773) (lf 891803990382641190) (lf 3178773) (lf 3178773))) (node (node (lf 1826971) (lf 6862963493724590800912) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768159698950) (lf 837765192095268910) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194343) (lf 101164196954120) (lf 16175194343) (lf 16175194343)) (node (lf 3293511) (lf 7248314416) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208351879) (lf 927848735286345744) (lf 1044956066809086020) (lf 11208351879)) (node (lf 128105521160359) (lf 1135023662652096536) (lf 128105521160359) (lf 128105521160359)) (node (lf 121510330785941) (lf 12819300447) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781975) (lf 9002812830075578630164) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222795) (lf 94568939323436) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688721) (lf 963856088607408156) (lf 62125695688721) (lf 62125695688721)) (node (lf 139103053717661) (lf 909832139498405930) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105591) (lf 1044936279626416164) (lf 2105591) (lf 2105591))) (node (node (lf 12282159251) (lf 13087014984) (lf 12282159251) (lf 12282159251)) (node (lf 8254873651) (lf 1116987273641361452) (lf 8254873651) (lf 8254873651)) (node (lf 9076870068535266164902) (lf 1044956072647655516) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522847) (lf 990883184735125542) (lf 3522847) (lf 3522847))) (node (node (lf 10805813393) (lf 79169669464080) (lf 10805813393) (lf 10805813393)) (node (lf 7181295691) (lf 9298239972726016966702) (lf 7181295691) (lf 7181295691)) (node (lf 13577380161132323242032) (lf 945857085945036808) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3391829) (lf 1044956066809086000) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760605864921497911300) (lf 13086818328) (lf 1044943972449714246) (lf 79791760605864921497911300)) (node (lf 96218878664843) (lf 774704901304713244) (lf 96218878664843) (lf 96218878664843)) (node (lf 9076798001593970114710) (lf 990896930509520904) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018101) (lf 7453376399873705295892) (lf 17249018101) (lf 17249018101))) (node (node (lf 1187983) (lf 1116999921515298860) (lf 1187983) (lf 1187983)) (node (lf 92487031301390908245950482) (lf 774711501327269928) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 942181) (lf 105015709941810) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 8117477209723059650596) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361555) (lf 119859854442586) (lf 10537361555) (lf 10537361555)) (node (lf 434221) (lf 837764095133827116) (lf 434221) (lf 434221)) (node (lf 132506789388457) (lf 8117233999950018412552) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309867) (lf 909820588183814186) (lf 3309867) (lf 3309867))) (node (node (lf 88255274414894044026257412) (lf 1116971880478933008) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1695823) (lf 6443040820) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 9002902895471056437256) (lf 16443662547) (lf 16443662547)) (node (lf 3539297) (lf 9002902918560800620594) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597575) (lf 3277173) (lf 945866984770912330) (lf 1597575)) (node (lf 100616656707719) (lf 94561490010136) (lf 100616656707719) (lf 100616656707719)) (node (lf 102158438020456222141603906) (lf 1135039055815114804) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676543674628493180980) (lf 7453223277486374420500) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1663115) (lf 107212853477404) (lf 1663115) (lf 1663115)) (node (lf 59926672416805) (lf 927827290380206108) (lf 59926672416805) (lf 59926672416805)) (node (lf 8191345281055680184474) (lf 105014366699556) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 7453232293481722200100) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161240211) (lf 107214866432052) (lf 14161240211) (lf 14161240211)) (node (lf 64324987297813) (lf 92365419773992) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852597349) (lf 134155385372788) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 945847186716229670) (lf 3293443) (lf 3293443))) (node (node (lf 990879889489084564) (lf 7822122127965194256400) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630403) (lf 8855401020266358947884) (lf 1630403) (lf 1630403)) (node (lf 8389501035) (lf 7748380183268449107976) (lf 8389501035) (lf 8389501035)) (node (lf 3473729) (lf 108863999754288) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1220741) (lf 3539327) (lf 1044943972181000260) (lf 1220741)) (node (lf 57727649128487) (lf 100059182432280) (lf 57727649128487) (lf 57727649128487)) (node (lf 46734814781461) (lf 981901273442500692) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147507) (lf 801722100888240148) (lf 8121147507) (lf 8121147507))) (node (node (lf 94568470151306) (lf 107213658783784) (lf 94568470151306) (lf 94568470151306)) (node (lf 855780147877691534) (lf 9297996768450533867548) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 68725987057749) (lf 122607895887910) (lf 68725987057749) (lf 68725987057749)) (node (lf 140754468946164) (lf 1098968476816900132) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 117108525670547) (lf 1080971125167358006) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 8855220876281263800364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047274535) (lf 108864469827654) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 1044926379994939430) (lf 3375385) (lf 3375385))) (node (node (lf 1564815) (lf 8855211853688846254096) (lf 1564815) (lf 1564815)) (node (lf 963883583311200390) (lf 1080959575597154350) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943791) (lf 945830694041813000) (lf 16040943791) (lf 16040943791)) (node (lf 3391821) (lf 1044943972181000240) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13356032135) (lf 107212048171024) (lf 1099005860212703300) (lf 13356032135)) (node (lf 128104447385737) (lf 138546787385368) (lf 128104447385737) (lf 128104447385737)) (node (lf 16443416725) (lf 860268901815189512) (lf 16443416725) (lf 16443416725)) (node (lf 2039929) (lf 945857086750343188) (lf 2039929) (lf 2039929))) (node (node (lf 13892968591) (lf 954857689941966892) (lf 13892968591) (lf 13892968591)) (node (lf 7583703085) (lf 1116978477548699676) (lf 7583703085) (lf 7583703085)) (node (lf 138553297895580) (lf 105014769844266) (lf 138553297895580) (lf 138553297895580)) (node (lf 2056439) (lf 909817289648930852) (lf 2056439) (lf 2056439))) (node (node (lf 14429905047) (lf 113262784675918) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109979) (lf 7600878308063751618604) (lf 138001260109979) (lf 138001260109979)) (node (lf 66528037642313) (lf 127556167499880) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260709) (lf 101166478655530) (lf 3260709) (lf 3260709))) (node (node (lf 352291) (lf 1134986279256490000) (lf 352291) (lf 352291)) (node (lf 129207314800843) (lf 963870381587218484) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952553) (lf 1098979473275912200) (lf 17248952553) (lf 17248952553)) (node (lf 3490135) (lf 1099005860212703280) (lf 3490135) (lf 3490135)))) (node (node (node (lf 92918464454789) (lf 117660831105048) (lf 9002956974950468698186) (lf 92918464454789)) (node (lf 129204227498123) (lf 7822194192156302082076) (lf 129204227498123) (lf 129204227498123)) (node (lf 16644751572) (lf 860277698713649172) (lf 16644751572) (lf 16644751572)) (node (lf 16712114361) (lf 8117477200926966628372) (lf 16712114361) (lf 16712114361))) (node (node (lf 1319057) (lf 95668450787374) (lf 1319057) (lf 1319057)) (node (lf 133602945163411) (lf 783718697629237288) (lf 133602945163411) (lf 133602945163411)) (node (lf 1925349) (lf 945860937054306354) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 8117513238520078680100) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627475) (lf 136352529055840) (lf 12550627475) (lf 12550627475)) (node (lf 1024045) (lf 954857684640268332) (lf 1024045) (lf 1024045)) (node (lf 9150666052579048063144) (lf 6125057697579801018376) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3211569) (lf 7453376411968333201450) (lf 3211569) (lf 3211569))) (node (node (lf 774711505958748292) (lf 756690501989793816) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 16040714443) (lf 113256140750900) (lf 16040714443) (lf 16040714443)) (node (lf 16846315731) (lf 909801898767892488) (lf 16846315731) (lf 16846315731)) (node (lf 3309923) (lf 990889781804892210) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 155655) (lf 3342697) (lf 115461069619268) (lf 155655)) (node (lf 1368103) (lf 85768349646872) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 1080980466318344244) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867123) (lf 8560280116893024223240) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 92368641532038) (lf 138551552344088) (lf 9003002015344788996178) (lf 92368641532038)) (node (lf 8633859947400709554314) (lf 9297933718055750565916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51133398278219) (lf 105015709696020) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360888) (lf 8560235087493820203028) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3422724115) (lf 878304193596047406) (lf 3422724115) (lf 3422724115)) (node (lf 1089973376418857106) (lf 8855220874082240544808) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1990887) (lf 12819300420) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 9003056033251550101540) (lf 17249050873) (lf 17249050873))) (node (node (lf 8043618171440365453450) (lf 702640708586242064) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564859) (lf 1116987273641525292) (lf 1564859) (lf 1564859)) (node (lf 1925227) (lf 7305649318299359805448) (lf 1925227) (lf 1925227)) (node (lf 3326259) (lf 8560199070791429079082) (lf 3326259) (lf 3326259)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 115461069832274) (lf 7158066364012550996100)) (node (lf 127005338427527) (lf 963864884028997656) (lf 127005338427527) (lf 127005338427527)) (node (lf 118211795902611) (lf 9298113878533520130106) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028069) (lf 9002749779680795328532) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624500363) (lf 774711505823563816) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 1080949679992504348) (lf 1433647) (lf 1433647)) (node (lf 53332555817045) (lf 891817740586237988) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615725) (lf 765702101170208804) (lf 8389615725) (lf 8389615725))) (node (node (lf 29138736029715) (lf 119859854393396) (lf 29138736029715) (lf 29138736029715)) (node (lf 1396180759362289702) (lf 981877084186689576) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 7315693605) (lf 120959097602116) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 801732000385220646) (lf 3211529) (lf 3211529))) (node (node (lf 1319067) (lf 756683907067609104) (lf 1319067) (lf 1319067)) (node (lf 97926681115941660810297348) (lf 1080958476085887020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 110016824881924623630630956) (lf 765686706665242632) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3195205) (lf 12348915760) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764803079) (lf 878294295977984016) (lf 1044946171204288580) (lf 4764803079)) (node (lf 57727649128457) (lf 138546787024920) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327135043605) (lf 1135026961187078234) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 1044916484390125588) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301739535) (lf 783720904101576748) (lf 5301739535) (lf 5301739535)) (node (lf 3288719405) (lf 927827291588378652) (lf 3288719405) (lf 3288719405)) (node (lf 8389369941) (lf 105014501408806) (lf 8389369941) (lf 8389369941)) (node (lf 1056891) (lf 8560090981101837107236) (lf 1056891) (lf 1056891))) (node (node (lf 116558232961156) (lf 107214866743354) (lf 116558232961156) (lf 116558232961156)) (node (lf 12416630952) (lf 94562832252972) (lf 12416630952) (lf 12416630952)) (node (lf 15638257863) (lf 1044946171204460618) (lf 15638257863) (lf 15638257863)) (node (lf 3522841) (lf 891803992932794406) (lf 3522841) (lf 3522841))) (node (node (lf 6509830173) (lf 6862972500923845558288) (lf 6509830173) (lf 6509830173)) (node (lf 40136939708425) (lf 9297996778346138517550) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974385) (lf 828760197098258440) (lf 1974385) (lf 1974385)) (node (lf 3490127) (lf 1044946171204288560) (lf 3490127) (lf 3490127)))) (node (node (node (lf 22541666164741) (lf 107213658325016) (lf 909835983628353606) (lf 22541666164741)) (node (lf 1044936279962468488) (lf 756690504137375772) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12618104422856248573974) (lf 860285394489851912) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775554793) (lf 891794094777991188) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10035244966473436872712) (lf 107213927219244) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 7583703057) (lf 6715389554328785485864) (lf 7583703057) (lf 7583703057)) (node (lf 1827035) (lf 108864469516336) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 1098968476817063972) (lf 2023647) (lf 2023647))) (node (node (lf 1261025489527668744) (lf 116561319559252) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1126004372998013082) (lf 8855256905078282829868) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 108807456308923179341512744) (lf 666607514862911496) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227943) (lf 93465736511530) (lf 3227943) (lf 3227943))) (node (node (lf 1466531) (lf 1080943082922901520) (lf 1466531) (lf 1466531)) (node (lf 6241738821) (lf 954865381221548084) (lf 6241738821) (lf 6241738821)) (node (lf 7852679251) (lf 1044909887320522760) (lf 7852679251) (lf 7852679251)) (node (lf 3318163) (lf 1098979476094484530) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 134152767569988) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 783718697226534936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16107815056) (lf 119853210615860) (lf 16107815056) (lf 16107815056)) (node (lf 68727597867061) (lf 9003056017858387312648) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5033287691) (lf 878297595318222876) (lf 9003056064037875679324) (lf 5033287691)) (node (lf 26941055131685) (lf 7822203199355556839452) (lf 26941055131685) (lf 26941055131685)) (node (lf 138003542139083) (lf 945860935041040404) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 9003001981259928535060) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659219) (lf 107214061436974) (lf 10134659219) (lf 10134659219)) (node (lf 7852171315) (lf 954855485616848936) (lf 7852171315) (lf 7852171315)) (node (lf 1925315) (lf 111063493705802) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 7453250308979743342630) (lf 3162371) (lf 3162371))) (node (node (lf 6241361941) (lf 79171279847440) (lf 6241361941) (lf 6241361941)) (node (lf 1056817) (lf 9150512896649229615148) (lf 1056817) (lf 1056817)) (node (lf 16040943819) (lf 738665112927502344) (lf 16040943819) (lf 16040943819)) (node (lf 3506487) (lf 1098971775352274986) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 1098999267706437724) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 1116987273641295896) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8929206032956583854226) (lf 116554675683400) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040563618513108) (lf 8560036929110215540756) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10537279621) (lf 878297596123529256) (lf 10537279621) (lf 10537279621)) (node (lf 61026049810471) (lf 7822239228152575868956) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241869909) (lf 1044940127917113380) (lf 6241869909) (lf 6241869909)) (node (lf 8389566573) (lf 101166076002340) (lf 8389566573) (lf 8389566573))) (node (node (lf 46732801155093) (lf 136352529055796) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957911) (lf 783720896652492844) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443580645) (lf 12818677828) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 990893084232089638) (lf 3457297) (lf 3457297))) (node (node (lf 1269911) (lf 6420241635954756255760) (lf 1269911) (lf 1269911)) (node (lf 98530627489893313900199942) (lf 9298239971626505338924) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960527) (lf 8560054936911655288840) (lf 7449960527) (lf 7449960527)) (node (lf 3342661) (lf 115454224400432) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134560903) (lf 107212047810576) (lf 1044950569250865220) (lf 10134560903)) (node (lf 92919941079177) (lf 113256140750872) (lf 92919941079177) (lf 92919941079177)) (node (lf 16443416787) (lf 1135043453861691488) (lf 16443416787) (lf 16443416787)) (node (lf 16712130743) (lf 801722102096216084) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956871) (lf 819749701120606252) (lf 9731956871) (lf 9731956871)) (node (lf 62125695688745) (lf 8855392004271011168284) (lf 62125695688745) (lf 62125695688745)) (node (lf 139103053766869) (lf 105015709876266) (lf 139103053766869) (lf 139103053766869)) (node (lf 974959) (lf 891813892295540772) (lf 974959) (lf 974959))) (node (node (lf 3691192343) (lf 113262784528456) (lf 3691192343) (lf 3691192343)) (node (lf 136351858475176) (lf 981879282806980652) (lf 136351858475176) (lf 136351858475176)) (node (lf 16577781959) (lf 1044950575089516626) (lf 16577781959) (lf 16577781959)) (node (lf 3359007) (lf 8560235097389424853030) (lf 3359007) (lf 3359007))) (node (node (lf 270353) (lf 9297942718657935556624) (lf 270353) (lf 270353)) (node (lf 1477237857281671176) (lf 8855392014166615818286) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 62129722695729) (lf 101164197117960) (lf 62129722695729) (lf 62129722695729)) (node (lf 3277139) (lf 1044950569250865200) (lf 3277139) (lf 3277139)))) (node (node (node (lf 40134926016521) (lf 13086654488) (lf 8560280150977884684358) (lf 40134926016521)) (node (lf 90068884478223274941366282) (lf 9150341751067296202780) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16577650887) (lf 891817738707189768) (lf 16577650887) (lf 16577650887)) (node (lf 136905775456441) (lf 1044916484390289428) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10035244966473436872712) (lf 1116987273641295907) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 63225878470707) (lf 7822194198753371848744) (lf 63225878470707) (lf 63225878470707)) (node (lf 12987084341976450695200) (lf 127556167467056) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445859000902036996286) (lf 891802893421166628) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3959644171) (lf 1080981571400237142) (lf 3959644171) (lf 3959644171)) (node (lf 483357) (lf 7600896322462261133356) (lf 483357) (lf 483357)) (node (lf 132506789404841) (lf 7305577260705321746440) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162411) (lf 909828291207708714) (lf 3162411) (lf 3162411))) (node (node (lf 88255274414894044227608610) (lf 981863890047156240) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 182525104832580) (lf 1116994970222805044) (lf 182525104832580) (lf 182525104832580)) (node (lf 7718199347) (lf 8117459179931387346952) (lf 7718199347) (lf 7718199347)) (node (lf 3473761) (lf 97863783186482) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 1044943977549987910) (lf 1138823)) (node (lf 100617059377319) (lf 1080956277062172696) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728595) (lf 136347495694388) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389300) (lf 828752501322055700) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1171595) (lf 927848736091652124) (lf 1171595) (lf 1171595)) (node (lf 59926403964965) (lf 819740897712701468) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410684874907) (lf 1099000914557960212) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 747687701318516772) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013723795) (lf 107214597963828) (lf 12013723795) (lf 12013723795)) (node (lf 3557072917) (lf 1134999473396023336) (lf 3557072917) (lf 3557072917)) (node (lf 8929278100447367282850) (lf 127556168122472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 101166210220070) (lf 3227907) (lf 3227907))) (node (node (lf 10805813397) (lf 6420169578360718196752) (lf 10805813397) (lf 10805813397)) (node (lf 581699) (lf 9150539918246993887276) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 828753600028393480) (lf 15772246187) (lf 15772246187)) (node (lf 3350935) (lf 97863783039024) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122437) (lf 3359103) (lf 909835981346619460) (lf 1122437)) (node (lf 22542605918217) (lf 95663954444312) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327672045651) (lf 136347495694408) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135041812513980628) (lf 7453250299084138692628) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 774704907479498884) (lf 927848736896958504) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 96218744414351) (lf 837755299040804892) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241869853) (lf 105014500917286) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245789) (lf 990882084149395492) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 83418980840614172431630340) (lf 927848737836482614) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 100617327796375) (lf 7822203208151649861676) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892455) (lf 945864786217418822) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 909818389160558630) (lf 3277077) (lf 3277077))) (node (node (lf 1237135) (lf 774698305577123856) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 95662343880750) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194319) (lf 74771354484744) (lf 16175194319) (lf 16175194319)) (node (lf 3342663) (lf 134148203774000) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355835527) (lf 954870333050617872) (lf 120953527566404) (lf 13355835527)) (node (lf 128104447402121) (lf 117654187327512) (lf 128104447402121) (lf 128104447402121)) (node (lf 134704470319253) (lf 12818571332) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781943) (lf 101165002424340) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706443) (lf 107213927022636) (lf 13892706443) (lf 13892706443)) (node (lf 3288703017) (lf 981870487116922908) (lf 3288703017) (lf 3288703017)) (node (lf 138553297944788) (lf 945860936517435434) (lf 138553297944788) (lf 138553297944788)) (node (lf 2105583) (lf 101166076493860) (lf 2105583) (lf 2105583))) (node (node (lf 14429642899) (lf 131954482479176) (lf 14429642899) (lf 14429642899)) (node (lf 11585104749883086422042) (lf 1135001672419278892) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1908841) (lf 120959097733212) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 1044926380263669798) (lf 3178789) (lf 3178789))) (node (node (lf 10805805200) (lf 954842291477315600) (lf 10805805200) (lf 10805805200)) (node (lf 5302214667) (lf 837769590141796404) (lf 5302214667) (lf 5302214667)) (node (lf 13577380161132323209264) (lf 990893082218823688) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3424597) (lf 120953527566384) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79791760605869319544422404) (lf 113262784528408) (lf 9003056051943247773766) (lf 79791760605869319544422404)) (node (lf 129204361732267) (lf 6715389547731715719196) (lf 129204361732267) (lf 129204361732267)) (node (lf 16711868629) (lf 1044940126038065160) (lf 16711868629) (lf 16711868629)) (node (lf 141303956283577) (lf 8560181044298291658772) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9731956873) (lf 1135001675037114412) (lf 9731956873) (lf 9731956873)) (node (lf 92487031319405306755432466) (lf 8855211866882985787432) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 942187) (lf 122607895986226) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 8560199067492894195748) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361547) (lf 1117012567442522202) (lf 10537361547) (lf 10537361547)) (node (lf 434205) (lf 8855274919476792344620) (lf 434205) (lf 434205)) (node (lf 136904835899561) (lf 8559955857719852957704) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359023) (lf 1044928579018194986) (lf 3359023) (lf 3359023))) (node (node (lf 95119098552453) (lf 1134986279256850448) (lf 95119098552453) (lf 95119098552453)) (node (lf 12322920488879339945998) (lf 131948912115764) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662515) (lf 7748542312855034740744) (lf 16443662515) (lf 16443662515)) (node (lf 3162467) (lf 8560199075189475590194) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204363) (lf 3309941) (lf 990902981044699210) (lf 1204363)) (node (lf 127005875314855) (lf 819749693805658136) (lf 127005875314855) (lf 127005875314855)) (node (lf 102158438002440724053245970) (lf 1135043453861691444) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187076642734132) (lf 7748371182666264117268) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 11476787339) (lf 1080971123422527516) (lf 11476787339) (lf 11476787339)) (node (lf 7315267629) (lf 954848888547082268) (lf 7315267629) (lf 7315267629)) (node (lf 9224371956933029675162) (lf 860285396368900132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 8560036937906308562980) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161436819) (lf 13086818356) (lf 14161436819) (lf 14161436819)) (node (lf 11363716796102272647188) (lf 1080956277062434856) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 7047258181) (lf 108864469516356) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 1044926379994775590) (lf 3326211) (lf 3326211))) (node (node (lf 270351) (lf 9297861653864642740240) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 9298122878036193493036) (lf 1663171) (lf 1663171)) (node (lf 8389533805) (lf 8117315064743311228936) (lf 8389533805) (lf 8389533805)) (node (lf 3506497) (lf 111063023042608) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1351813) (lf 13086654499) (lf 108858899480644) (lf 1351813)) (node (lf 57727112241161) (lf 4832264216) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327135158293) (lf 9298140914424935563348) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147495) (lf 101165002260500) (lf 8121147495) (lf 8121147495))) (node (node (lf 94568470102148) (lf 1080956280485314600) (lf 94568470102148) (lf 94568470102148)) (node (lf 1071961176664260774) (lf 981870486714122268) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332555767837) (lf 105014501081126) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606975708) (lf 828760198977306660) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 117108525670533) (lf 1116999922186387510) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 9150368781461153497132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7986798631) (lf 1098987173548294214) (lf 7986798631) (lf 7986798631)) (node (lf 3408153) (lf 91266713419814) (lf 3408153) (lf 3408153))) (node (node (lf 8191210140627507527822) (lf 9150359758868735950864) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035941177349128326) (lf 1116988373152989230) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911055) (lf 990866690986606600) (lf 16040911055) (lf 16040911055)) (node (lf 3359055) (lf 108858899480624) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7305658333200028598407) (lf 1080971122617221136) (lf 134148204101700) (lf 7305658333200028598407)) (node (lf 128105521160329) (lf 6346436651858344083484) (lf 128105521160329) (lf 128105521160329)) (node (lf 134705007206549) (lf 860277697908342792) (lf 134705007206549) (lf 134705007206549)) (node (lf 1693423836756623476) (lf 990893083024130068) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 7600842263877932630150) (lf 954870334929666092) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695672337) (lf 1134992876326617116) (lf 62125695672337) (lf 62125695672337)) (node (lf 794719) (lf 1098983323848310826) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 945846087204765732) (lf 2056431) (lf 2056431))) (node (node (lf 963870385950048390) (lf 1117005970372755534) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260044443) (lf 7822239236948668891180) (lf 138001260044443) (lf 138001260044443)) (node (lf 66528037642281) (lf 1099005865245966440) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309861) (lf 93463052156970) (lf 3309861) (lf 3309861))) (node (node (lf 417827) (lf 8855256889685120040976) (lf 417827) (lf 417827)) (node (lf 1053962173398212802) (lf 100062001020980) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 140753663541480) (lf 891787497708224520) (lf 140753663541480) (lf 140753663541480)) (node (lf 3359067) (lf 134148204101680) (lf 3359067) (lf 3359067)))) (node (node (node (lf 756683911430455428) (lf 119859854393368) (lf 8560280153176907939914) (lf 756683911430455428)) (node (lf 102816082649227) (lf 7895981168451274506268) (lf 102816082649227) (lf 102816082649227)) (node (lf 16644751572) (lf 860278798225293332) (lf 16644751572) (lf 16644751572)) (node (lf 17249018089) (lf 8560199058696801173524) (lf 17249018089) (lf 17249018089))) (node (node (lf 10805715081) (lf 95662008336430) (lf 10805715081) (lf 10805715081)) (node (lf 133603213598867) (lf 6715398561528040243240) (lf 133603213598867) (lf 133603213598867)) (node (lf 1990885) (lf 990896933328093234) (lf 1990885) (lf 1990885)) (node (lf 1056889) (lf 945846088949710884) (lf 1056889) (lf 1056889))) (node (node (lf 14698111123) (lf 138551552344160) (lf 14698111123) (lf 14698111123)) (node (lf 1024029) (lf 963864884029227052) (lf 1024029) (lf 1024029)) (node (lf 1080992019110461608) (lf 738665108900970504) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3244337) (lf 8560181056392919564330) (lf 3244337) (lf 3244337))) (node (node (lf 1026915284316102818) (lf 774704900767711256) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13893197967) (lf 1117005965339246644) (lf 13893197967) (lf 13893197967)) (node (lf 16846315699) (lf 9002920909869565952008) (lf 16846315699) (lf 16846315699)) (node (lf 3342691) (lf 9003001997752602951730) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 155659) (lf 3178861) (lf 120958627840068) (lf 155659)) (node (lf 30239724216359) (lf 1080949679992307736) (lf 30239724216359) (lf 30239724216359)) (node (lf 16174932113) (lf 1135023662652096564) (lf 16174932113) (lf 16174932113)) (node (lf 66528306159701) (lf 990866692060708872) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 92368641532036) (lf 774708756574732316) (lf 9003056058540317540434) (lf 92368641532036)) (node (lf 8633913990596238000266) (lf 783712100559470620) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 104576584825608357357895706) (lf 122607895740436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 9002956945263654748180) (lf 2056315) (lf 2056315))) (node (node (lf 5570207763) (lf 107214061240366) (lf 5570207763) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 9297942731852075089960) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1892547) (lf 14966784068) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 1098968476817391652) (lf 17249050865) (lf 17249050865))) (node (node (lf 1286173) (lf 774698303697911824) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 1135001672419442732) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 7453223270889304653832) (lf 7315742795) (lf 7315742795)) (node (lf 3424565) (lf 909820590465564714) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1089541) (lf 3449251) (lf 1098993770148298834) (lf 1089541)) (node (lf 6715398561535624495238) (lf 981879282806915096) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 133605361361107) (lf 9298140900131284402234) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028053) (lf 747678905225494548) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537279627) (lf 774711499381112872) (lf 10537279627) (lf 10537279627)) (node (lf 26941189349415) (lf 1116978477548339228) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510321755) (lf 909832139095752740) (lf 6510321755) (lf 6510321755)) (node (lf 8658067573) (lf 7453250307880231714852) (lf 8658067573) (lf 8658067573))) (node (node (lf 46730922074131) (lf 13087014964) (lf 46730922074131) (lf 46730922074131)) (node (lf 1396180759362289686) (lf 1134999473396383784) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 7852564549) (lf 122610311200836) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 101166210383910) (lf 3293449) (lf 3293449))) (node (node (lf 1319063) (lf 7822176171160722800656) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 1116987273641721900) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 828755799051681800) (lf 1957999) (lf 1957999)) (node (lf 3227973) (lf 134152767569968) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617368583) (lf 774708755769425936) (lf 111057922768964) (lf 2617368583)) (node (lf 10920940892388331929608) (lf 100062001020952) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12544200348022960848916) (lf 9298276025712291807322) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712130803) (lf 81371108605972) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154239499) (lf 878297596391964716) (lf 3154239499) (lf 3154239499)) (node (lf 26941189365777) (lf 9298086840443081441308) (lf 26941189365777) (lf 26941189365777)) (node (lf 6241820701) (lf 1098983323579875366) (lf 6241820701) (lf 6241820701)) (node (lf 1056887) (lf 801730900873592868) (lf 1056887) (lf 1056887))) (node (node (lf 954848892909928580) (lf 1080971125435793466) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136351858475176) (lf 927836086473228332) (lf 136351858475176) (lf 136351858475176)) (node (lf 15638257831) (lf 111063493083210) (lf 15638257831) (lf 15638257831)) (node (lf 3244315) (lf 8560199068592405823526) (lf 3244315) (lf 3244315))) (node (node (lf 2214797329) (lf 783705504831881232) (lf 2214797329) (lf 2214797329)) (node (lf 57729259986953) (lf 1080959575597318190) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856946281) (lf 8560090965708674318344) (lf 62129856946281) (lf 62129856946281)) (node (lf 3539279) (lf 111057922768944) (lf 3539279) (lf 3539279)))) (node (node (node (lf 40133852209157) (lf 94568939094040) (lf 9002920943954426413126) (lf 40133852209157)) (node (lf 1044936279962452104) (lf 7822176177757792567324) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14430134471) (lf 105015709597704) (lf 14430134471) (lf 14430134471)) (node (lf 16712130805) (lf 909808493555908628) (lf 16712130805) (lf 16712130805))) (node (node (lf 1224996691971784712) (lf 1080958479508570156) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 91882494582086001678942224) (lf 6862963506918730334248) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1827031) (lf 111063492804656) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 7453376408669798318116) (lf 2023615) (lf 2023615))) (node (node (lf 1269787) (lf 1080980471888609364) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 9150404810258172526636) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108807751456828358694338600) (lf 6567707497755597504520) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309863) (lf 7453286339975785627690) (lf 3309863) (lf 3309863))) (node (node (lf 1351717) (lf 1134986279256653840) (lf 1351717) (lf 1351717)) (node (lf 7315480645) (lf 963872580610506804) (lf 7315480645) (lf 7315480645)) (node (lf 7852679219) (lf 74774039003144) (lf 7852679219) (lf 7852679219)) (node (lf 3375457) (lf 945853783786160178) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 909835988728627270) (lf 1204357)) (node (lf 88859811120685952419553314) (lf 92362466721816) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 16107815056) (lf 1117012562409111604) (lf 16107815056) (lf 16107815056)) (node (lf 66528305913909) (lf 1098953083654602760) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 2885902347) (lf 107212853116956) (lf 1098999263142969436) (lf 2885902347)) (node (lf 3288703019) (lf 783712103512260636) (lf 3288703019) (lf 3288703019)) (node (lf 121510733373595) (lf 1044940126843371540) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 1044916484659019796) (lf 16980599027) (lf 16980599027))) (node (node (lf 10403094675) (lf 1080971124630487086) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 92365419610152) (lf 29140480991253) (lf 29140480991253)) (node (lf 1925283) (lf 115461540216914) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 8560054953404329705510) (lf 3187075) (lf 3187075))) (node (node (lf 10478164982626875818004) (lf 1134986279256260624) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 175930450772000) (lf 9298086849239174463532) (lf 175930450772000) (lf 175930450772000)) (node (lf 16040943787) (lf 9002749773083725561864) (lf 16040943787) (lf 16040943787)) (node (lf 3522871) (lf 101167015542832) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 127555697737832) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 1135001672419213336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929206034056095482002) (lf 1080980466318344264) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 747678909252026388) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11611021445) (lf 107213658423336) (lf 11611021445) (lf 11611021445)) (node (lf 11142328842871013457934) (lf 819740900531290140) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 68725718605909) (lf 105014367191076) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389566557) (lf 90164517273636) (lf 8389566557) (lf 8389566557))) (node (node (lf 46732801187861) (lf 138551552344116) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669491) (lf 6715398563727063498796) (lf 135802102669491) (lf 135802102669491)) (node (lf 15638241445) (lf 14966161476) (lf 15638241445) (lf 15638241445)) (node (lf 3490065) (lf 1044936279760633894) (lf 3490065) (lf 3490065))) (node (node (lf 1269903) (lf 774698304234946576) (lf 1269903) (lf 1269903)) (node (lf 98531217785703672605851654) (lf 9298276000423524368428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449731119) (lf 765686710691774472) (lf 7449731119) (lf 7449731119)) (node (lf 3162439) (lf 120952453627952) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208302727) (lf 878301992559493136) (lf 115455969345604) (lf 11208302727)) (node (lf 128104447402149) (lf 116554675683352) (lf 128104447402149) (lf 128104447402149)) (node (lf 14295916693) (lf 105013293342740) (lf 14295916693) (lf 14295916693)) (node (lf 16577880279) (lf 7305712375291212873748) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745239183) (lf 878301994438541356) (lf 11745239183) (lf 11745239183)) (node (lf 3288719377) (lf 9150539909450900865052) (lf 3288719377) (lf 3288719377)) (node (lf 121510733455517) (lf 105014769516586) (lf 121510733455517) (lf 121510733455517)) (node (lf 14093889000144529899614) (lf 909828290805055524) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 5838675991) (lf 117660831105096) (lf 5838675991) (lf 5838675991)) (node (lf 16644513960) (lf 94564442865708) (lf 16644513960) (lf 16644513960)) (node (lf 16577781927) (lf 115461539594322) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 9002956955159259398182) (lf 3440927) (lf 3440927))) (node (node (lf 6509830161) (lf 819734300642934800) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 1080959575597514798) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242088) (lf 891813890416492552) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293523) (lf 115455969345584) (lf 3293523) (lf 3293523)))) (node (node (node (lf 40134926082057) (lf 107214597963800) (lf 990900776921169990) (lf 40134926082057)) (node (lf 90068884532266470469812234) (lf 9297915703657241051164) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14430036119) (lf 909832137216704520) (lf 14430036119) (lf 14430036119)) (node (lf 16712130745) (lf 81371108769812) (lf 16712130745) (lf 16712130745))) (node (node (lf 1225005489071464456) (lf 1116987276527599660) (lf 1225005489071464456) (lf 1225005489071464456)) (node (lf 63225878437907) (lf 7895981175048344272936) (lf 63225878437907) (lf 63225878437907)) (node (lf 12987084341976450695200) (lf 12818677808) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105473) (lf 9002902910864219226148) (lf 2105473) (lf 2105473))) (node (node (lf 6107389979) (lf 1117010368419266646) (lf 6107389979) (lf 6107389979)) (node (lf 1024059) (lf 7822257251347178405932) (lf 1024059) (lf 1024059)) (node (lf 136904835915945) (lf 7453151213295266594824) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195179) (lf 101166479147050) (lf 3195179) (lf 3195179))) (node (node (lf 88255274378863047984037892) (lf 9298140877041540218896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 182526178721866) (lf 1135009369000722484) (lf 182526178721866) (lf 182526178721866)) (node (lf 16577896691) (lf 8560181037701221892104) (lf 16577896691) (lf 16577896691)) (node (lf 3490145) (lf 1098976173398458418) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 108864000065606) (lf 1204359)) (node (lf 96218610196615) (lf 1134999473395925016) (lf 96218610196615) (lf 96218610196615)) (node (lf 63227757764691) (lf 138546787385396) (lf 63227757764691) (lf 63227757764691)) (node (lf 112434676557187077582258228) (lf 738671707312914452) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1269899) (lf 954870333855924252) (lf 1269899) (lf 1269899)) (node (lf 7315234859) (lf 837755296490618908) (lf 7315234859) (lf 7315234859)) (node (lf 138003407855771) (lf 860278799299035172) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315739) (lf 828753601907441700) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161207443) (lf 102258474123299) (lf 14161207443) (lf 14161207443)) (node (lf 7852171301) (lf 8855274917277769089064) (lf 7852171301) (lf 7852171301)) (node (lf 1876069) (lf 12819300460) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 91264028901414) (lf 3260675) (lf 3260675))) (node (node (lf 14832378013) (lf 702640710196887568) (lf 14832378013) (lf 14832378013)) (node (lf 614467) (lf 9298113870836938735660) (lf 614467) (lf 614467)) (node (lf 1126030764498567338) (lf 747672309497905160) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3375425) (lf 1098976173398310960) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 945864778902454340) (lf 10000343173)) (node (lf 57727112241189) (lf 1080959575597105176) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132995624981) (lf 138546787385416) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982748884) (lf 765693307761541140) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 85771571773572) (lf 954870334661230632) (lf 85771571773572) (lf 85771571773572)) (node (lf 131403384971431) (lf 8855274910680699322396) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718605853) (lf 860285396503117862) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719069) (lf 1044925280483147812) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 83418980840616371454885892) (lf 981891933365026870) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135801968418983) (lf 7895990184446622285868) (lf 135801968418983) (lf 135801968418983)) (node (lf 7449944167) (lf 990900782491205702) (lf 7449944167) (lf 7449944167)) (node (lf 3293461) (lf 945847186716393510) (lf 3293461) (lf 3293461))) (node (node (lf 1564823) (lf 7822194185559232315408) (lf 1564823) (lf 1564823)) (node (lf 118211393151111) (lf 954858784151732270) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194287) (lf 891787497708060680) (lf 16175194287) (lf 16175194287)) (node (lf 3424585) (lf 945864778902454320) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11208417415) (lf 963877532305375248) (lf 1098999263142838340) (lf 11208417415)) (node (lf 101716168319113) (lf 131948912312344) (lf 101716168319113) (lf 101716168319113)) (node (lf 16443482325) (lf 127556167467103) (lf 16443482325) (lf 16443482325)) (node (lf 16577650871) (lf 891813891221798932) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222791) (lf 927836092177694764) (lf 11745222791) (lf 11745222791)) (node (lf 26941055115281) (lf 9298140883638609985564) (lf 26941055115281) (lf 26941055115281)) (node (lf 121510666338460) (lf 990896932791222314) (lf 121510666338460) (lf 121510666338460)) (node (lf 2105567) (lf 1098979475154960420) (lf 2105567) (lf 2105567))) (node (node (lf 12282159239) (lf 138551552344136) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 6863008545114027376684) (lf 102816351084699) (lf 102816351084699)) (node (lf 66527500754985) (lf 122610311331932) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195173) (lf 9003056034351061729318) (lf 3195173) (lf 3195173))) (node (node (lf 303139) (lf 1080943082922737680) (lf 303139) (lf 303139)) (node (lf 7181393995) (lf 100060390408244) (lf 7181393995) (lf 7181393995)) (node (lf 13577380161132188991536) (lf 1044936277747367944) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3359063) (lf 1098999263142838320) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760605869320014209028) (lf 116561319460888) (lf 1098987168515063878) (lf 79791760605869320014209028)) (node (lf 102815948431499) (lf 6862963500321660567580) (lf 102815948431499) (lf 102815948431499)) (node (lf 16644751572) (lf 105012488142856) (lf 16644751572) (lf 16644751572)) (node (lf 16712114409) (lf 891794097328144404) (lf 16712114409) (lf 16712114409))) (node (node (lf 10805715081) (lf 1135014320024813612) (lf 10805715081) (lf 10805715081)) (node (lf 102816619585683) (lf 9150359772062875484200) (lf 102816619585683) (lf 102816619585683)) (node (lf 106994141370981130044981282) (lf 105015306387506) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056893) (lf 909817291930681380) (lf 1056893) (lf 1056893))) (node (node (lf 12550643867) (lf 1135026965952036954) (lf 12550643867) (lf 12550643867)) (node (lf 1024053) (lf 9150422824656682041388) (lf 1024053) (lf 1024053)) (node (lf 136905372803241) (lf 666607518889443336) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440943) (lf 93465736675370) (lf 3440943) (lf 3440943))) (node (node (lf 125905692598437) (lf 9150666003643397701648) (lf 125905692598437) (lf 125905692598437)) (node (lf 12322920488879339913230) (lf 136347495497780) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880275) (lf 8117477194329896861704) (lf 16577880275) (lf 16577880275)) (node (lf 3195235) (lf 909824988512075826) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1335435) (lf 3342709) (lf 1044946176573243466) (lf 1335435)) (node (lf 127004935774343) (lf 94562832187416) (lf 127004935774343) (lf 127004935774343)) (node (lf 102158438020455122562727954) (lf 100062001168438) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028083) (lf 8117306064141126238228) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624270987) (lf 1116999920441557020) (lf 13624270987) (lf 13624270987)) (node (lf 7315234853) (lf 963856087936040988) (lf 7315234853) (lf 7315234853)) (node (lf 9224371956933029609626) (lf 105015709827108) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 747687705345048612) (lf 16846119099) (lf 16846119099))) (node (node (lf 7748434236364146507923) (lf 113262784528436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1134999473396187176) (lf 1499191) (lf 1499191)) (node (lf 7047258149) (lf 111063492804676) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 91266713255974) (lf 3350935) (lf 3350935))) (node (node (lf 221207) (lf 6346436645261274316816) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 981879283209945132) (lf 1728707) (lf 1728707)) (node (lf 7584194605) (lf 8560036922513145774088) (lf 7584194605) (lf 7584194605)) (node (lf 3522881) (lf 115461069619248) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 13086818339) (lf 1098987168514752580) (lf 11074183301)) (node (lf 26940786647049) (lf 116553870114840) (lf 26940786647049) (lf 26940786647049)) (node (lf 64327672045637) (lf 1080980466318442580) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147479) (lf 81368424251412) (lf 8121147479) (lf 8121147479))) (node (node (lf 94568470151300) (lf 1080971124227833896) (lf 94568470151300) (lf 94568470151300)) (node (lf 1071961176664260750) (lf 85768350007324) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8389402717) (lf 945860936248999974) (lf 8389402717) (lf 8389402717)) (node (lf 140754468946140) (lf 801730898189238308) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 85771907383428) (lf 1135014320695902262) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 9297942734051098345516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6912794663) (lf 990902981514461258) (lf 6912794663) (lf 6912794663)) (node (lf 3424537) (lf 1098969576328691750) (lf 3424537) (lf 3424537))) (node (node (lf 2214830105) (lf 9297933711458680799248) (lf 2214830105) (lf 2214830105)) (node (lf 1035945575395639430) (lf 1135002771930906670) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911023) (lf 1044909887320358920) (lf 16040911023) (lf 16040911023)) (node (lf 3408207) (lf 1098987168514752560) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1122313) (lf 1116999919636250640) (lf 7748542346939895201862) (lf 1122313)) (node (lf 828755251310133384) (lf 6420223628153316507676) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1098999269653364884) (lf 860278797419986952) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1693419988264583272) (lf 1044936278552674324) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1187857) (lf 963864889196724268) (lf 1187857) (lf 1187857)) (node (lf 3288670225) (lf 9298239962830412316700) (lf 3288670225) (lf 3288670225)) (node (lf 778331) (lf 105015306240048) (lf 778331) (lf 778331)) (node (lf 2056415) (lf 990882084149559332) (lf 2056415) (lf 2056415))) (node (node (lf 13745439023113) (lf 1135020368882270286) (lf 13745439023113) (lf 13745439023113)) (node (lf 855786745484361882) (lf 7896026213243641315372) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 62129453998121) (lf 134153237332076) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326245) (lf 909820588183650346) (lf 3326245) (lf 3326245))) (node (node (lf 1351843) (lf 8855274904083629555728) (lf 1351843) (lf 1351843)) (node (lf 981897982089117834) (lf 1080963973643681844) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1990771) (lf 909801896486141960) (lf 1990771) (lf 1990771)) (node (lf 3391835) (lf 101167015690290) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79174032212100) (lf 13087014936) (lf 1044946171472969802) (lf 79174032212100)) (node (lf 129205167055019) (lf 774704904257503260) (lf 129205167055019) (lf 129205167055019)) (node (lf 2031830) (lf 860280997248581652) (lf 2031830) (lf 2031830)) (node (lf 141303956185273) (lf 909808495837659156) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1204243) (lf 107214061076526) (lf 1204243) (lf 1204243)) (node (lf 837769598262853778) (lf 6862972514117985091624) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1876163) (lf 1044940128856637490) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 990882085223497764) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627467) (lf 1117024662070427760) (lf 12550627467) (lf 12550627467)) (node (lf 8389042221) (lf 981879282807144492) (lf 8389042221) (lf 8389042221)) (node (lf 1117020816129425576) (lf 6567779555349635563528) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162419) (lf 891806191956049962) (lf 3162419) (lf 3162419))) (node (node (lf 8412490009117514285188) (lf 783712100156669976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16040714439) (lf 1135020364117164084) (lf 16040714439) (lf 16040714439)) (node (lf 16309182643) (lf 8117513223126915891208) (lf 16309182643) (lf 16309182643)) (node (lf 3178857) (lf 9003056040948131495986) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 127555697705028) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 1134992876326060056) (lf 30239724199943) (lf 30239724199943)) (node (lf 1966286) (lf 117654187327540) (lf 1966286) (lf 1966286)) (node (lf 68727597867109) (lf 9003001974662858768392) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1138699) (lf 878296495806578716) (lf 1098993765584830546) (lf 1138699)) (node (lf 8633913991695749628042) (lf 6862972507520915324956) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510733439179) (lf 105013293121556) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 8560280123490093989908) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570256915) (lf 954870335063883822) (lf 5570256915) (lf 5570256915)) (node (lf 3557187621) (lf 837761893560385576) (lf 3557187621) (lf 3557187621)) (node (lf 1892515) (lf 108864470450246) (lf 1892515) (lf 1892515)) (node (lf 17249018097) (lf 765703199339659302) (lf 17249018097) (lf 17249018097))) (node (node (lf 1946378261) (lf 79168327057424) (lf 1946378261) (lf 1946378261)) (node (lf 1564847) (lf 927836087681400876) (lf 1564847) (lf 1564847)) (node (lf 7315742763) (lf 7748371176069194350600) (lf 7315742763) (lf 7315742763)) (node (lf 3359031) (lf 9002920928561263624234) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 1044956072177893468) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 94564442800152) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605092909203) (lf 1135009369001033786) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641205973) (lf 747678906567671828) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11611021451) (lf 878296496611885096) (lf 11611021451) (lf 11611021451)) (node (lf 61026184060967) (lf 1134992876326256668) (lf 61026184060967) (lf 61026184060967)) (node (lf 68725987057755) (lf 945860936114782244) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067565) (lf 765702103854563364) (lf 8658067565) (lf 8658067565))) (node (node (lf 29139004497941) (lf 131954482479156) (lf 29139004497941) (lf 29139004497941)) (node (lf 1396180759362191382) (lf 9298239969427482083368) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 7852564517) (lf 127556167467076) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 891813892429758502) (lf 3326217) (lf 3326217))) (node (node (lf 1319055) (lf 8855193839290336739344) (lf 1319055) (lf 1319055)) (node (lf 47834058006599) (lf 1135001672419639340) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584211023) (lf 765686708007419912) (lf 7584211023) (lf 7584211023)) (node (lf 3260741) (lf 108856349327408) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4765048839) (lf 878296495001272336) (lf 1098989367538040900) (lf 4765048839)) (node (lf 10920940892388331913224) (lf 116553870278680) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12544308438262509764628) (lf 1117024657037197408) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712130791) (lf 1098959680723877908) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301985295) (lf 94568939159596) (lf 5301985295) (lf 5301985295)) (node (lf 62125695688749) (lf 8043735265026314502172) (lf 62125695688749) (lf 62125695688749)) (node (lf 68725718556701) (lf 105014769352746) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056879) (lf 9002812838871671652388) (lf 1056879) (lf 1056879))) (node (node (lf 116558702747780) (lf 1116999922454822970) (lf 116558702747780) (lf 116558702747780)) (node (lf 16644513974) (lf 954857684640104492) (lf 16644513974) (lf 16644513974)) (node (lf 16040911047) (lf 122609103372362) (lf 16040911047) (lf 16040911047)) (node (lf 3277083) (lf 909818391442309158) (lf 3277083) (lf 3277083))) (node (node (lf 270361) (lf 783705506442493968) (lf 270361) (lf 270361)) (node (lf 57729259970569) (lf 1135002771931070510) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856946225) (lf 801715507710803976) (lf 62129856946225) (lf 62129856946225)) (node (lf 3162451) (lf 1098989367538040880) (lf 3162451) (lf 3162451)))) (node (node (node (lf 22541666230281) (lf 107213926793240) (lf 945864780647383110) (lf 22541666230281)) (node (lf 1400875) (lf 756690505747988508) (lf 1400875) (lf 1400875)) (node (lf 16577650899) (lf 122607895642120) (lf 16577650899) (lf 16577650899)) (node (lf 136905775554745) (lf 945837291111743508) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1225005488064806920) (lf 1080958476085649452) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 1466419) (lf 774711499716657192) (lf 1466419) (lf 1466419)) (node (lf 1827023) (lf 115461539381296) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 7748524313849688014884) (lf 1958111) (lf 1958111))) (node (node (lf 3959660571) (lf 1135023667417153620) (lf 3959660571) (lf 3959660571)) (node (lf 483381) (lf 9297978762848117375020) (lf 483381) (lf 483381)) (node (lf 108807751488355205353373736) (lf 828743704423596040) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326247) (lf 801734199408476202) (lf 3326247) (lf 3326247))) (node (node (lf 29140078370853) (lf 8855391997673941401616) (lf 29140078370853) (lf 29140078370853)) (node (lf 7315628107) (lf 102261024309300) (lf 7315628107) (lf 7315628107)) (node (lf 7986896947) (lf 1098953083654275080) (lf 7986896947) (lf 7986896947)) (node (lf 3408225) (lf 990889780730953778) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 945864785747656774) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 837761893560287256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16107815056) (lf 1135026961187029044) (lf 16107815056) (lf 16107815056)) (node (lf 68727329169461) (lf 738671705970737172) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5033385995) (lf 878301993364799516) (lf 1099005860212736104) (lf 5033385995)) (node (lf 59926672416811) (lf 8855220867485170778140) (lf 59926672416811) (lf 59926672416811)) (node (lf 138003542139035) (lf 105013293449236) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599019) (lf 9003056024455457079316) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013707411) (lf 1116999921649516590) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412517) (lf 1080956277062271016) (lf 64324987412517) (lf 64324987412517)) (node (lf 1990851) (lf 122609640865874) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 765703203366191142) (lf 3195139) (lf 3195139))) (node (node (lf 10537361557) (lf 6198808649475800924176) (lf 10537361557) (lf 10537361557)) (node (lf 1597507) (lf 954857685445673004) (lf 1597507) (lf 1597507)) (node (lf 16846250187) (lf 6272640657369000624136) (lf 16846250187) (lf 16846250187)) (node (lf 3359035) (lf 97861098684464) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 1099005864776204392) (lf 4630683653)) (node (lf 1384489) (lf 95661001654296) (lf 1384489) (lf 1384489)) (node (lf 1744981) (lf 1135023662652096584) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863572) (lf 9002758786880050085908) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 11611119761) (lf 878301994170105896) (lf 11611119761) (lf 11611119761)) (node (lf 11142328842871013425166) (lf 837755297430192156) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 51133398294557) (lf 1098983323445657636) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389501021) (lf 891802890870849572) (lf 8389501021) (lf 8389501021))) (node (node (lf 83418980732527781374738436) (lf 878304194132918326) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 6862972516317008347180) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443547813) (lf 134153237332036) (lf 16443547813) (lf 16443547813)) (node (lf 3522833) (lf 101166210711590) (lf 3522833) (lf 3522833))) (node (node (lf 1564827) (lf 6715389541134645952528) (lf 1564827) (lf 1564827)) (node (lf 98531217821732469624815622) (lf 819750793317351470) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194347) (lf 801715503818473480) (lf 16175194347) (lf 16175194347)) (node (lf 3211591) (lf 127550328700976) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355786375) (lf 107212047974416) (lf 1098993765584617540) (lf 13355786375)) (node (lf 101716168335497) (lf 1080980466318344216) (lf 101716168335497) (lf 101716168335497)) (node (lf 134705007206611) (lf 12818571312) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880247) (lf 8560090972305744085012) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892722831) (lf 837764099630121004) (lf 13892722831) (lf 13892722831)) (node (lf 7583703087) (lf 9298113862040845713436) (lf 7583703087) (lf 7583703087)) (node (lf 139103053766813) (lf 891817740988891178) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 990893084097871908) (lf 2105595) (lf 2105595))) (node (node (lf 5838921751) (lf 119859854393416) (lf 5838921751) (lf 5838921751)) (node (lf 3959840811) (lf 1080958476085526572) (lf 3959840811) (lf 3959840811)) (node (lf 15503777959) (lf 1098993770618060882) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 8560280133385698639910) (lf 3490079) (lf 3490079))) (node (node (lf 794657) (lf 837748699420852240) (lf 794657) (lf 794657)) (node (lf 6107553867) (lf 1135002771931267118) (lf 6107553867) (lf 6107553867)) (node (lf 13577312605488510992432) (lf 909828288926007304) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3342675) (lf 1098993765584617520) (lf 3342675) (lf 3342675)))) (node (node (node (lf 79790579942186610048679940) (lf 107214866432024) (lf 9003002008747719229510) (lf 79790579942186610048679940)) (node (lf 102816082665643) (lf 6420241642551826022428) (lf 102816082665643) (lf 102816082665643)) (node (lf 16577650839) (lf 945860934235734024) (lf 16577650839) (lf 16577650839)) (node (lf 141303956283625) (lf 1098959680724041748) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9731956873) (lf 1116987273641484332) (lf 9731956873) (lf 9731956873)) (node (lf 92484965266054652776169490) (lf 8043555127638289121320) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1585337444088922144) (lf 134153237332016) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658067577) (lf 7748542328248197529636) (lf 8658067577) (lf 8658067577))) (node (node (lf 85232590957988797898440714) (lf 1135024766928781398) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8389091357) (lf 8043618180232095678508) (lf 8389091357) (lf 8389091357)) (node (lf 136905372803301) (lf 7748299118475156291592) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244331) (lf 891806189405896746) (lf 3244331) (lf 3244331))) (node (node (lf 88255274414891845003001860) (lf 1080943082923098128) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 182526178721860) (lf 116553870278708) (lf 182526178721860) (lf 182526178721860)) (node (lf 16846332147) (lf 891787500258377736) (lf 16846332147) (lf 16846332147)) (node (lf 3514795) (lf 891810590002561074) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3178869) (lf 1098987173078532166) (lf 1335431)) (node (lf 127005338443943) (lf 783720896249823256) (lf 127005338443943) (lf 127005338443943)) (node (lf 63227757748243) (lf 1117024657037197364) (lf 63227757748243) (lf 63227757748243)) (node (lf 112434528969722038816768052) (lf 7305649324896429572116) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1400971) (lf 981891931620196380) (lf 1400971) (lf 1400971)) (node (lf 3288703013) (lf 85766739230748) (lf 3288703013) (lf 3288703013)) (node (lf 9224371956933029675210) (lf 860280998322323492) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 747687702660694052) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013756563) (lf 102265520603188) (lf 12013756563) (lf 12013756563)) (node (lf 7852171285) (lf 954855485617012776) (lf 7852171285) (lf 7852171285)) (node (lf 7315726437) (lf 134153237889140) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 891803990382477350) (lf 3285391) (lf 3285391))) (node (node (lf 14832345237) (lf 702640711539064848) (lf 14832345237) (lf 14832345237)) (node (lf 680003) (lf 963864884700430380) (lf 680003) (lf 680003)) (node (lf 7584194667) (lf 7453232278088559411208) (lf 7584194667) (lf 7584194667)) (node (lf 3440961) (lf 12348588080) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074084997) (lf 3506559) (lf 990900775847247940) (lf 11074084997)) (node (lf 26940786663433) (lf 1135002771930857496) (lf 26940786663433) (lf 26940786663433)) (node (lf 64327135158341) (lf 1135020364117311566) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 9002776801278559600660) (lf 2023543) (lf 2023543))) (node (node (lf 94567664795780) (lf 963877533915988008) (lf 94567664795780) (lf 94567664795780)) (node (lf 131403384971407) (lf 9150422815860589019164) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510321749) (lf 105015709843494) (lf 6510321749) (lf 6510321749)) (node (lf 1153060609606975708) (lf 90167201628196) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 83418980840616371656237060) (lf 107214598307894) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7010591510958326464662) (lf 783720899605282860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047274567) (lf 1044943978019749958) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 990883183661187110) (lf 3326229) (lf 3326229))) (node (node (lf 1826967) (lf 774698307187736592) (lf 1826967) (lf 1826967)) (node (lf 1035945575865442498) (lf 95663954493486) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943823) (lf 909801896485978120) (lf 16040943823) (lf 16040943823)) (node (lf 3162443) (lf 990900775847247920) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 981891930814890000) (lf 127550597431364) (lf 13355901063)) (node (lf 128105521160357) (lf 136347495694360) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832803989) (lf 134153237332063) (lf 14832803989) (lf 14832803989)) (node (lf 9150697582724241866934) (lf 909828289731313684) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892706439) (lf 927848737165393964) (lf 13892706439) (lf 13892706439)) (node (lf 3288702993) (lf 1080949679992864796) (lf 3288702993) (lf 3288702993)) (node (lf 138553297944732) (lf 1044940128319766570) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105535) (lf 891802890871013412) (lf 2105535) (lf 2105535))) (node (node (lf 14429642887) (lf 954876383787122766) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109995) (lf 819749695013699628) (lf 138001260109995) (lf 138001260109995)) (node (lf 66527500738633) (lf 1098999268176199772) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227941) (lf 1098969576329019430) (lf 3227941) (lf 3227941))) (node (node (lf 319523) (lf 1116971880478572560) (lf 319523) (lf 319523)) (node (lf 99740291233317385788735498) (lf 954863182198259764) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194345) (lf 101164197445640) (lf 16175194345) (lf 16175194345)) (node (lf 3424599) (lf 127550597431344) (lf 3424599) (lf 3424599)))) (node (node (node (lf 92918464454791) (lf 117658683621400) (lf 8560235117180634153034) (lf 92918464454791)) (node (lf 129205167038635) (lf 774704902646890524) (lf 129205167038635) (lf 129205167038635)) (node (lf 1753300) (lf 1098983321566609416) (lf 1753300) (lf 1753300)) (node (lf 136905641238713) (lf 9002902902068126203924) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1187977) (lf 95661001654307) (lf 1187977) (lf 1187977)) (node (lf 133603213631667) (lf 9297933724652820332584) (lf 133603213631667) (lf 133603213631667)) (node (lf 1892581) (lf 891817741525762098) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 9002920925262728740900) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698127515) (lf 131954482479200) (lf 14698127515) (lf 14698127515)) (node (lf 368669) (lf 9297996777246626889772) (lf 368669) (lf 368669)) (node (lf 1117024664621465828) (lf 9002677715489687502856) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506479) (lf 1098971775351947306) (lf 3506479) (lf 3506479))) (node (node (lf 125905424130181) (lf 9298239956233342550032) (lf 125905424130181) (lf 125905424130181)) (node (lf 13893198023) (lf 138546787188788) (lf 13893198023) (lf 13893198023)) (node (lf 16577880243) (lf 8560199052099731406856) (lf 16577880243) (lf 16577880243)) (node (lf 3260771) (lf 945853785531105330) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 111063023321162) (lf 1597579)) (node (lf 100617059360903) (lf 927836086473162776) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410953392339) (lf 1135007169977778230) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641320661) (lf 8560027921910960783380) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11476885643) (lf 1135014318951071772) (lf 11476885643) (lf 11476885643)) (node (lf 11611234469) (lf 981870486713958428) (lf 11611234469) (lf 11611234469)) (node (lf 9224371956382669815962) (lf 122607895871524) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 9002758795676143108132) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1220629) (lf 116561319460916) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 8855392010868080934952) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852630117) (lf 122609103093828) (lf 7852630117) (lf 7852630117)) (node (lf 3482023) (lf 1098969576328527910) (lf 3482023) (lf 3482023))) (node (node (lf 188431) (lf 6420223621556246741008) (lf 188431) (lf 188431)) (node (lf 5704851525) (lf 9150566939844758159404) (lf 5704851525) (lf 5704851525)) (node (lf 8389501029) (lf 747672312182259720) (lf 8389501029) (lf 8389501029)) (node (lf 3547567) (lf 120958627840048) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 107212047581200) (lf 945866977925742660) (lf 1105927)) (node (lf 57727649128485) (lf 6442876952) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132995510293) (lf 1135023662652194900) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147447) (lf 945837291111579668) (lf 8121147447) (lf 8121147447))) (node (node (lf 1171471) (lf 1116999921246863400) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 1080949679992668188) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510321693) (lf 990896932522786854) (lf 6510321693) (lf 6510321693)) (node (lf 139105000128732) (lf 7305712384087305895972) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 954848892909928580) (lf 107214866546746) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 819749693805723692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16040927463) (lf 1004423676739420234) (lf 16040927463) (lf 16040927463)) (node (lf 3473689) (lf 7453376409769309945894) (lf 3473689) (lf 3473689))) (node (node (lf 2214830097) (lf 783705503489703952) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 8855256906177794457646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040714415) (lf 74774038839304) (lf 16040714415) (lf 16040714415)) (node (lf 3440975) (lf 945866977925742640) (lf 3440975) (lf 3440975)))) (node (node (node (lf 22541666164743) (lf 1135014318145765392) (lf 8117477228414757322822) (lf 22541666164743)) (node (lf 1044936279962468516) (lf 756690502795198492) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1761367) (lf 860280996443275272) (lf 1761367) (lf 1761367)) (node (lf 1693423836756623464) (lf 101165002752020) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 26939175854089) (lf 963877534184423468) (lf 26939175854089) (lf 26939175854089)) (node (lf 7583703081) (lf 6420241649148895789096) (lf 7583703081) (lf 7583703081)) (node (lf 778327) (lf 12819300400) (lf 778327) (lf 778327)) (node (lf 2056383) (lf 1044925280483311652) (lf 2056383) (lf 2056383))) (node (node (lf 1261025489527685140) (lf 963886881576763476) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1126004372998078634) (lf 8043600165833586163756) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 108807751488355205487820872) (lf 6051198663690790535176) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162407) (lf 990885382684278826) (lf 3162407) (lf 3162407))) (node (node (lf 1368227) (lf 9297996761853464100880) (lf 1368227) (lf 1368227)) (node (lf 1053955576127045770) (lf 1116992771199516724) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986913395) (lf 945830694041976840) (lf 7986913395) (lf 7986913395)) (node (lf 3490139) (lf 990893085037396018) (lf 3490139) (lf 3490139)))) (node (node (node (lf 756683911430455428) (lf 131954482479128) (lf 9003056054142271029322) (lf 756683911430455428)) (node (lf 6862972516324592599178) (lf 8855211860285916020764) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 2031828) (lf 105013292957716) (lf 2031828) (lf 2031828)) (node (lf 17249018041) (lf 9002920916466635718676) (lf 17249018041) (lf 17249018041))) (node (node (lf 1543675923) (lf 878301994572759086) (lf 1543675923) (lf 1543675923)) (node (lf 1089973376620322978) (lf 783718698971414568) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1876131) (lf 105015306715186) (lf 1876131) (lf 1876131)) (node (lf 1056881) (lf 9003001990056021557284) (lf 1056881) (lf 1056881))) (node (node (lf 14698111115) (lf 1135039060579942512) (lf 14698111115) (lf 14698111115)) (node (lf 8389042205) (lf 94564443029548) (lf 8389042205) (lf 8389042205)) (node (lf 1117024664621465768) (lf 828752500516749320) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3195187) (lf 7748542331546732412970) (lf 3195187) (lf 3195187))) (node (node (lf 1026913085091496068) (lf 85765396856856) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893165199) (lf 963886874261880884) (lf 13893165199) (lf 13893165199)) (node (lf 9224480056519836713138) (lf 945830695786921992) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3211625) (lf 108863999754308) (lf 3211625) (lf 3211625)))))))
set_option maxRecDepth 524288 in
private def p32480 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c219bc385066d0cee1c2833a860b078c18242ff83c60bfa181c1e306050a1e0f0828687770e641dd43b787320eda1dcc39907710f7e1cd83de87c30e6c1f0442b873a10aa24fc4e3093d126e271849a8933138c24c449d89c612721dfc399077d46060f09180a3bb14bc8ad512d83c644b287dc38521f5434e0ef90d2a3b714ac31651d982be475e3f4873d904a1cf28eac1110289474e01783a2a2cb04d48b283a2a3a3140c3164769904a1da23ecc7ef0fb11e264128788a39f01440dd51cd8b6a176a8e5c26f06b947261128227001213dc0ff51c78c2e467e1d187a9103538a6714919ea38b115c04251c38e6a206a1dfc0590a9e0efa8e0c0d501a2008a1d1c391074546fe00884fd017946f62828019045146ee26d870109d542860be90a0a3731a4426786ba88530e742144e29a37238a42218f34a37310ec21b8e26a36f0e1c06690daa36b13dc05e515383ba15148a98009045546ce21d9048a363110c21d904aa35f05fc06481baa35b1a4c1af4e1b9c363b6c70a84351db913be26d84eea35715142be51a98b6216bc28951a78fd2208e4128822a34b136c0e184bb09d5468e2a28578a1073a2c82a8439210510a62fe8428a3431c1435c519f9c5e3d3421c8f3ca33b3ecc72384391f9d10a608d8428a3371c14899854d0a2546661cd85930a250d861c18360a32f013403d51958022006403d519389ca11e28c8c6d30d79463e026822a8a9b15342a486ea9df309bc1af42f183b60bc270ec69306c1386e77c8e1b0862387277cc43f08723be2899c705226546361ce8428a31714dc021856500e6462640087258fc61c928c3c3990a860eea8c2c1df0a8a089a38ec0c1055d0c8629d85e7064213d4108871d0ff50d8e1c18362a3070e0c3498362a303164c0518284857f0e1c15f420183ba14bc100517f8a3615928bec2bb22f716f42dc8512a2f30f1c28d83a2a2ef00f409e51759b3e36fc11c8e089e2b3c5411d8faea2e70e0c2f785f306bd45c60ec809104d91ea63f187a8a2df14bc31647358fc61cd28b6c03b03f145ae01d8200a2d319e41a6516788aa18ba8b2c7ab0e6f1e4c39b50ad8a9e42b2111c6df0db6088c16044ed89b61bf427646c1815e02a436080510045446628f80292231458e3b58752a2c3451c38186ea8cfb19ac33e86eaa2bf0244135477d90561df28aec59d0b362e9a8adc1dd007a07fa8acd1590a4e148c82d51599dc2147c7715157823610b28aac7230f45454e29680bc85f3008c85982f90675454614f914f807602f28a6c09907b9452e27290b5004605c40dd4773906a1dca8a4c4db09da06343f3874990621d228a3c68f0d1a144a0fec58b0b8102f60ee81fc817302e400580bc8453077c114514581320f7a856c1df215900762c783df07b6007434a8512a2871a4426786bca28305a424242cb8b520b2c2e9513f81320f8289ec4db039e44e4276913b8f361fb63f787eca273073c1c651378072430c011513587061a6c899c5af0dd544c627183830d3a1baa897c6250d7544b62fe811b060144ae2f685130c8e18c2894c3110886040c09a51278a3a07ba892c53d008e0eba891c233224307b488fc071223b1d54391c82d0e45446e07b807ea233075488bc315053a07c288ac0f70169444e0ea87530f421ff40f783a30c1a1592888c6930dd5443e38286b6a21b09040f6510b847e0a2c0f6510989fa13dc1dd51078d52110430c5105830a04d2881c0b3031e064c0dd5101a17a2012403c81f100d43fe18a90fd8d56186238bc7171032186287dc65502b20cea87cc5c3081543de07b807ca1eb17ec34e8302a1e710ec0828134a1e3149c18c81f0a1df070c0d084eb0e9620d43f250ed872e178c082841ca1d704d4874c7590e67202c39950e78cc619bc37550e5829a18f4871c1610cbe43863a087ef104d437e22c8084a1bb069c0d282bf0dc20cf286dc5b5057d43660a5863f064e197c0fdc787106a20820a3c6910935050629681fa810b051c0068140810702140048082a1af15dc86ac6690cf61baa867c39b219d434e2a28251065e015411550d1a18604f2867c59301460f7a866c69b06bd430e086810b03751d7e861875e857b0e1c15e509389ce16fc20146c1831e064c05481bb0216424a35fc6bf0d9e1b02849c1df016a008c0c78193212542a60f190a8a19742d40dd50c99f5a1d9e1f38fa88e3b1c743b350c78eca1ec63f187b08f6f0f9c82847ad90561eda386c70d0f5943163d690c390561ff23b5c82b0ed51ffe1f38fac8f971c5c3e547af8a6e0eb2388c7110ffd1dfe38887ae8ec31d84416877ea18320b43b042b9870e0ae285fc761105a1db285ec82b0ebd42ee29690428f031e043b7c81f0edd42e60ee8200a16f1fac395c8110e5542d60a98157004542ce0aa8151004542c63488177093542be06082cd01d542b602c822aa1571bf426e80c1039a13b438fc7eb0e3e1cac0744635821e0c0203cc07700f2008a317c63509f618ba854c10f0be60c02853c1df0032141411650a586520d1a0f6c1d503d9428e0ef850305ee08b2850c6d70d9e09d41b1509f8dae1b3c0ba8360a133426448682cd10b5427684e830b062a3aea84eced5060e3f8a4e1c2e31385426e75583151f49426616782e31091425e36b86d5212b0144849c0550375424601c81449d430a5414d829d1d41) (ReplayFast.packedGroup 6 0x304c92b9259815e2a920b9c17102e6008a92bc4bf0dfa44f292ac14b02c149461998300a49b1f743de522b82ea460a8ebc4bd094a494460d49d782e204e40cc416389de475c0b147298da21b6435e41bfa49a275c0df892b1252495416e82cd16222eec1c385b52456306c38285db0ad615c48a3840923421af427384d10e521baa915c1bf13ae493416b8b51059a2eec1b68beb245648c292ad24d13ae0b8c60b5253822211340a15251a2863032927c6930d79493660981bf08221c04925d13d097a129460d8c0d0e0a450a924c64d0dd5491e1e792458b5a0fca921c69706c249062fb86eaa47f16b4156523d807a42e291dc7110ea948c60ba9230a473013c03e52378b220a1a91ac0c10b521cba394c5ed0c6103a639480e885c31cac3cc838c837f2a9460984bf13ae06fc91c8b1105c20b74380923723c216d43f58bbb0e5648d238ec72b0fd646ea170d23916222a9460984bf13ae06fc60b840d05c21bf4276871d177616fc91b5239954a304c25f89d7037e24ac49484110e0247843f5872b246a2eec1c385b5246e0b5c5a8837b18361c148e685710ad6451c20491a109ce036437582bd0bda09cc2895237837e1c048f087eb0e5648d45dd80e906ee0dac05f8b5124062faa91ac0c1059a03a2919c26f0d9e1b4c1b181ad24051c763f5880b0e561f943b982e1018216a4165871d047603aa918c26f24061b6c1b1522f893e44b41b0522d839e1c04277522b81b21022914c213067a06cc86d52278fae118a241c483181948963f684e8a4470734034922189de475c0b045b985720afc2dc8284a43f1d743d5521d80d203b490dd0b709dd486634583cf0909485e8f48160a42b42cc19e5213818e0fd2908c69d093d483e05680a70045483624f849d083e1362905c3a72413190c0a78462a40f00e405a5205819a480e13782bca403013411451ff8a8a08a28fec17709391d0e2a783bc8d8f060434e849c8bab1d0c3f045cf8baa1b1c2e751fb897a13a28fcc79b0fda13ba8fbc0cd057947d606691ca8d871b0c8f051f38a5615f28f8c80b0ba547be3ce8814a3db00dc8a451eba3ca13ba8f4c7410f35479e894807ea3cb1fb440947298f761ca28f1c0cd04de472e2da82bca38f16fc15e51af8b5a0aba8cdc5430af9462e11d8eb4a2fb1e6c3f691dea2f31ea43a6515f807a452629681fea28305340af51338e8a1f92894c049009606ea893c1a10fed1cbe07485d10e5e205203dc01300f5448e29291c689eb1fe427a511b9d5a149475c5113886e38f2885c5b50575441e08d85fd0605440e0ef919a8d8300e436050ff8a4a444a878c03922050be61c282f8a1df136c87750ab894a42aa190c1d7064143761c3917ca15f0f148c54ef98386452241cc029224513ae37c84ea906f147c88348358a4e43fa419c383239520c627191ae905f00ac8bc482d8d1e44ca415c3871df120962c4915e903f13748a041a9835243723d7c3930f5d206601690f090230754893401d87360072407c02f22511fbe019911a8fc71c0c89747df8a3a442a177c1db05dd07a60ea81e884d30764134426d83b209b2135c1d904d50f5e1ca83d68f3f072c85743af87260eba108c1d7042108360eb820c841f075c107420b83ae082a0f7c1d503dd07ae0ea81ea83e307540f842f383b60bca20dc39708350eae1c983aa875b0e4c1d643b187260ec220cc3970831121626e848487e713841f9474b8f3e1d2a3cec79f0f391e363cf878c8e871e7c3a1472f8f3e1cba0d0c7ef03411f0e3f787c28f271fbc3ef472d8fde1cb23a0c7ef0e81001e3c980068ebb1e4c3ae47278f261c9a3c1c7930f051c663f187188f9b1f8c3e6480b9022203a3e0c8110f811f4e41287d28f0b20943c247d7904a1f5a3dac8250f691fee418882e8fbb20c43ee47d190621f423dcc8310f711fd641a87f48e8b20d43a247db906a1f6a3eac8350fa91eee41a87ba8f1f20d43c74787906a1e1a38dc80b0e351fe640588188f23202c3c8416f903e05ba3bdc81f0ef51de641687788ea320ac3a8470b90561c2a3e3c82b0f8d1b3641c86cc8fef20dc36647f590661b3227ac7f709e91fce3fa84f48ea31fcc27a474f8ff613d23a6c7f909e906863a781a08e971d440d047478e9a06823a2c74b034105be3a2816e8e371d1c0b740078e36001a38cc719000d1c5638a80068e271c4c003470f8e1e001a385c70b000d445e0ea851f222d118626f846088c7137c23143f589c20fd220ec3970839478626d84ea89d3136c27451df839e46ea8a9c24d22a546b61c191ac828f138c0a351918db646428c7c1df231d46660f091989c3b0e0c70e516b83ba45aa8b6c1dd22d913b60e684eca2731c0489c51718b1245c2111c0d5044545361cd914ca2af17f48ab513f873644fa884c04f221143d60f190f4828307740a0514587364512892c3932249436e1c390daa19b0e0c86650b1899e42c215dc38705750b061c382c083ff07740ff41f983ba07e2201c4e7080509fe0f0827e85070784141428183c20a0224bc4e3092d0f761cd83dc87b70e6c1ed463583c618d219cc38506710cf61c2833c867f0e1419f436587060d921afc38306bd0d761c1835c8457077c115422783be089a116c1df04590a160f0828485fb078c17e430183c60c02216c39d085908960ef8224877b0e641de447189ca)) (q (ReplayFast.packedGroup 6 0x4bb615080baa5a30fdc8674cc3890e44fa660c5f10c5532ee37790d8996f0e0c1c2811b0bfa0c1265ac8070b4532ce1c1838725d13256146834f16ed31ee8e18616806b0e0c37486d7197631ec6618cb519660a6c01a8cc10bb64bb42e58b4f17d202bc1b58aa2806b00d464a92d104ae32da976ccb3197631ec65a8cc30dd21b5c1c38cc10bb64bb2662c2cd177132d61c18385062e0c246628cb525eb17cc17f4cbf86d62fb265dc3850706499465a8cbb197d4bce1a78bec997f331401a8c9525a21b7c37486d7070e32cc66186b906161aac5de82cf196e306412b85da9977330c65d83e9197e4b6e22d819701094b5600d8142997b164c1434035a5aa32d401a8cb7061e4bc46624035996e00d462ec3850c271a041a342eb8a5618c201accb725aa32d4968822f070a330428e8cbb006220443ac87f905d60f1c62e83470cb219e466285e50c2e110c217843718f632f401a92da85d70e0c1c28bd517c20bac9788cc5068e19649648612a5e30e14977c679068d42460cb9090a5db172c5dc82cd13a94bae54a836d154d4ba604b827ea5cf0f1429b8043075d4b961e0853722fd4b8e23292e18a860ef296fc5eb0212106a96ecbb3059e2fca96dc11102854b56968822f07060e1417f912d24ca17cc65e8c7b198a10ec18c802d0a4e07bc3ac87f925aa19641a38cb6a5b307c430b92d78ff21d62969c383070a0bfc17e84fb001a07fa1a2d2d306894b561c1838505fe17742f9861719894b4e36b83850dca0d0c34152d1870a0d0c65b52cf806e4b3629781fea5970e141c3804d04491a2634487f4a5930dd41b68be0a58f1e74366521fa43e07b2962c1e103be0aea213c42708e14b0e38385750bb549062fd9240a297008c8e0914a83d300b40f450ab85a242aa960c6210c5245ea95fc2bd057e09cc10b8512a57b469c3305245818e491295dc6d10dc2176a95cc63d029a118a95bc1810d3a126a064c0c90196008a95ac7012567073427752b18c86053c19352af829a18f42304fb99f720f0c7d752ad9fae382411e8f00a5574aac9568ed1047a3e82956c24304823aaa955cdb11baa08fc6bf52a98fd21fac411880b0cbe1b2c2e652a7a522008a952c4ef253a4a8e3c687f0a543112c2385137812e078489b529b812e02ea8aed29b22ba2e8a94fc4b5095e30fa94ec14b0c7e0c9a94dd15d0b42312294cc15908e14a5e0e48160a52b18f432d5293829605345ae528382964a0a948c119022a06ea947c41f08f94a3625e84bf094a2b52945c4bd097e281a944c403080d4a1e25e84bf096e2b3a942c00b00260202941c6f92443072491052818012004c05d527f870605d40dd525582ea0d8a928c06924a9428e8519250a47f053c91f527da4ca427293dc1751c3949e670e85818be618c22bfc57f09ee160293bc17524bd49d60a7864303421e2e3c58324a4e7035410f82bea437486c075513389b6053489984eea4e30104108526f8816490e2df9242a4db01a40b0526b8b220a1256cc4bd09922b6287ac6d921ea0cea934c03500f9499e0a883368f831f043f55265821e0bf2931c78d0d9949868e082bea4af0e741cd8498a487036415f523f8c860c92913c0150279485e307812d1d151efe91387be8f8b1d2c3e2520b82f606ea8ebc73d0e8d471e01c80b2a29709c415e513d8e221fca60bc21305760ae43708c169837084c15f8c1783660cf2609c2051e25302606c91c697f70174101855304c52fd637a921707192fae861814297bf0e0c9214bbb806a44a40114b51821e050a588c4f90a1218c2552c1f9229e002c27c828281d303a41f9492b8fba1f9a494d21f0745120e061872e855b1b6c90141bf925624a40df8c17080a304c5fa8bfb055a1c040e7848316a20b0c1698bbb16220e1c06690db042a084c5ef8beb154a074405280ab229630249058c0d8faa1f942774beb89060ddc5a84483837e02bc0df8c17154a120c5dd91e306d62faa241c1bf182e304c38081cf154a12fc8f087e50f7610145fd8bf5125624a42d680c7248e0fd460683a709c6302407880ad01f2029c1b590b517d60e0c92b42ad9826073c0df8c1718261c04202892b125248fc5a88377154a0de41b48c1b17d605d470e86932306433c156827b019a436c8eb80ab24ba0d14896849f1f3a44f42418f9aa4bb087c17a8022a497013401151d7982e06fc91f82ad019a436c2028b5118260ddc552837918360da45f581752306433c3498e1d0e02084c896849f181a129489e42ad96a206fc60b8c1306ee2a941bc8c1b06d22fac0ba918304ce1c14380840517f62eec2d680c7055a1ddc8eb87ed23c148fe60b8c130e0248fc9258aa4a47f06fc60b8c130e0210145fd84bf23c21f941bd836b0ee61eec60d8beb23c62eec0639247247e303413381812305496637f838ca4af06040dd4c17982e06fc92b82d916a2496492b8c17059e2eec16c8b5124ba06fa92fc26f23054976203836b0b7e48145f5525b8156452a92bcc13039e06fc60b8c1324ae2a940e886fd125624a492d8b510b3a0de460d925d0ba2173c2d285a70b522fec5dd84e7019e0e1c15e82bf17ea15745888369042a2fac0ba869304f606ec1b081130156008a92ec1bf03a224ac49488130fda47842528369181a029405580f117d6138c0bb90b10d220e0c0dd8361216644b292dc1bf182e) (ReplayFast.packedGroup 6 0x14ce2e2930118e617942998605194634e439782410acd1cbe9808d3907ca1dfc63685872632333a302c5330c0a32b46718031078214dc2f281db0722010c120931b0e5e1c343a883a3075a10f421b83f107a2354c6a68d45090e4bf2302c533078214dc2f281db07220e0c1c283870c0a32a462d80430fb208bc1128227002614041438c970b0e0f943a68ca50f6234d41ef47d98a6e076c1c883e5194a4c6464b85870fb21d32654d2cb049e3272302c5e507060e141c38605045e0904112822725961dfc00985010b0e0a1c62f4c738b8a32a46558d5919fa00c465b8c731a9608bc2f1843703de4b963ac90ff8ff220d2654c391260232a46518cf71a7207540188cb718e634cc11785e3086e07bc3a9875b0eb21ea43fc882f0c324c4c2cc875099530f049818cb718e608bc6548cad1a9a00c421b8d3b925207ba654cc73045e32dc1e0853707220e0c1c283870c0a329c2f18437195208b42808503060a006c087828718f2325c01781d90b0e45e41d14ca987820e441c18385070e00fc0098015009a0c1462d8509105e0a1c3d08c9703b24c42639c383070a0e1c1128227002a4c1a302c03103aa0f0429b839103de43fc3ad87550f521c441d192e50ac618142cb87508b8b17146398d3b19514c163aa87110ac6172c6705303a6020e141c38cf519ee326c67f803101d208941179321102132a69808383070a0e1c6549317263e326c67f8031260a14040748225045e4c840f6828905264c0a990c22f0a6e1d5438885630b963372074d3050a0200c41c18387002601341438c6319920904074829303d94c160188383070a0e1c113822d045e004c0268c6301d207b4144829326094c7e1c18385070e0bfc17e8503263b00541164ca987060e14654531787060e1498b4d3b87060e1469d93179a5e4bd467a50f9850e0a8269dd30107060e141e08ca999ee4bd469d4c7387060e146ad92f519f917162e28d270a6732a42998c729a6f025c1434533a60234dc1e18043195600c46ac8385070e33ac11e829903da1d4c3ad870d0e4a01c406e83e51a82026498c8533045a002415080b68a67140429991451a6b0fc41d64ca98dd21b5c2ed87f381ee10422e2c5c519521fcc6348d31a596093c68147f38fe6338e63a92cb049e34523f9c3e518da4c643f9858718be4b2c1278cca8fe70f94636877f0bba17ac3f94c6d80624c4c9808c6d1a6234d496583c1045e4c5a3f9c385070e1fcc1178225044e4b2c009850118de0f8424383e918e11fce98c803126020e141c387f318d6317c63783c1052607b43ad87a907460fa421790f918e11fce018931326020e141c3804d045a13dc2808ce303da1d5c3aa88070e221fcc2e58ce707d2330c67447f38ac615842d183c10cb21a8469d8d33089618aa3d7cd0719be0f0498a477f87ca00c41c8931303b60e0c3f9874f0efe1d743d7822f03da0a241498d352302332c1278c5e8f5f4c041c28387044a089c965803f002614046358c6d07be0f041f887aea6274c041c283870a6614dc116804d18d534d636f83830dd20e141c3828919c614042ca822d002609fa671c383070e0a2414c82930502331a654c5c526020e141c38ca118b6328c6578cad07824b2c0268537045e326411685cb0a06158c3fe8ca907ca3292654c39103b64c6464b858719521d422e2c1db26020e0c1c283870b8a08bc1208225044e32846518caf195a00fc00985010a0614cc1c883c7050e325c2c383e5194a0f7c1f887af0efe32a43f945c5a6024c4c2e28d1b194634e42b3c56707ca34c22b3c3c700624c0498c8ccf052607b43ad87570eaa1ea4403871107460fa469a85670b96338a2b3c42f26024c646678587036a1b942b385a30cb21a8423c84d3090e11c22e2c5c5194232b41f28ca50a6e0e4c0ed9319192e161c3ec874d0bba32a62f58ca7070a0e1c1f48ca9089e43e6243809908560f8400a850104591f6698c8c970b0e00ac29b83c500860e4c0ed87b10f521ebc1d783a307e2117c21783e925fa32a42438ca708f217ac32c87510ffa4b92074c02b07ca03a22e2c537078a010c1c993010dd206e401485c518a634ac98e87d90eb61d5466687250e224c6403885630806037487c472f805214dc1e28043070a1eac3d187270eba1c4403881ed0ac6159416d8659068e337a2e2c0290a6e0f1402183930b8a20bc3d087ab0f461c34393875d0e221ebc039807103da158c2b281c501861bdc2ce85a705b61cba2e2c029263e0f9498e80e98a6e0f1402187530eb61d5438687250e221ebc03980710ac6071406185cb0b8a03a298fc42f005214dc1e2804326361c341d7845f263a1d5438885650cb211e298ec30710214c6e29b83c5070a1ff42b28659068e345298cc383070e32f298bc1ed0eaa339438893158b96158a989c383070e34bc69d8c57195e35741c88031078e1f6466d83e51a9232f604c8cbc8fb314dc02181db0b0e0a4c0f687530eb61d5438687510e4a1c443d783af0bd617a42f380730ac615942d392af0dee1f643fb53118a6e0e4c38687510f5e16242c383f107be3512987c5870ea14c3639a8134a61719641a38cf0a6131c2c3a981eea60f140c182511da23a07b2982c27f19914c0e1408cc8a6030e141c392ff8a9e016411652fd870a0e1c1ed83dd25f71404009822ca5f301f497bc0130169))) (q (q (ReplayFast.packedGroup 6 0x18140f7875b0eb21cd43fc86170bba0c1407e91051899181618c8443006200d40eb82310c0a0a248bf88188c0b02e467381850bc631ec8794419887219d46a74107806232dc302810708320c640f7875b0e6a31b40c290f31a19322e00980b698db0e0c1c28c4d05f9317601992f8989b003400d80b488330e0c1c292fc820f34cc01a400387060e1464682ff196e322c64191c91922178c21b82e70d0231fc2848c6f18fa13ec2818c83189a00c401a81d704620a9414581ed0ea61d5c3b590bd0f8e1dec4128c89227e15dc2be84810b86096c20e841905ca316400181070396037c93a820a98a303f465144df8f2634e41ea915501ba00c465b838518ba4bec6288c6d0886137c3098d4a89bf0c640f787530f8e041404585e309be106a636d1c9070a184c6ad4c518062079401a82031a2631446868c650872022c02085891a2e0f0c2958d070cea150c63652fb98ba00c465b8383070a4bec6288d0d01164bf697a8d16a5f700c465b91c925f631546a58d5b01170c6404581ee98bb323462e8c82a5f7096c965c38524731a041a551c987060e1497a51b587060e1497a8ceea2ff339c627808aa2ab00d4118822f070a0d0c66f47939a720f5465b82e7006a314c6908c87005a4554870808b03de08c4670408b8bc610ec0828397006a075c3a9875b0eb21f1c39a87f90836107487981330c2e186431e814d0d0e12d40b481bd0dde197c872882700821e4c0d0870b011612128aac319262d43f621d85e321f9438617393169a730e0c1c292649a6708c466f4c6f87060e1c69b4c6d84ba15f21eac383070a49941ea4c5f809e31b21eacd39196e0e0c1c283d51916317c21b8c6e98bf0e4401a8539046a0e1462f8c59078e20bc3d1871122fe19641a38c8298df4bd46484c5f87060e1417e8811802a1f7e01990f687ab34e40188391006a14e411a8cb703ae1f7c40887530eb61d6439a87a90ff2317c221882f07460f041ea8c6f1a66175601980f724710f563e381050bc643cc09987510836107430c81bd029a0f5434384b3103e17540b04c5f806200d411a88110eb61ea439a90e118be0e0c1c28387012e0a1c28482fe98bf0e4465b8383070a334c66d8105087217cc09a882f060a061462f800d00364452870c031006a08d440880350a720e0c1c282ff0bba17cc87047df9a7200c401a853907060e141c3831905fa0bfc00d85dd0a1217cc1438cdb21c21f7c67750e1872200d40eb87530ea2161c6ae4d3985ce0e0c1c28d3924ca4c5c18c8c869a7332dc6908397006a14e411a81d707060e141c382fd24ca0bfc00d8c870bba14240168287102233343a987510b0e34aa69ac2a519c1346e03891890ac5338e3fe856281d314dc2b14035806a114c0744ccf8a120a1a655c6750aed328e0828ca29953115423f4ca387060e1465b83050be6353a635c6590c2d1ebe22b81448b1300ac1d1915500e1114e1c283870a8a08b4009803f00124614117825104a609349808c9d19be340c6328d070a5200c41e1858903da1d6c39287a900e20e8c06e80b508a6345c221843d1906065c6884453870a0e1c8c2825108a6065c68883e91a291626144828b199e332a229c385070e4614128825318ca4c0468383c3049a32740188529045e320c229875b03de0c3498f8cf088a71ea41d1842f05db19d423f40e9806a4c041c2838701d2328c6548cab19c60a2468d822f0492340c6328d07263e0e446358537008633c40ed87af0e1a0ebc22f82ed0b0614042848751045a17942f580151a2e3434225918c85db4c046838c6500861c341d7845f03b6340c0158391070a0e1c69a8d1705da021c009870b045a04242818d0d08a6040c64142ed9a0e1c341d683f10ed6076c1c18387050e16241ef8ccb0ea2342c048917105da1c2a69ad3011a0e3194021870d075e076c681802b0722179469a8c830ea2162422f81db18ca4c0468380431a0600ac1c88385070e021c009801b045a140c38581091a1a11348c647af8ffa1eba69ac5e503b60e44081844307461e8438687510e16021c2c4c383070e0a1c6838ccb075a16241f883df1a1527761c1838513aa277417489da9a37077c1c283872391338e6558ca91a3609246818d1b049208bc6519301070a0e1c6358ce31a6a00ac01d8d07008601c406e80b7002608b427b90b89a370e141c382250012346a69acca318c934c64d682cd1655346e1c28387236a089a635c3c1078e31aa671c72710064c046988d1b19c534c69808385070e13dc1138d1b845e09243d7cd151a0e14dc3d74cf79aba10f46a94ce3870a0e1c1128009017932ae6558d12999f0e0c1c2838705024bec13f4ca99952349c2908d589957077c1c2838704924722654c5170a3634aa651c24b259503a60748ca30a3a146c6504ca39a4e14a465540e981d200d2639c2cd15bd31b607b926898b7053494a87d9a1c2057a3bfc38506851cbe11783428c0b0e141a345c5808601ca2b3c5090c59114e0888453231914ce004801502850d161c2834481d31714299931f0ace03a4655830f19f903a698f860126020e140748ca3195a326c2f28ca9193a316c3ec822f068903a698f9301070a0e1c187803119ee33fc1e080e9044a08bc99081ed053233722b3cca1061e33d2299d3010a66346c6938ca11a5614dc6988c69078a0904014930503dd) (ReplayFast.packedGroup 6 0x197a888c1851af944160a681c90de647648f050e18be60c0a6bec6a109ad359601f870a9ab7115435c4d4985c635226acc52f22d5353e272847c9a9b470c30c4201807a08026a5c4e309ce45326a4c6ff0b4e072c69acd35071934e68f285d29a6b47c43cc4d3381ba103a241c7ab0e4e120c2e24d2f854a083a686c10f22ed341e1ce91569a030c640f744838f461c443d587270f421c3429b88290086158c03885a705b607142414cf9959e129c5634ce78d3a06041b14cd3897a196c8d391e0996f077c0ee825e8e8701643a14caf8e0a4442653c24326293296023820e9947328c18783111abd328e6b283191af9326e3488496992f0a0c2808228991f164c1f04c898b861042640c47f18d61c1c3754c7d89a605dc26c4c7989a61364636c177093d31ae23f864908ed315e381847e905314dc1e2804307591f3e194822a8f2714e493847918a6e0f142b2470fa1821c3a3c1c32906011a960ea87cf0f8e1d7440b88190b4218622f3c7cf0e6e04ca26fc0a101460d8a1c0c65525310c7e00983de84eb00c40f8420784ea05f41ae418b82120c1c17985e703e1062610782e50ef61d8a062c039028a006c05d408d846207b2045c04500060234635808b018a0c1c0628529006210bc1c288290ea61d6c3e387350312040c09a92ef1911062601a8383070e1e0a062c5290062320418988290eb61cd4647818b192d022e2948031085e137c0458c6d1a0220a43ad87590e6a1ea43fc879107460624217838506da03120c4cc81085e0e0c5a0818901fe081c09b8a95070202bc3528be72446273a103cc81020a33e40c58c7883130e1409a837b018b4c2c30d408b8a5200c4217803507060e1c3c98c9118ae040c414875b0e6a04d40c2818b0312061c045831f06d62ec410380c50e962f9c3f891ba8f2700d41c1838719361e0e3c18c7d069e1e4c5d84c9b82061794294803110521d4c3ad87590efa1cd43fc82f3101e0dbc30c4c9788aa33ea647c42f026a04142258cf8991310bc22584551a1a3444643c4b3055131ee410865e98f3112467d44df89be320418c8d0098d70234022800319ea321c681830d005a31ac41485231a5531ae67a8c8702060c34016842f070a1d6c3ac87350ff204d40c58d2308aa34bc1a385270bca31aa629c01b016d1d3e29385e503de0bc42f3c77d0ea5137e187830d1921081e29480310722075c102820726110bbe07b8c5c855304242f5841c841300d40eb8383070e0824103874f0e16160c043828684d32d041b58a70811b011400184df190e0234144829119663332046c00319ea0c1c01a8383070e0234666834f1a6a2ec2046c103005a0c1c36f86d7263231bc68e8d2b0b0613e42848ce1072a148c41487530eae1d743be880704d21a8435c85a3011a172c33a8d2684d300d40eb83870c6634bc2f286ab0e9e0bc41048bbc811b00b41838c530a460a7441487530eb21d5c3b5877d0f22201c0468ccd18de160c2808ce10b46172c2e185771a4d02360818035069e161c134826d05e60e0417785a305560aa404685e70bd21bfc0c4831f224d31b6144829119663322628c00505e520a601a81ef03e208c414482911966331a3c9c2a518fd137e1c184df105232041838be3069e1e4a414c52900620e0c1c3831317c62ed41b4836b03e22d1c54d875b015e1cd43d489d3180204dc1d182cd03961c0490e44df870a137c64084431a024bbc67844df89be1e4c21c8443087e31441f28d5d1a2a353466c85f10cf220a46374c5198a24c646378d491a1613e42848c558cf218c2628ccdb19a6332c66a8cd10be2330c33c882989f218c23c9cc7d0f074c6464483e5191d137e183834f07060e7c5f044198f3a20a2022c003193a326c022830b09bd01161c18003193632840228c97069e00d41c384191761181617987830e9d022637d838c808b4c6465283e51959001e0eb8089008a001a26fd2f1195d041e27c85090c55022e1c1838517a60dac54940038006022c65b8383070a0bf493282ff003617cc1c18509070e0a1c64b8caf194e328463c8439006a0c5c0838419854a3262083c383070e2ed45d8845d06da0dac5de84d11509022e0458cb7006a075c1c18385070e34e48e4810705fa0bfc969801b0bba1424143841921c232446a78cdb072210e42c38d1704aa095c63b84df1ab510661c1838505fa0bfc284838700360a1c9698107239234e401a86df0dd21b5c20c8c8318fa095c35c8c7f191a176c35582a50b962f4220cc383070a0bf417f8509070e006c14380fd020e47240458cb7006a1b7c36b8419199a1ae43028ce0883300d436f86d7070e1ae420c8ce719a6181615283170d562ef220cc6df0dae1ae420c44df905e14e48bc4419888600bc1c183170d5643f45f6881b06d64c32083d1c91aba34e46958c8f0886041c68a43d5853e32ca083c391006a0e0c1c282ff25a61424117825504ae31bc63a8d5919da3364020882f0a720a943d090bd041d022e04585250a3e34aa045c383070a438429092f51ab9000e17380030a52149c98b400387aa34e43c984df196e00d400181071a961064045823119d5022e62a8031011510668e48d5a820f00d408386590c0a0c4c20c82312369106665b841918a200c41c1838503de1d6c39a8135030a313418285f30d02345a302c031196e0e0c1c284430632)) (q (ReplayFast.packedGroup 6 0xd8c0be81792716090c6eb803724950e869b882df15ee0db457240c58742031414d85cb0aa613e47168f6724024dcc31182811eae09827c5c6db24aa0dcc53f4f578db61b9c0198e99012e0a0c05b80bb056e03d40ba927f068e0cac1b04e2d8b964df2062c3a10aa613e40628e2d0a5e0a34753809705060ad49cb82609c5b03141d085530db61b4c35c853103ee3d1c12a8249045e13e4146937f05b60b1c9928f0f1eea4de46d640c58742154c7168f57018a0a0413080331e8d325604b80b6850313ec27c84f70db64da41948301002a05e411682b506c503167168553018a1fcc13040c589f613e436d86d305023a9c9808ec5069e32545a086bd0c520c24710819701893256671837519293d9e5a7836716e53d5e1d08e2d24013d461678a6e9c6b004c03e4e2d8a5e092412a81f71c5a38d47a3c4fb09f21b6c3738e99012e0a0c05d80b7056e05d407c93829c6b1b6c36986b909f6338c71a8e0d06160c5c6e391c31ae938d627d84f9264a4e4c7a38f511f160c2c18b8f67238638d27a8c2a5260a42fc93a4f47a1020c2c18b8ff5238639f2716c6db0da61ae427d84f90dce3d5c79d8e2d09be3d1c1f18f511d32025c14180bb056e05d40ca938386c249fc9c0c32b1e47044c1804e9986c649540be80ba9c5b338c18583171e46470c7164ce396a60db45a043a1a2da0e842e58ce304720a6c27c8b4f06ce2dcc9c18e9707ca137c74c52018aa614c2671c29b15e50e868b683a10db61b4c11c82431d3a4dac753828d24010e868b684f90a2a0e841468ea726d6025c74e82830a720a8c77093971b160f1c93a9379217a0b6c671537980560f1c9b2c04124ea4c1c03843a1a2da13e436d86d326f24e3435c86bd0c4618a457a8aeb15c23b842ac83a126ca3a741b38ae52702025c9ca93999b164e5e07b8033016d137e36d83f909be0f7a9cac041012e0a0c15185bf24ea2ba486787651dea1c941e7807115de037426780b8a7033a747538363054a06b415c8adea6cb13ec27c86db26d63a9c9c0936515ca0d3c7624b2795e61684593539387f245129c8c2d926fd4e3e16f938d95ee0dd4570538b95ee0db4572817526e94e2602783baa6f31b6c3698af30472090c74e9201a6f248049c3c6230d714e162f2810305e54e0e27d84f90db64dac9c0d36906c60ca408b8300a6ff0de41b88c18a6fb1b6c369852f0d724dce9b98baaa2130ff4884536b89f213dc9b5537b807a07e2900c4f909ee362c02692010f9e0ad49b48ec51d4e0d3c5b9855b16e94de627c84f71b1601343e7936905be4dc29bbc10326354dd657b837b14b54dce1ba8b4ea6e32eac1b68b72a6df0b442b1536d8d562eaa9b5c2b50452004c14153698db60d7c1b082b526cf027c1414281856a0a029b2c4fb09ee0ca43e7801506091b060ef86c0a2ff10ec8bf418b8bd6062a8a5d2c522954afe8bd92be82c707240b15133839244ca92ec1e324b948d6168923485f3143c17c50fd862e43f23a7c30f0e9d329e28b8ca6a14701548515251838a494290bc4c7242d4cd608b933489db073427653098a3a4c2298bc51b262d32be1c18caea53f12a494f5247818e491a90cc16d243113ae26d84eaa6771be486c510d82aa4cea43cc65510f142c6014910c8f2708ec3c944278c9a109a417c391105d20960ec88249033075440c44e389c642c29b1c2c30592228a9b0c00f002246a29afcdcf07ca372a9aec5cb15e54d6e2c3826aa6b3121c1f053578b7209fa0a2d0c302894d5629f85410dd54d1e2669346a6a718fc192535184ba14b4131534f84de339a9a6c09701260af29a5d1e10f820fd29a3c41f268d4d2600d800d01f2065405a534782ee126a9a2c06d252d4d0e37086db0bfe46a29a0c05707714cfe2a383baa67b014c0dd533b84320cf299cc1d1019606ea743c43d08863a1a7fec25501053fc629c820e9c9b3934187830d1ced393672683191fe1393e99c8ffd0632393a99cc30f061a3a3a99bc3c707863d028f6c25923d90d168ee915b0a5a0d1299ac1b1035e4cce9208302a663139c06781baa65f071c0af529983be0e642a7914690f3112c94c487790ee21e4289532d8382072c0e38982a6570d9c1b58aa0953b0d9c1b58a9ca65316dc28944ed85a2030438f84eca64f028424683e0a64b025c14253238da61b6c35b520b89c6482a94ac6f925294c868ef82df263f1fc43ce9138a63717941784c0d8df2072460692aea62f0f048e953158be618b2875c02d21d607ba989c45509a933e667c8ac8a6231f54410530f8a5e09240ff516383aa20648b1882498ab14bc62a50e9821e051265cd0e91971455e2739156a22b00cc04b9114a61b10ec30b530b883a12cc0975309848207ba6a7c6791a9d4b5e96b81ee997300b409943bf89ca139c68483bf19714c1e85e87209a7700c469d530583b20a341528824a607025c14147b38e4e1eca980c32905fd4bf62c28750a5f7076428b930ea5f3172c1a782a5178142be28d802b215d31162528c4483130a940c44839808220e297ac10f027949d629c80410476083a886c51d2219487628e81eca3e318fc3fa517d839e1c048be838c8f8b1f141f951e58a360f1c1208564a387043c18142758a5209d28dac52f006e42e21d6c0470a7a0eb28bfc5e31a9a43ca8abc0f70811455637386d509ce176c2035127a34e) (q (ReplayFast.packedGroup 6 0x500e01481ed0ea61d6c3b5872500e2010c7be882520c53f8620585bf27b616fc7f0876f8ede26e2a00c15906794ffe37b90d89fc30b647f053fd802a01f26cfcdad056a367a838ce0920ae0f0c8384cb5996a1d5a9fdcf891b5a0f1c7ba53f7839a13bc85b80e4994b14f465253ad84260d1a9c8d3e1272a2bca6e4cf3b1b92367a95ecf7d078a3e227a1c0c5052e4af26e4c3c31e85328e0f28ca31aee0c346e452bd818a4e4411f93ad05be2e8c0e787010db61b4c35c86bd0c02188c2508ba9257a13aa9d6c0c5272208c49be82df17462eac27e93ad06f629fa9d6c2c91672033438081cf17561b9c0e880a501564fdc5b184bd23c21fa43c492b117324dc485a927ea7234df40628af315e24fec9d68a5b06e64e429d6d395019a13f40e880a501564fdc9d586db0da61ae49c88623244a4f5c9d653fb95e2079457b9375272a16fc57481cf019a1bfc27e84fb09f21ba436d86e70b4a074405280ab228a166c25e91e10fce1fac3dc880b07da17341e7855315de14c40bb849f0376127408a844f216a46329fcc02d03d94fde37486e7216649fc0dd85b902e2087c01153f5a57a13ba9ecc78926a54df69ec937d15e60b744dc53f38776035415c53f188be11f29f7c47f08fa112423853ed82f201e29edc2d927b54fae02a822a9e5b3cb46ea82391b253cb612182371e594ef678093bd1b1540b68168dd7078e402275fceed1c2e0c4475f53dd85b24f729f4c099016d4f9e0258470a7cb11fc9f1c87908f94f6616c93d89deb0b6477a53e185b24f829d1c2d927453bd61618bc49de33bc477a8ee107c63bf29f0c2d305862c0a9e4c059045135e66bc82391b114e8e1698b1a9c1701549e44df181a24e8a3afc53924ea1d7c2b14d8d99463632389cdf11c160f046f3416f82de1c4a6f6c3a71bd94f7e02b846d07794f7616b89e2a7af07249eb53db85ae0b0c4e453d78c7e052c37c93d6a7b30b5c16989a6a7af13bc3f493d58e7a1e2441193d4a6cb009c9b253d5a6a6057c188865a9d0f39ac7438e8ea7a71be49e8c1c909dd4ed676493b51afd4f3e3e18826a79b052c91053cba17e083a9e4c32f04554f1e167938316614f161e18edea7870ff402c83baa7830b7c57353bf8f124ac29dec3c71dc138d60058e34a7770b3c50b53b99dae0f9477253b79b1a0f0c77653b587863b2a9d9c2cf16754ec60138d80a75f1be49b553ad85be28229d5c2df15c54ea62cd8b52a74f073c9b553a583864daa9d1c09705714e868ec84eea73f0e9c231539d85c626129cdc4ef025647629cac2cf05be2b7a9c8c2df15c14e3e1e09016a6ff18fc32d503b878a0f1c81d5189a31201c2768c9b9059a3b4459c536d859e2cc2912c2df15e945d617189ba8167006c0594fe18d4e3b462df840c8d4f0b3c17189aa856f090c8ba40c5856e0a6c36980c5056e1a9c36d8fe1244a3b4429586b926da3b52912c6d30d4e13e436d92250a561ae42cd82cf167a3b242df83e5228a3b329b5d12709dd48963538ed09fc31b4c36d852f0a5a1ae47f08bab0d5640ba7f0c52f0a5a13f436d859b26fe0b3c1718b5319c640bc59e89bd06e60c5c1858a831cba3f8492a810f056a09ec03c9350a21304ac53c46a78d4e14ac2978edf09f24e4c1f28ef29eaf19e46544f478cf211fa353c6db0da61ae4884829b1e8e3d5c5d586a70d5e1aac781857317521984413922517453d5e36d86d30d7244247ab86ab26d54e2e31f865ea6d70a6c167938316793bc67788edd07ce3b62778c3e507d23bc27abcf471e06094414d86db059e0b8c7ab938326d53d1e14d937305363d1a9c1c5bf080d4dfe16f8af6a6fb0b8c16f899ca2130a6c36d86d30d7244248b6524ba34e13ba7c5c17506c13d1e16f8ec58b362bda1d0cf55046e382a15bc0c507420adc769852d20590e86295852f1e010ade36d86d30d724e4406283a124963c0412d8d8b1dc20adc5c083c31dd60ff420342b7818a1b6c36986b90742492c7828f0109f6094437486e7059e0b8c7ab936b0b7e0adc207937d1e8e2d4c1b9831706162a0c7108f8b1d893d1e1ba837b1e8e02ac538537d8db61b4c35c8ce2a6d713e4981480d90462032980c42f0b113d5e98092551eae29bc1bd8b3ca6034c049b48b3d06da2cba9b4c0cd05714c064de89b186da26c2925c6db0da61ae49c8910983ee3d1c6714f8b82ea074431a832b03753d5e1b181ad05713a36595837516790e8636d86d30d724e4406283a10ec63c023d8c7eb101617323b1c6810afd0e8636d86d30d7214b49bd908f1d1a0c5c9c78b4e818b03141d0829b0ec516862d08c188ec7172c2a984f90ec614bc3d8825f1ece2d3c7c582b5260538b61ba8baa8f6314bc57982391d2a4dac7b38f8b169d1dbe1668b388ec7172c36986db0d722eac355937d1da90e8606283a10a5e3b4a1d0c3a10da61b6c35c93908743031476986d309f213dc36d852f0d720e84117937d19c6137c716935122120b3c7979009203e405402383c11fe21d943b187b10ede0eb498283f11eda170413d93969c5b1b4c36d86b919c60b3c7168375249538b636d8b5316560dec15a925514e10e862a986e10da614bc34186db0d720e847168f5715e62bd42ac8ae6a4970dcc59e8a83056a4952900c2b50b81338e6718b7786ea0d9c5bb4f5784723cba716c52f0da61b6c35c84fd26d6) (ReplayFast.packedGroup 6 0x183e30781bea833080c12f41f786f207daa05c2d30586282aa02c37515f11efe1d386430f7d137e224849e83ef07dca0280750b6616d42eb940b09be504a9c8c4130701137e27b86d30dc2505c26f86830a5e189c9ca825f04ca11dc02680f301f64e440ac822c89bf0d0426f922f86ea2d3226fc6a109f21b6c37981c909de1f943dd837506f63a346718b4514e2491c26f8175245e2d2aa0bc375037d5046a088ae6a71f4cdc79c502f847e08c46ce42818de648820fbc28100ea505ca0585710cb216cc0fb902f06ea1bbca0981c7169a2cfc31f8cd2a05f11f423f86e1221a4cfc43c900b271e40ba0fbc0750b665014a05857103ed504e1ba8a1883ef19641a386e108fe11f40ac941303ee092419f86a109fe13f4373837506f6338c53882f503a2032493f541389ee14c443c9395a7864e24130428180ea16d42d98281282e13dc32c847d0d4216943709395282612f4a0081590d564f0c9f79028850301d42da82812809369e1bd8a7c8503182c32c86a109f21b6c1a3837b19c629c4140817503a249541b0828301360cac6d3541786ea2d0aa0ac6e1278608b402a8470a8271bbc350860b272a2cac50c8b45167e072425e80c7250618fc9a583c526d550461648b30a81701d42da940aa81f2bc41648b36a81b28241648a16a8170dd459582c915c13a6e1218237047a3a6aa04c39f07dd501e026807ca80b393403a51fd899e47f2a01c2cd16794f861668a16a7b70b3459b47d98fb2196a726c5b308111c7637c84ee81cb1c740724c73a3b246ea4d5cc731c9a0b4c16489aa9c9b31cc4ce82c3133d31ce16e82d718e5387e0ac833e9be3127c22484d89947387c72683c5194516e66f885b8a78f4f6c9e38aa2a7b7049c0948c02a78f04ac5655109a78e442453853c7824e04a45a3536582961cf4411816104864e2a77cd36527413b0e549812917ad393e56493d71555387e7278e1f1d863c0a6c6c1271df11ece02192e70f6601c2651cca31b193b0e18883191d854e565a6860b174d1efe3df83f4a72313fc27e84fb0dd21b9c3708471252201e4418842aa6bf052c41252fd83a24cc295ec12b169d1a9e9ed86a688c70534231528f9dbe08f46f151d782964d4a89ec6f921c5118e1d3863d08c5438e0e492a49d7f1bf42774e1f9c9e387a726ce4d1d7d42fe1e8913ca0c70e7c26281291cd113d627a86189fc30984109834704c93df659f836716a93d0e59f837314e53cde2ac93fe8edf4f6c353876e9e6b4e449f0939505922ce2784c3c7078a3b5a6edd36d1701372650b82cf14511ec62ac87b085330b641618a3480eb4e0c03a40c580864624074407580ea03dc7f0407589f213dc2e084ff018a01d414582991dea13e49818dad1eea0f0c1fe8f7c9b4f1ba437386e1067e367e1aa81ba8f631bf43d884ee91cf475c0af48258e0248823bcc1170375173631f814b21c501d67f080f700e90f2e35786ab205501d627f8f43018a079403a83cb0b9a15cc3bc45cd879601d427f80c51e862ea45d181e5039e17342a9877984c20a047b345cd8df213bc3f488230cc20c545a743cb80ea13fc7f080dd1e8608bc062851507960a8c17287790eaa07b401480311b950f2e03a84ff1e8603140f282650ae62ea437d8553170213e427b85c11746073c2e684ef0fd21ed41e583f91ede375a2e6c515045e00a40f6875303ca09942b98ba9170213e427b85c1174609742a988e703aa4f0c1fc85cd039e1bec9b59001201218e431d92fc8b9b3cd479f4075a78e4e0c27f8f43018a3f8403a85731b3d01d627c84f70b820fe41fe84ff1fc20fc42e680751e8608bc06285151b3e4c0c29582511b923c246ca8ddb1bba20946d34f09a0c60f946cb82a51b5117369c185cc90274a3c23f45cd89fe031428a8f43045e079427c84f70b820fc41fe83f90b9a0984295857326063c246e445cd89fe3f840628f4300ea09446cf407589fe3f8406e8f43045e03140f284f90a2a099412e85530ae6080c2e68b83059e1bfc59885bf04262d5c03a8dcb1bae0f948a28dce80eb00a40f6875b0e4a436403a45cda70613e49c984f709fe03140f28f4304ba4f0c13285730a56154c2d293b30dee3cdc9af85cd1bf2379440983e30fda13a47994f6f87ca373a79bcf3720123cfe1e190149e6f0b3c8314f3587860f948064f33859e2cda784c1d5005207b43a9876b0e1a3cfc7b7839300863c2429e93f107613c267998f371e12024423f870b0892115c79a81051c4d3dbe7b78f3120fa40ca79fc3c320c63cfc15283e51ef13cfe1f28f3ea0c71b6c369859b0d722cf26e4cdc920c636b46fc8def104b0a9465290bf1049418e014804103da1d4c3b5870d08fa117c831853d0761418e7be906320fb0a944124f379e660f9c79b4f7b830205e42154d9f859e079413080dd045e13e427b93c32726367c9818b3120fa172c7bd8df707ca378a7bdc51500523dea6cfc4f9272613dc9e182030a2a0ad46cf85cb280600a495e8f7b83da1d4c3b594051ef60f0c7b95405904a41841e19042a80736ac6fb88250ed61d4c0f680311bc54af601481ed0ea61d6c3b5872500e2010c7bd882520c1367e27c93930a2a4af4a018d9f1bf220943b5875303da00c46f252bd89f24e4c83ec51520fa37bc70483c11bc941f601481ed0ea61dac83e8825257941f683e83c520c5))))) (q (q (q (ReplayFast.packedGroup 6 0x27ec9e286f909b628b450e84ef0fca1eec90983a5074e288c21093470702289450d868723e10d462d98a1f039e1be4432886723521b6c1bd835114591d262d98a1f144e073c5158a170db628843a49413145a12dc27587e50f76491492383cd23fa28923a4c9fb0c1b0dcc50c42f7831a3fc417b8ba90c1a2a042d98b8b174a1c040e48b3b0db6190c27787e50f76491492383cd173d190ea0b8bac8c1b0dcc0df42f7831a01d436d86d31d1a0bdc5d188e111c646a42718a7d278a11fa271c37316990bde17b8e8d00ea29d42d785b10c1a138ca238621286e4f5c46544e38b661be40e48ff100ea190c38e87e90fca208c3dd94470c0217c432d84e30c7e221a321c5b10b5e1be40e48643286e50d4465460d9d1a0bdc36d86d316be3a3417b8a750b663fc403a860d16de17c4271819d03921d2438e4b6f9d1a0bdc53a85b30df207247f880750db61b4c0ce91b90d7612848f087498fca1eec3a4942716551d263a4836716de491c5b5460d8b6216bc37c81c90dd21b6c37386e10c8650dc306812b18b63d9c8d4910303c6387c46e4f67873a0e641c088de94eb063403a86db0da629d45afc4d10d7929d67b386b902ea49e2443cb2d16b2491c5af42f79d1a063403a86db0da60bdc9b68a75110e188435c48878b6216bca1b88870b6216bca1b91a906e6221253ac6f903921b6c36991091e86052c31f815f0fb21cf430087e90d7612848f042f79d1a06347f8807526da0bdc134ca7504d10bde2d885af0db60bdca1b9141110f0dcc44351418dd21b6c37386e12352440c0f081e3228129d61b9836714e94db653f936786e62d3a746ce8d245f48bc5d34da79b4e2e9a746d3671fe20d1c7469429088e2d9a746cff106ea3a3459f82c9088e2b829b3c18d15064dcc7f88075033a338a8ecc33b067205541144a83a3b22d4c1b98a82a3b30dec1ba8a7085ef0bdc1af936706c1469e1b68b5486a312fc8f087e50f76491c9228a25079a132c1a84747a7b21d1a8d2d3c90701232e46688cb235145069fa833ea25f23cc47a8512888f072438e91a7088d2fee1b989ac8f634f844c2474986ce2cba0cec5af0db605d492a836103c20a0c17b819c888f1be45fd419d803e46a20c6cff1277606343d886db0da6111c0ce84d1225d06767f8819d2871111e7f89439033a3fc4a1d812b1e66072437e84ef0fd21f4c36d86d326da12dc1cf942f088d06767f88375288506367f88f33031a3fc4a1c8ff11ea2072437e87b1024e13bc3f4873d08e64504a22418d9fe23d44799943b0dfa46943f38749097604a40e491d9033a0632865c0a521954fd60d583648f633fc49d98f33039251249fa85a508fe5134a21859b0f61513636d86d3278b13449e254499fe251249d95441807204f2a1ac14b0c7e50d29facff11e6607247f893b328a651049fa84d10392513499153f59fe250e49d994430c164fd2a29cff127665124799545183be078c19c544f8b1a4c0aa24cff11ea206f4a24944d8c024fd637b8ff126da15649fa544ba34e19723d8c7b126d951267f88f5128720dfca2194478db61b4c35c5445859e2cd2a21c2cf167951067f8943b276601d431894390c1a3fc49d985c300ea4db42ac839f20b250fe29f8576a87b00a488f90b0a8770b3c5995439859e2caa994c5bb265131ee63d8462a86f23244638512a86b04ac30687d8a8674424a19861f029d4e0e23991089fe316d49c147618ab24e2a212c5bf0b6a103a1a8c425092d0c9631f814b038e1fa43f2873d0f12208c3fa815f02c20c9c192938b0256049402083511fe21d841794b9fa3fa2e7a77ccef9271550ce53d837316914f6e0f1839d0bfa144a0d4c21303512fee871928317f64e2a478c86510ce144a476c8ed11e2144a46ac8d511ae144a46cc8e111c6144a321c8d911b6144a230c1910175053e321814f0db61b843eb878908c14f1631086baa783072438e93650fd147660e4812923b246929d2d3c117013ba69e28ee898f718f43ea8c7a8d8b108423f466183c2077c9b4446188c248fc20982e70bfd197633086c50cb9211642388450a254e4631e865e8f7b0b0c3de538785922cca8fdcb31059a26ca819d3db136d37a66f49061078e40ca5d0c6f323f51f761648b2a8f8b036c0dd47bd85ae27120fbc6f9274901d636d86d300ea4e440fb46c3879e1f120fbd38700eb01d43618ba103ee16d41618a368d872e840fb80750b6616d436d86d3145a285c50f94330c52289c35b84a10996134451289fb248e0f3c0e187bd0f761f743f286c3103d50ce5d081f7270e28b25cecb9d0826127aa18c373168d50be30086b8a85b49fc04d8282a8431f0492353878db61b4c9c3847e97432e8436d86d3270e2e8436d86d308fe4e4631486b8974307dc03a85b30b6a2e8416180750b6a50aa5d0c5a5167a2e145c68ba7038e1c0427787e90fca1f4c3dd9213074a0e9c5cd8ba108e62d4c5ca812b096e0e7ca10939108892e865c28ba108fd50ae1b88bbca85350a416182d3160950a659e82c915ed493690c924d248d509e5a2924716952e8636d85a50dc22eb45d38b8d0df2072427787e90fca1f5c3dd8463248e484c9228b9b17420e941e6841f284b127c0d58470a84704ac5325421972a2e9c5a98b67283f12dca0f534582964d12a0fc12b283b07240a58c72a837031c3dfc14f0f7d) (ReplayFast.packedGroup 6 0x4a9a554caa915560dec542921315312aae5de921317f92aa61b989b506ea484c5624aa386e60d9c5544a8786e60d9c55b4901920228de542837b177928be1b98367150d27f64fe8aa306d62fa24fec37306ce2ad2480c901059e26d61b98375152124061b9837515b90df637486db0dce1b4c1be48f18b160f7a472d05521160f0483748dda0d60f0c82848d598220b3c5db48cb8be645ba444c6db0da6468422a86bc908b025404981ba80a7014c1dd4461812a1182406c58d05051c7604f81ba86fb15341164299831e02ea0cec14f1fe2067414c819d1fe2053ca058ff1033a0df440680750e3a42e49b0944d08fd20360a782c3145e0dcc4fe437d9fe2053c0ce82c3145e0df451b47e3940604b451f47b1a54211f238ec5d70b6216cc3f18ff100ea4e5423e87b104c209941a3832f07020e7438e47b18b5e16c42d986e100ee4e243d8825f11be08b23d8c347049e0e040ac93db067d06760a782c303391c762eb85b10b6601d4370939504c211f40ef86c52351067638e8ff1029e06744068a8f0f620da45e0944f24551ec67f8819d0e3a053c1bc8bd0864b1bbc25e91e0833b053c39d88451fe2053c0ce8371176d067640685af029e01d40ce837106d2232c44487b10649232e36d86d3278a2a120cec14f05a6203403a837106d2067444483252456078447e91a8864b240c48091a8833b16942ee8a85033a2ed426d81c70df612dc19291e0833b2ebc0ce8bb09113222444591a8908b3fc40a7942b06f2053a406c377029d1f8e0a782d70fc6053c7f88371137d1f8e161814e8fa712ec63947d1901a1972353c5c30d4d1e16093812b15551d260948b0a8e770dc40df46c58d8a11c238ec2d9029d170614d828d1ed911160e4871d0fd2208c37c814b254a3be494142f785360a5c76941fd829618fc9ea418d8e3a18f4893416383c60cfa0a7c2f7031a058c2ba85b10b6616bc7f880750da616943708445029e2e1c59b88d916fe031c30f84730d062e5c1a087bf16c1053e03a82f7031a058c22285750b6216cc2d78ff10da61694370814f0d0611cc30f86250b8223c446a81fd0f0a44bc0e486f30635053e17b818d02c611147f885b30b4a0d04239814f142e287c50d8a1d2836288a0a7c5a51fe206342d9816305ee111403a83410e7611cc30f8701039e1b6c94987490fa2053c27793a10fd250cc26887e2829f1c040e787d3029e1fa427747d396920dd45cd47d196b22cb418d8b5c8e93187c36d8b5716862dec0a787e906ea477c5c284a10fc51cee2d885b30b5e169446a81fd0f0a232ca0d84730b81111603a8ff105ee06340b187490e761f4c51384770b6216cc2d788df08891cee51383410fa611162d98b87166e2d345c78b6109c2031c0e3812b0296057c39c873b0f761d143e8816506ea2e9c30e8b7f171e16cc5c380c70b4a0fcc1e686db26460e7c92384a1173a11123e9c5b10b5e23623a4c0751fe20bdc0c681630aea16c42d786d30dc21d2446e86830fa623c430e87d9a82628b23e9c5af0b6616c446e847711be1f4c42287d891bf1b8488690fb02b24cfc9ed847091bb0d042d787d30fb21b6c36988dd14320dd4516861d0d7123761a085af0fa61f6423b88458e020724288850f09b616cc2d786e90dce13bc3f487e50e7a2114997812b27062d1459581d1018e1d140b280f10156432a422c6db0dce05240a58f7d1e860744a1692548fb316c42d788f11196507ca1b47d3968e0dcc1b3837514f22db45ca87b1a60648aa3a4cff105ee06340b185750da61b843d887d90fa621143418d310c3a0dd43a4484582c60bdc7f88341108a052c4da48459fe234c409581c9096e31ca3e9c8450319058e0b18ff1281d058e7f88163281a06342d982f71fe216940e4941108e62cd43e9806d10cb0534412483180da20923e9cadf15d21c0418d478591a6234428941639fe250340c685b10b5e3fc403a86e10f0a1f4c7f8941110ca058c16481c915c22b8c380814b27351f4e8ec93db08ee4694a0047859fe22194a0882f70cf23fc40b182c91fe21b6c3698ae106ea1ae4a14416395be2cac036812b0e02058a2e0c8df11ba46a20fec8c5118646a20c6cff1031a2ce417b8075145207f42e088e911ca16ec2db85130c3e2d3c1ba9447175517065d18b89038e2e042d28701063611cc5cc41fd831a28a40fe8ba316c6052c5c881c70e024af49d041fd831a2dbc7f88f3505ee01d40fe8ba28827151c9e141fd945207f423b431b874e2d7c27741fd86821ba436d86e70da61b84a0090fb0a9a07f42db93db27860e020fec6d30dd21b9c36d86e1068250042a690fb02b21c048868b911702071c47488e5267e17040fe83810a121634277841302361fa421587d318b620c403c8b91038e1c0427787e90f0a0d0418d86750db61b4c35c8ce726e10c6e17386d30dc21a0c132860103ca2d3c095831a98b7068c0e8849d14fe1284094839f08892e7e29f857a96df06347684b5f8f82484a59acaed05922cd20fdc1fb271529d60ef81dd04b926d659682cd135d21162d885af1fe201d442289b5059a230a4dac5b10b5e3fc403a88452352238e16688c4910f056423d4865a70e2baa3eccb33059a26d23a4d40313790d460a5863f0fb10bde0c68ff100ea1b6c36985a505ee28a450b886510ce28ac51385b32352073c50f874906a2)) (q (ReplayFast.packedGroup 6 0x197a842d08520b15116a1f944396860dd45c2543f86e20de45fb48d191a2234c01154378a06014aa03d4071f5a3f542218e40a86b10fc7d55433809e01faa17cfad078e36eaa16cfad1f9210e4720542b89a21afaa13c6db0d9e176a97bc6f725ed50967cb8f9f07d23e8aa0fc1cf23f11dde2b78569228d04de3e18776826315ac2b89146800304dc0008130a82f150c2bd541584a21d8aa09c0430b96145c1218537078a346aa08ca5d059e29a27f2c10502063f92a07c53f195550362218928a80330d41bd8abca1fb147c87e50a38226428a900c58d24014eee29493ba88a3065c22852138b5a484a984c029261147f634891fca7931954a0053938a9e4f22302c58b2725109e0a9842689070f1424141db83b61812669c6ef19a5502e7d08f9707823e629f3c04f27cd4cfe1fe933ea707003400a8080848b09143b48796801f003c00b8080892712cc25f8c38814302842498182a10b421421c8e8ea33f46c482c519d8a4a00bc221919f0c35444e9c191132339501ea038e47087a38f2a03c441087e3ecaa01c2c905be2f2a6bcc549044d08d66bc8234a7ef284c1678a0a8ba3174492c52018a9248029facdb11f4208ec78953ed8a7e14b42bd53e1a2fa2dfa88fc51d078a010c88f53d99da6375c1198f2ea7ab2b8c5788a0925062bd23e9c1c302521f4a9e2cdbf04823ada8f7cfa11f2e0f1c6d85073878e0f0c83945d1a3de1742817c1e103ba0a8274dc2a526f135e674d902f1af12c0658082cf163d24a613a8529006224a2781c5251e0539667298e61086e39629e1c43722454eee290851b1e014e9e28e85230a52415a9cac5490451446e88d93878a4e14a47d9537984764de2812d387088610e48125387a01610ec801518ba31635a46b784371aed462e8c58443087238028c5cde70876377a78dc5e50c31114601c845123a908d678d8dbd046a35ea78dcf1b23163a4a78dc24104663c6a9c1d19d0876110c7d54235848208d46c853738bc618629b8cf131b6208cc7554b15962a0dac534490da6e20b7c164890ca6e322f416788aa9f730e0423e4fa79f4e36f46da83c11b653e9e7dc83c5078e3e9a9b6c2b51019447e014911f03dd31ce0f18c72a6d700bc2219122a20717f488153618a424562998cf971f320f0c6d84f639f623eec1e18dbe9eb73ad47b082931fad3a867ad82931d590a467508f6305223ada950d2a106ee0dac5b452a194ee0da455744198df610641c64ab5a54229fc1b48ab4a5ef3afc2ac8d38a57b15642e94e819d0210dc73443238c7e0c8a953c1030e9d4a9603281608ba31bfc2e85113a22638fa8fcd1f922714a861bb836b16e54a4e0e781c70382280a93cc47f084611f2925c26f24a92ece1668bb2a3e31be4925929487b7162c1fc83da8dcf1ba4373858d050e312c04d81ba97a30b8c5e850a789961ada1c4c389214d473e234815a8833106432e51b9a20e0e027bec45708fd27067be89c0a34b2164166890aa2c700cc05a514184ca0cbc130512f812e0a825e8c2cd17a11fee0e784ee871316cc1c484088d631fec3584f7d85c63df2639cc730045449e37486e71556473c116512184ca097c88ec033280d063637c818ca2133134a205103823610aa865cdd90786402a853c389082141ae31f8fe293b700cc03e49c19382276a7f8c1cd275d3f8e37d93a69337266c1ba837b1329266e4cd837313b13df61668bbe93830b3c4e04ef99df226fa7b6c3b500b533161718cc49df30b3c4ea4ec38df201a4911819f27ed27de4e582cf13ed2f361529162978b0b8c5e249ef9d86278a4e3c9c705c62f324e3c9c713dd2f361668bcc9d870b3c4e24073a23a01ca4e3c2cf138d1e163c28ec29da3002497b4bc5859a2f12361c0c709c21b0a746c6db0dc25092158c0c70561329e1e080e898e71ba437381130ef1316e0be93ec9897027c4804c4599521af25cdc15908f92b665cd8ad8871303dc1c44b9d82b20d1a56ccad918952e6e56c8c4497130b3c5e74b7b8db61b4c35c86bd08aa31525b7c5f306012d7e065805a96bb14dc6534b4980862ae60149120955701541be4aa98dd21b9c86849018b1a0a1a46fd0a504c12356295943e9113151c1db47b18196055402d46c5802e004c00482192166016a2ddc3091fc50e2607c888911be033c2db85bb0d8a067405380ad015e11fc23e87b10dd21b6c36982a115520784143839d08d2112c211842100462aac99886b9157208641aa855304a242740df8901071623541678bdd0c7e0e249b54ab984c214c40ef932895530e041a3941504b922261fe88de8d8b067405380ad08fa1ec40fa943f11be033c0ee80f907fa222413186c502ae05641be46c58dc21b1246fc7b1080d1b1623886c5073a4ca217cd10d05f11ec60ce85d70f611f061b3837306ea2ae23d8c0a7015a02bc07c80f108fa1f0446f826104ca077c55481df08fa0cbc1c0839d0f61237e23e85af0b6216cc0ee81f51112237c1318aa9a14e42d43d8488983ba0d1c124815915551f0623f847d0b6216cc2d286e1074a4cfc9ef846500b24e5400a826303ea2d2409e8889262a117425087c115522b6c1ba8aa095530dcc1bd8c148f832aa43e091de96930d1c124833e8f6311fc23e86e10d8a1ec48d48b3983ea14c259acabf059e2a2255bcad7059e2a32555c6e90dce1b8402d8471073a) (q (ReplayFast.packedGroup 6 0x1af28f4c14d03a2214c8f48962a9830dc445654bf89ee140c2b481ea9d8f2eb41bd8a8093670b744d94d39861229c265fcd390f8232fa708ce11062a3942708cec71c460c2c7084ec786120c5c76354bd8dd6124459454bb891e060a594d46d08552bfe1668afe94d72ca4535837f037d52e602787ee958f129425f84b7158d52de38186830c4a11da725ce1f068522ee25e84b716411f7616987dc8ef3392c3bc48a991760b3c45454b5961e0b3c57c54b382964a5a9a5c0c70b5a4d2aa58c37b131d1f1642287c4a95f26841668af8a2eb14a48ba4b1f935a0b7457049d5a95e2c7c4ea54af85be0b8c4d04d9f8666367a502d3c7140a04b452053bba48623c49dd456789f2159aa56c7bb24254eee86782baa74f4e9c9dd8ee10a2e3b7a90fc61d0c46144a8bac031243e0e8a58fc2dd161d27d64fa82d922e9279e4f382dd163d52ae92190cea9530dec69c54a7853e0a0aa52c48b06c14b3e12a92cea5d7142497549c985be0b2416e89c8a947179417954a18b6a0e22628c29f260509b61a78c5104d934ee2948d3aa8b3033415f42cb8aba1bf416554558e0a4732a24c14f0bb5506ea0d9449133a01b44c2544980d601a4504541b95ce26cc0338a1c9c3f195470f4f959f2a0c3472347798ef23b8a983c2770d360d92975c27321b9105e02183970e1a1c2c20b92e6817b14bc05e448b8b1e122c1f0527187ee3622924c56f28b9027604e83fb07b947b628184fb0aed062e152818aa3930fdc1dd4e5186260c1c72851b984260afa847c63d28913fb616785d09e0746e487d4e5998060b8c4e94d398f824baa695c3d50115349e1b381be9a4713949244d2182b2195487d833f04260d3268ecf59069e3e320cdc1d1033103b602182370a7a01c4983927081cf039c0cd80ec9a071bdc3cb87991046202ca2a865e9257052c3a54485894a0f3c8f0892b09091ffe1f287fe99eb08ec32f471d86223ae204dc27f01361c72670c2331b61333616885a90dfa34e4a2c4ca1a04a3962634c5010a120c0c8ec4c138592304a5dfc56d0ae6144a57dc50709fe15da3bcc1e51c963fb41868e6e8e1f148428d8525211d17ae28d8f0288a3140427c857885e3140427c857685830784160428f870a05443bc82098c960cea0f5d1a90bb5062e387820e821300d41c1838719c20424666941b000633d40f5818b18d208dc104834f15fa095c681420982120a8410441eb800633d46708109283634ac1c186e90dae0e141c38d270bb6172c5e08bbf05d22ee20c5c18b19c20424a0d8383070e340c12d8afd0212000c67a8ce128360e141c38afb05d22be20c5cce1006a08c411c8ca123da349a084cd2b070e0e0c65e8d1d072a08241448ce1006a0a7c0018ca1011633d41188523060e07ac3a9875d0efa062c1f38d23032e4454634802908a234842f581088317082414f8ca1000633d418382891a56148c0458387070632f468e83e71a46065c88a8c6900521144690818b06d62a12104ccb31a563384666941b051e0e1c1c18b2f0dbe1b5c1b6834f167a33d48e486b88213042410482f0a93f14e42b1541b806a0a9466651f38cea47ca4c5c1c70396262a6aac359266934fe2d6941a9a4b35546a58d3f07ca3492273c4e509ce05fa96bc52725ae4dcaa4ec10508764f2e2f1841c84d74f2c13547918a3a0904858923b0f21284e5098a69024e2c3a8f5d39301b2362289dd459227647aaa4dd27b02ea066401c8b50a93304ac0e4815e8c4f189c30f851282ff150c1db417b82fe05eaa4bc52b0aed525655e8a49024e2fc2a49c127180152460c0869d06c1523e217847ea91b14ac315417b82f6008aa45c1b308e15226348849ea423060490846958d2a1a6428954878a4e10cc356831526e519362a0864d0a25521602789daa9071f3440d5481832e4712178c5eb05e10236294808ca8ff1aac28f85a2826f031c09b4747820203fc0818746a8fb18743119328a8f70e1432586eaa8f318dc370832704060afaa3bc1c500ce4392647c0a3191d425620280cd21b6362602c8d889e1315bc2b485129dd319243414c53801a314a75ed0950459392e75e8319061e392a6c1cd831e123ba2a3ac9a100d2283251dca3b00ce27426c4c54f0775360e6c48d810782360aa39c06d00d6261a75ece1506223af2a38c5b521b651a6a3482baa8df140427c857ca5b3490417f4e7d8a4e4b62307ce891cda0f8c73e40d18026034411590da8c131824307546d8bf217d4375546b8c9a1bac2fc8470a8d303441424053a30e150c029805921b5519e12b8140a8cb1514115519b8d02466a2f7c5ef0bda1baaa31c251235551862978632a35f031c8d7545f8dfe507aa2ec6470c8a144a170c1cb05c203aa8f5c2e324b147a603382dd252e47a489c42cba3d60b2a936c1c524d9516e8f49258a8b31bf495954578e061adaa2ac6cb0ba52c0e292880f0bca35324cfc99f16060b344d350cb876e22242a5c54b0dd530869aa8576978b4b2461049ef978a27ba80bd0cb202d3be61e18fb2998b331477c499f85c60b3c4cf52bd8e860afc2df88889d0f42148d88e868583077c16047d18ab21f4495e4c2186ce308295ec6f7257904de2d69245026e0abaa29c25d0a8a15daa26c5430aed4f769ee89b305c62e024fac9f505ae2ea25b6d44d168e0d9c5b6544d86e20da45f154498ab2) (ReplayFast.packedGroup 6 0xb3c4be8405248e256a0e1c701283d06e60b484a9038505b639d816b82da4fc415386030d4210bc1cc839d08fa0e0426e84e927a61f943dd87db0d9a05ac06e8405088a14d49e987e910461e2437c8399073a18fc9eb938b23ae196c2ab83c5078e179430c9035102e1f1c96f416ba7a61fa441187890fe207243828399073a0e0437c84db0d4210bc3c6814b21c64f5c2d381d70082009c20491d7271613941c788930b66181c05f81b90dd618dc495865b0e8e179428c8619102e1df4385816b29451e36498806910991b3615393f102da0e641ce847d07021374274878d27a61fac39592830d9a213420489570f3e424a366c603250624d49e987e50fb61eec1cd8405126612941e79247243237d4484892f09a216d490286cc8f1b4f4c3f287db0f76180c00c801100ba01f494184050a6b24d449984a5248e4864484892f0b6a481429a86cd919a0ddc44744e9854e180c0b68399073a11f41c084dd0e0a13a441f896d0d9a154c7f846cd854e180c0b68399073a11f41c084dd0e0a13a4345c4090b661a1e38285da89d321ec37c840510e61a1c252855309d21f943dd9247239a21a2343c6f910f621b425284e90fd2208c9c5444590e24f4c3f287bb0fd2208c37c88711262252c0a5863f21c64e2c94185a719ea009c22287b32425181e1cc839b073a1b6436d8dfc89bb137423e816d07320e741c086f90ff61fa441186070c02117408f868710da21fc3b088708d0f073c1cc839d07021be49d08149029611c449c86371fc5181e32d865d0c7e24e22d3c1c9274113761538455288e533a173c51b262e14dc8bc416da7e20a9c1cc839d127625a41c0893710fa0b9c0b6896512ee169c26e88990c0e1d04413865f0ab22542303c87d037a0e641ce8381126e052c303815e89bb24dc301897109ba24ec2878021124a0c0493d89430d160ba4366878d23ad05b60e3840512b2052c301897109ba1a1c3c3929d040646dc48580c70e8a05a40b68899206e250a343c73902be1a1c4a1836712491a1e29a88990c0f049c492453589a214d2173c87d07320e741c089370296180c4b88859038a0b9c39c925112a10b9e42c85ab09ba1e1c3a2860726a605b4173927b1285181e44c885902d216ac3a246038996257a29ac705249d13ae39e882302be0c5c32d42a7854e14d447a892d1302220c49e850f09fa18b4010839d0df60dcc0e3889f09d6117408f932f06ce1cf44a4879702ea0e34057885f05c60b3416e897f12222304a50924b04de20cc36c82bb0602429491444eb838e24f4250897b09d61fa439e882302be0c5ca6b4535854e0dc449644a79eb23aac1498fa2854f0dd443581bf0dde20ec464842f0a1e00841cc839d124a136c1bd8de9111a1fa43f887ed11b61cf43eb878910461e7449191390d0e129c1b6891902ea14d449083810602244c419863f253a23f415387f68a6b136c377838f0c7a053494a9105255e4e443fb92970c0e180c29a4de9a3be129c1bd892311b622324b6c50f09fa142c2828399073a18f431f8877070221b2192c1c9064923261ba83791191259e06691b892bb257418dc5ad063524364ab84051219236e26688da92770e641ce863d0c7e259a398c399073637a22d5c0c3018245c20e1c1c323c21fc426d8399073a43bc495814d12da24ea29ac0270a6a041487987310e1a1f1c3a8841b0b5620a495c54a38c7e475ca51865aa9b3009c28c917e927b0e641ce814d029624f2a6bc6f907320e7432d92950c7e24f249cc9390ab224c2484c399073a23fc1c089088d631ac43f354d58e021bd44bd54d39f2e53467cd83e51f45533e1cc839b299b101c20894cb819e100aa64c48109ad531e1d392128b4f169c2d4917192b2255c485497592ba491c4ba478183621baa19cc64b06710bce1a782f30f0245c2a54c17506b903960e680e4997f52a465f54c58b860fc420754c3916e0e9c45954c1849a08aaa45c30f2245522629481eca4af14942c451e98d0642ae36c86b892db0e044b6493d927a0e044b74841894213042538840a12721a494188fea06f007c285922b015e0a0a6fed48b080525861cd839d2911225e44b8961113d35c610983009adf0e6c1ce893f2422253a64dc399073a052c0a68967926e0e044b448578976128c420c84111b6215a4b2c96512f21bf44be49658dee1be44bb496192f612a44ba495f87360e7464d4897912e12d42608970912f2264253889692af16fc1cc839b01b2100a4a0c1ab034a0662483c2dd2225238e47182dd05922122471c843059a22aa453d027078e374a449c399073616cc2014485a982229a09fc485113212dc1cc8021002204fc471840511260e6c1ce839f208231ac23b847103560f3c92b889691c7218400c8011108201f403488e3120e378421c8d70920f10d42188d6891c70e746b78dfd087e377a46dc17724ad22561cc90511bc221d61e29036908f21d442382c3109121d616b88e2890b225443a817712c205d44a081ad02ca258c2428853015e0da446d44858e02073c3458907090a255a483c3990736100c2df85b3120e42ac4b2491f81b2424a43ac91f10ea0dd44b348758a1e13f443a86310d7d21d6287802110ea0c0493d8367128121d6287802110ea0c0c34994c290eb0e641ce838112be00840088875028606640d291e904120d0445a54c38e06)))) (q (q (ReplayFast.packedGroup 6 0x21c449891b700c6017c482820504123d041218f168413254c8db8905080a252c00f8931040a20f410483af1e7214641c743af803e24c4102816b0cb2143c010839b073a14941c78f4b1e8a178c21b83cf224635bc17483011e410e3e102816b0cb214dc2af82430ffa46bc3868775277e0eba104c16b0cb20e3c1cd839d1e923d347aa8f3d07a20f4c29b851b0abe1ff420b8750810305ac34086790032007c282822b07320e740408405236e08243668863116622e445788ab1a7e22dc23988b5073e12dc242941d078a467a366c06d10d20814436456182d6218ca6188b9115e11cc45a84b708765072242c05d02d61a041cc8019003e1414115820903ae19e432c838f073a1cc481a9039207a178c11d85390a3222cc85f856084134e3c99b83c51e61020643f806d1179007e0b58399073a0e04104834101021a0400f887f117a01b44a9401f80ba13f400881ff0732007c43188b7116222b445c814d1b061c0418985a6803f0e6417084fd002207fc02e8235237a16d400f8fa7047a360a00fc91b06e2007a170c48510c61b34438408181020e641ce838112a221c4432894c81030b840b58209068213f400881ff003202041cc86811b063e9c1ce8381124e22b449087c1047e37b448e42e182d608241a080110032020434084fd03fe19e417047c192ae10144714485890a213c03388b0890b01b4034884285c30e646c183150e2508261708209077f22f443f801909fa1414008839912a602042bd806d10f6372a104c2e102d60e641ce83810412121426e91bd12ae0efa366c06b107d12160d9889307320e741c083bfa32a0e641df848510c6210c45894c310cd12161cc82dd10aa20fc42886cd109d0efe8ca8399266236c442788b100ce21c2104c2e1090a05ac28780210032004404087c109ba08248de85b523ea007c1df83550605007e0108019003e004446880af240a22441b5893e877f0e64998816b09ba46f406691f50b6a080c20287070c960e741c0838509fa45443fd87ff0dd60efc1e18c668fff1b7407c81ba8f83004400c8081073210140b5839d070213f40a487c1236e47d419991510ffe4aac33a909d10d6246c41889248fff0e641cd88b1298620ca3e0c7c110c622dc45988b1115622e40e3870106351f06008801901021f0405792930ffe21c44a5894d12a2241444887012742031c0c391328fff0e64998879f059201b4412890a8f830e6446288d305924cc2366c06d0f8112161708289237e0e64202839d070200640088081090a1b3499882d329860a5c76546cd851246fc0b58659073a22c41698f9d1f2e36c47558fa50056079c2f193c2890b0a240b586750022006404091bf25561212170c16b09fa004436682890ffe15d417090b901ee0992170c28905c205ac3259229108e196c42c816b22fa1284420885710be189442942e182d6192c9148289108e072c170870123f10b860b5864b2452211c2ba8399073a0e04170486780d23732170c16b10fa16ac4a894b700d2535417047ff8d9a0dc449346cd8d9a23a43ff80af11360dcc49348339ffe40341f290148fff1b3442d86cd10fe0e641ce838112d605344bb87012446254a3e0c3a71b991b3600c80110d9a1f0403e87c100ba05ac32592290aea0e641ce83810a1e13f42858505080a52dca6a87ff10ee21a443e8873110621c40e784bd074e4d2a3ffd4d507320e741c081c70c061ffc1ba897a8fff20941ba893c8f8305ac32592290cb615d4117839904c609943e087ff10662124433890500d221ea433c3991ffe401c6e583c5120920ce0b58575073220cc7ff90071b963e5c1e282cd109d20ce0b58575073220cc166884f10ce21ee6e683c11ba9219e1cc885d87860f1c809483b90a61c049cd4833873653423ffc16b0cb20e64434883f059a36c47d08f99215e3e5a3e0c16b0c960e641ce83810a1e13f42858505080a52dca6a87c110ee21c4434887d10e6073c18d47c18a1e05ac1cc839d0702192ca5b946108aa00841cd87c10ffe43d424b47ff838e143ca30845529aa180c0578373112e224445388948f83071c0b5864b07320e741c0801f0a1606ac19980af294e52dca6a860306ba1f02366c16b0c9648a42ba84fd00223d9c3668867029a071c462805d02c21ce43dd87ff080a235ca6388d28fff0064008807c8ff70e647ff8dcb1d9208f4a6147f787320e748079003078637423d9c0811f4d1e7e43182c910d11e36383857523991d1e14f82648d9b42e413240c3909e072c38084ef01861fac4a5872b12ae1e7c482465b8e0e15d4341460792ea2442301c91b124e249449088fd080a0c6c48e40c38186486a2abcce11e2514d685b879e89d3508427744dd8c960cf2254c693234111164b883cf12b10d467e987ff1f810a9e0e283508373255c81b416b82d611fa0b6cde11bd60f04701416b82d6111442e8881054e180c4b9850f09fa142c282816d095223b44bc870109d2256c06192b309ba243c93b81b9113913a60b589790e022204222885d038a255c48784ef09bb05ac222885d059a4c7c4bc444582d613744be8979088a243c28784fd0a1614140b684a923c623b226ec16b12f2111448782a70a1e008427e850b0a0a05b447681c305be22fc254826f235a35c49b444a982d6349c4a3444582d60a9c30189730e021fec3f287bb0386) (ReplayFast.packedGroup 6 0x222e7238e39061e383a319c52b0c65220e02b933c9103028c2c9828290ff05d40cd487d87c2163c35e487781ae008a439c0b101521e02438c25722b521be082841c90db141c2a2854300b6008a435c56f05a21a540c148698d2a0d6c0c148678d221ae2158c5ad05610a6604a829890c73c0c6c493c890c31b8436986828a9715140ef852b0cde439c2f785910a25151e2a3854a90bf14f402382a50762431c65240118022487a42dc011297d2166008926090af0044924485580224baa429c011177d189e00886268d2b004434a464d802219320f5c01103d505ee008817a90a3004492d4173802205ca098c01102611dde0088776909f0044a2e484d80224852425c01128f921260088c72908f004462d46c580221b12421c011265121060089342907f0044960483d8022452a064c011019120ee00892be9067004489b4831802245ea3ffc01124b91fee0088bba8fef004490747d5802246a23e0c01121b91b0600886c08f6700448b0479f802244aa3cac011228d1e3600890b28f03004485a4079802201e2011c0110045144e00885128eeb004487385910c4d1c7638e8ea8855f17941574761835e1e0227fc4ff0a0e15f237cc6f92781143e0e5850e8a0b1414454473f84623382398c6f7211d0b2e0e482ca8e3f1a44853408d80620232288c52b281d0be628882f886cb05e41b246cd806252222f5c5290bd51b2e0e7898a8ce34d8c1fa460780220a8c1fa91c08c07072466942f98c9e0be22d5c6fb0ec11586120943c89271314249455f8482447a2a4c549224d14d637d938a8a1708bc0ee84ff03be141c07b82350afa1a049b842c38a16078c0f082c3235a40bc4678371122d143e166838c8a1707740f0836906ce0a8446340218dfa0082282c2c907e912ee70f847c858712ec1fa81dd03c20b0c14844bb83c6078481788f309760dec1ae8175110913f61f38de0818303040e6871f23c1131e37984ee89770db446742c181b216fc16044af8d0209721fac3f5081719840ef924303c2442c20543f5a05e230c1b888f8874f0e9c3dd87d507ea1b2c9cf44998a6a4ad21b2c2f506c9121637c938a888b1514129918e882f11943a143bf86c20d741d7c59126050e769c8931125710e6e33286710dd50e660cb838f8132481a0c4c0430a7a08dc0c442e1986a2af425a8c3085a3004434b869b1e110abe1878e7c841312bc26384bb188506e64e4899e82d7127c24c869109b105a60b4837506e62b3a0b4cc0506f62a6a09fca6506f62c82075c1590caa4fba040c9e705c60b7c4d240198dfe34d2008c019124a070c00889570101004600882cf003223f2040c0110b86101a00cc3710031017e0e6913a8043073491a40198a1e13f428585050032236443e80211936254400885c310b2103c2d58069038a49b44ab873f12161cac16880ea804302bc1b98898803300442e18019081e255c040401f878a3ffa00cc0110b86070c167837506e60d9c00c801f080e255c44581b91205007e488889f1292033491840198022170c0a794ce80230044493801f0a1e0084180837306ea0d9c44d897f24f62512008c01900be004487b405f80be05ac170857502d2007c28780190a0a0e647d38209045a09841d785b3071e04fc47e837516f6244209fc5b3055e05a400f816b004200441cc839b073a04fc492893712b234fc4b484731d1a050c4b1844502560e7c732413f8b660abc0b581c70cda05a4287870116f604fc301837512ba25ba09fc2af038e1c0427787e50f7616cc0b4816b004200441cc839b073a11cc74684710286181c26981ab06f6066c09f438f855e071c0b4801f02d60e3c1df884d10a221240a58d3f10aa11cc41d91a4877f0abc0b4801f059a01a447f814b104a46921d7c05f258605aa1c7c8fd059a212a170c05f02d615d438391cd02d6017c2ba801f00321414008822d21ee098a157c86b003e143c010830106e60dd41b38861110649ec437416990e2246c0b4837512a905a60e3838f1296138400f89310296254c157890505c2246c2878021060205a4448927b06ce24fa1c7c95300be05ac2d992c285c302fc0638893129505a609388e702ca05a44b0894e855f254c104c16b0f1a017a061c7072399020684c81c280ff1c1c2ed405f803e017c104808100fe030c42d890d080d030e061884d107e052c412885881870064282822b236e0b2447f890b0e024f343cf407f85c20204104805f0032007c282822b02d600441cc82af071e01fc061438f803214141158405236e0e3c0e18936871f0ebc102838e875f070c485438f8386242c0b58399073a25648d787750e7a1e2495889690c9211c443e8149038e0582157c931109e10148db894b120a031c2d68205055e1dcc3ca913912a10b8627e85050af6254c00c801107321eca061cdb10d023e9a040c20900be020416e80dd01862542040c0110032037403f8209003e141411582e1010205aa170c0110032037403f820907320b74998420980be007c45788630296209445c408189fa004434081ff0469018e95192b080bf007c1cc839b05c2017c1df806310660064282822b236e0204366805d0fee0e64202816b07860f1480386750ac2405a040c3991e4e0f0c79240638032141411591b7116224c4609890480bf0b8400c801f0a0a08ac0b583990cf21a0404089531162)) (q (ReplayFast.packedGroup 6 0x6748db80f7052e12bc9de4833851203b40668199057e1b4c0ce86db236e03dc9d1826104ba19dc35c943e833303b414b8199212a20cc14d80f710af362c77583c31dc120ce14480ed070e03344bd81990f7a262420290cf212a170c15a80f901ee037404b829705860a6c6c58eeb004e20cc2a285d905b2279c0558999254223d413e869310ae1ae429591aa93cf0e1c05d8959127606447784959845605cc3c681ba90673c0412193a7018906660cc8297053620cca0a8ed2906703dc9de42d984a23b4a0ccc0f901da25ec14493a3080e0b641c380cd042a20cc10982b5012e0b0c05d817310a206ec0cc874312b2100ca52918085b302ac16c49c9a8de0a12257c4af173d27162398742934b06b40d38198933f1b64367868293330de41bb8ac0932b06540c881ba92f70a5c4bd42d5852e386c22e8e1113a60b5458547bd81f21ef24c5c0cd070e02ac0ba927b11d21ffc49d878112b1262614b829b1c411d7604b875d238d261e1e280c485b30b641bb8abe9307074c0dd497d80a6103a4b9c03304a6465a16dc2c505b64de246cc0fd21d51ef601c8925053224ea3aec09711b2064c02a88328cfb0b5c4d145c5870e0ad42a285c485f70bec28945c58aee0bde42787b281d300c428e80e91002200c39287a90eba1714417812b261103b64c18973052e0bdc144828d05363a9c656944f2606025c13f85910cfa1ef42028ee10a0213e42be825b1b1603b41e189871dd503b628084f90afa096c6c5802b01ba518c74e8041045e142465680710e421c342ec80f911a625dc77580ed224a0c7422f865692ef461c4be86e28f7b0a6c14b897305ee0a241468ea72606140427c944f195a164433e857d04b6362c04b827f13061ef47708501078625dc7754987876e176423588d292ef17644bb88d2930725cc14b82f705120a3414d8ea7195a513c981850109f2164433e8576930317bc2894973852e0a244b9828d05363a9ca2793bd1dea176c382943e92e70a5c146829b1d4e03dc144897292ff236c03e497d82ea4a024bdc28d05363a9a4bcce35272d0b160208539048600ac28d82c492ef11ac1de80091929158e4749280858b1d7c2b182c5231125d602085391a3525ce0198c9492e31534116496f908a02da4b6c8e9017525ae1c281d10156029407b80f10f1a016c0b981ba92ab043c011471d92aa1c724b4c96912d6261c096898292d704a4095899492d326244e9812713312596a1c8b4e92c7286c50b8a1d143e34fc5114961997207a24afc78108e1257613b859492b711cc4acc11302b5255e33b834c92ab0c647ca49539d663d7c1498fd292a3149c0168d00929f271416489a290d723b41804017802a005c009856910d5125624a8760893b1a5424e494d87060b44375494ba20e1b1c683417d82fa008a4a4c313062a391a4a3cfdf0206396a4a2c17d02f2008a47ec8fd2501250e98f93d2927f52cc1e2938a927b1bac0d8933e9277015402881ba92730a7c6ac49378bc6225a49ac355037524ce127804d0fdd24c629291d2925f0c449bb445b88b64242496c92d125e3a1421e8e66925f10c42198e6e925b3a04745492b86325032493c3df07ba163c24d492581f220ca491c2b51201220e2ec86ea836306c44414899836222622a5c1b10a95151e0d885468eeb06c43ba439b83620e6a490c1b125b11f160d887c4923b06c4a5e491b83622ca248cc1b11b3d245e0d88bea922706c486a409b8362026a147c1b1051d24460d8946a921f06c4999490d83623082422c1b11089242e0d8946c8bdf06c42f749098362432a482c1b11d79240e0d891e691ff06c4a3d41458362051247ec1b1267123e60d8935491eb06c465748f383623202476c1b1248123a60d8927e906706c441948e783624a423fdc1b10ff5238e0d88bde91b706c489448d9836243c2416c1b1105915360d8854c8d8306c4360467d836219f23d9c1b10f65235e0d890e691a706c489a48d18362435a467c1b121a1231e0d890c28dd706c437541bb836206ea44fc1b1031e4342371c1b111060eea36ec04d04a647fa36ac205026d15ee28184fb0af506c68ab86dd0361139e3aa871101d1139627d85788363319c44f8d2509ca11dc22a8d190362227c69286d509ca1b8c224845708fa343c64286590d06178c68284e726d60f0c684418b820a0e540eb80910315230e14f916c9183178c97d48b98a0618c2458c34108f906c60d886dd917245520dbc5cb13f906c645886dd036e06c43718cf31186346418a8317193e32148aa852d247a230419e88c724c9230e4619154918f0a7c1b148b186120c1c18588c71a9e4554642889f1a4a116c45848c79926231c8aa48cd847a45d2464c009244d231e68c88711961231600482289187227c692845511612306296824d22b522fe2a294c0917b15142bd48b989ca1a0423e48b78a4e0c3c78d48b586222c0a459ce4f159922c633a9192915f1a041a648ad829a169a455c2cf145d22464488c1491530024645489f9a96227c6a383e31a59227e1f483e71a3d227637092c2913712f48be47dba4321f6c3f28ba080f7002c03d48998066479a2e6c1c70df61732438c52d10e109b62f2851f0d56161c30c88170ed61df41364897820a10e420d48958a5619dc98a4893897a12c46054891954212d4605488f86323922446c0691b61) (q (ReplayFast.packedGroup 6 0x31612080c4891b026424683dc8fdf236c3f743bb80ea0eea163c5910dd50a460e18b1881d30b1c38380e900ea0a248b68977239a176ca27829092ef03a4144916d058e25dc34084a6930f3aac14e8fa292ef0a2416385d712db19a438381e11966253448986d58b224c921e7c3cf0da924d61c18355195920361a6867c8ebb219c26c4137879e04da241c38502b224d487d42c781d20a248b68657090603dc074834d05120b1c03a85c301ba1d723ded2bb0e0a23d48e6880c8ebb3aac7d18db11f323e8495585230eb9120e241865780ea0a42241c0e928de03c407c828919664c0c99291b70906158e48c8c3089071514a3293eb0ac50eee69a8fb0858f025c0f080f101f2101484a84830506002428083ba852701d46638ced05263262074c0e9080a0b0c03a82890cae425401d80f101f20b1c26f942709063a648b58d5909ee0eec1db86e308ca4a040c78461222611745b64483812e4ba4241896c8caf03dc0748075058e509c7d382891ab24684a1f42c79a4e03a6163857501d10b1e32b80e981ee0984101803501ba170c11780750512101414880f11b121ef403a8fa701d23ad46bd8eaf058e3ab2074c0751f4e0a747d88dbf1fae3eec0748e448ebb00a44c346578512195c12891b700ea0a4420293030b221424a2792e9012e32cc2b580f701f217644bb88d314a6304c2ec82c305121d7400680ab13321af435c8301077e06049894657851203dc12e8075052209942b585710586176432b821904264c0c97488d319a611f232bc0f704ca09742028d8900ea0a441448203006a294c2ec809726da15ac2b882c3287e04c435e86eb0d7217b4318865709a24a0466992a094a701d47b1829d149735ec75783c31d5929168da82d6946729145258a331a7e294a170d28d05c121e643c80eb264534d603a8ea09a5b056432a8e1f06ca23d499a44a780ea129a07ac02f1c1d03be07a80ee9a4f15c4144916a8c9f193c19d4d25850a51c42a280d094ab29546084d238c9e0cfa581c5ef1605348623e8655068d347e2ca85129a37342412e465f8dee197a077c0ef118e01e268ccdc71fde0f0c7f545258a4a14a49b08f048c5b14ac2f7862c9a1f02642014d098a8a241214cc0390531341617893029a030ad412e4cf59cea0f0c6ba4cf38d2e1a6c4294ba187061bac4698ba099c316543264cd38c9a1954116827d23e932e68048f3f1bad25c60268970885b239c2164cb1814a214252aca55024e2b5a657c78d068d32b60dd8ca5822621aa645c90b2319293e645886a940b4f1c5028a4e993f17bc8b74c9b83620ef2649c365108a060a645c335065a098a642c54d12090d9607c80f1037505f61b2817c9903193c3754c7380a208aa633ced51d760c4470949598156256262dc4d909ae11249084b278b3a2c9a618cd2108f9308638188fe9827195423e4beb97d63b742208ee297d710fc2218efe97bf49e40114847908e42325dfc43f12592eee496844321052e8634b8512973f04ac49646519a4619442894b7b9fd60c347364b2998d61174590c46708f91f6e0df8bd7227a30022ffc4bd0fb510862ff88e70842056a581c90b08b92b369b4926e957f00ec64a49e792162626473918c92fb25f421f8441201525f68028443205525ee21e8e5a8ca7151c1dd43c1878239ac6b983c31ce50f0632983c7078235aa329cd69078a398a327c6530c9e144a2c7c58f0dd525ce93c811c91c7348c8cc46738cce19cc37548478886110482945c191ce1172162c46f08f90666336867f0dd503b607c819880eb03b4144807522d90a36921840880eb03b4144916b09f201d4981828d0b810a6e87d847c851b0a24076916b09f201d4981852d04920954146829b27f60b1203ac28901da45ac03a803b269a02dc076803b05860a248b58075269a516410a80230496238c14d828901da45ac27c807523ee4c940bc80cd269a0e1c296803b05860b6495e8781108d238e14480ed22d613e403a91f7264a00ec161934d28b208540118179019a0e1ca1f8e1d0226211e07c81ba906704c435e475d8bb203c407c86eb0176195c3c088e88cfb4f2423e44df8dae1ba42ed44af9a9a04d2241c78126810b6e161884706c50b66838903b1bca0f046f742c78056146c06242c5851a0a6c7878f891b5a3dd416d82c705890b5e43092c2833b1c142ed8075033a1f5430e886085ab135c26c869509bd05ae0b584d485a7080c01a81bb0f1a241214bc7030d71066601d80cd040600d48a784f709f201d49a691f701760a144ac805511d103b614d828912f6025c14b9399051203b414b897b012e066416a82d305ae3b8492183c312fa3baa16bd39727790b4e14d8199051203b416a924327ba19f44bd8097272e098402982d3052e0a8c74e8ee11b1600ac0208eeb194a1d9439282d700e10b5616c828901da0e1c0cc897b05661d7415a829705860a6c77084830a8a25cc6c583c31dd6105c9ef874308d610442ec86eb01721644992817511c60d5c4748513032a15c429582d489070a5c0cc82d9223a4ef216cc29b052e0a24076897b056606641c3875d131212bc24182d90cfb0b4c33e44838536473437687070e0a0b4c1b88999223a06149d38f011dc2362ca47802f105e1eac24187371dd604d420b81051df512be14493dd03330a6c419828901da03340cc82bf00ea) (ReplayFast.packedGroup 6 0x1c1ca2183d1a8923e9a1a5c4db01d2003c578834b07a248e226dc0e9001e2bc40e1814f0d0e0d2e00780e9011e080c2028ae915e248b43f287730f76136c56f80cd03be2bdc1bd836d14b62b940e888e9065e382c1a586898e0e216a26dc2b1248a491c13383cd15de339c572836d06d62bdc8fe8a5a82df0b0c2a98131172e1972047c08f02de15d426d86418e0a0b0c098859f988a468226dc16f011e15d42b8856b0aa603a42ec85d70c861f6491781c905860fbe9d786371742338a1e9c11f0e3905be457808e80c348b43f287bb0fd21cf46a681c909b623ac4778b6517162eb40a593cd018e4914923836d0b4e1d14952806107a604040b743a9943641ac515408fa36e03a407b808f070a0ea438283ef068210142cf92932892070c59b8ba5170e2dfc37d838d1f4e1f0c3cd459f8e0a03a4a1392bb289219047d3859f16fd19060e8893d03221af22cfc0e9143a2e0ca24894287df003c0748af107a32b841a681c30c960d9c0a788f515c90ea60748a83011e03a4917838501d2070ca248ce302ea427c19583648503003c074938c811f023c38280f7068609840ee834709be509c95d885b105a211a047c08f01d248ba047c08f068d059e0e491bb0fd21f9439e88230f76059c59e8b8516ce2eb45c692131a9a24fa0b3c1c923761bcc1b687e50f761fa4411873d16ea2d545978b6916d624fc909408f81d21c1c3de406595be22844528a0915c62bdc5788ae915ce052c37984db03924f4406385ad1a7e12f414085a70fca1f9c576934b00c201943dd87450f720f0c1d49247248a05940808aef079a023c1e887190e2a0fbc0c28167241a1a7457243ef8e361a241f786410b3e1d323ded44903851cfe343814f0385158e2b1814b17e9158e4128da68aaf28745ab935f16fd03460688eab1afe08dc74a450b966e2cec8358b2c82c3360c18983c081db070c5bf40d18aae1cfc11e8d92801f08bc00780f701a216d42eb8161118a2c62068c00f01da03441c2822f0a1603e42b1946f2356151429587bd045247d49928c1311e91ef6004893b08c21afa36ec93b0451158e34380ec8a17003c076870501a20e14696847c81db03b42eb80f701d2053c28584130f79142e117916d046903b611780ed001e51bc068838501e203e436e850b23ea158c992450b81da003c11780d101ee1b742028d8901f203c407491ff02aa4a04474850b069a2ddc3ee93308dbb08bc40646d5814a02ac01140ed801e034411780e901ee05840ef84051b12176ca1380f927ca1b548a7803b0f7a13dc27c80ed18a208a4a148e99212e142c23082d90d5e1aac47246d5845e2c62285cd4b17090bde23e847f089a0e020b0c22f001e2034068400f942e175c068864b070a003c4168a170ad215bc117850b05ed003e50b85690ade034432587070bae23fc00781df1742058436a91f482c3034450b85d7001e1c1c11785690c9615bc0ef8ba1070a47fc00a8a1e801f003c383822f01a2285c202856f0ad2175c47f864b01d246dc161869517421a0419e93c9268205044b593d902c250a433a92a10ce31aac80b450b8ce2142a007c0d10e0e285c2eb88ff0ad215bc325822f250a003c5d08b710dba49ac8fa4b7181a2285c383822f0ad2192c2b785d7001e2e849c18385236e287e340890f23b105860b08b7c942f03443258707070a1cbc416896d8bb6509c2d8884691c3074416180f1037602ac0b947bd9f4e35ea397c70701d251246a7438b82ae32c2068c22f01d2034439787bd0aa651bc47082c9071647d48db8d2523561a4c29591a091c3070c6ba8b61174a2dfc03685cc8e5f0344074822f0e5e1ef42eb88e1059219c41c58777070e244a470ccdf0386244c47087768f7b1cbc068822f0f7a19c40ce47bd8e5e0344074822f1aea070c5bf806d1b624a146b58b710f7a48aa1c5ca170e022cda068c0e901a20e2c6a6929312da287c27787e90e723b1c9b28bf594e60dec5b3496d81a203a46d340d181d20e2c6a6822f069607445fa82c9142e47d406691b701a246ac8fa822f01ee454495540d189ee13e406893eb11d20a121c5c70701d22fd40a7838b0592285c8fa896d2399285e59b8b2d142e2cc403693cc97eb35bc0e18d7b038e2d845d3806d02962fd253bca7706e62d0a6e3c1c107191f0e3e183a524252dc65a6836716e136b62f782ea9b3f0dec5d64b978c024682512c7770cea468250fc1c31b4d13a60e18ba4874f285c5138a1f144a1c040e784e882c30e9c0e3806d03862cdc5c38b97018e05825becb7f16fa12949f043a7874e289a6bdcb7f11362e126bac1c3144d35c60a4814b11d2469c5b34d6f944e45f425e8a2c9ad72d341b98a7c9a9f070c9174d4d8df61bd45d64d4b86da2da239cca2d06f627ea0b0c14d02c10e9e0e787011446285c50e831b143d05860b083a70e71338636c8ce09a8f32d40f84d358406089c2a6c0350a99349e70f93930701334e1b88379154d2a561b48377152932b61b1817910d60d7a64cc3850f1a008c0dd8117067d298e5318b1d06fe2c22618c4bf096e2992591cb230966299a58cc34d25552126424802311ce210256ac84f1299294e1c181ba908f0b0c00886b8828b00e40a2443f887e211a251c4a315a9031628e80c4933303ac23e40c5805203124bbc78d069525d611d8974918b453c0fc84f71189)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16969468b2287e70b0c28580f7001e02bc06387072576216c34188d30c4e0fcc955837f1862136409f8a63073e40122cfd2bb0e0e216c34186270be6518207dc4d70ac64a3407d45639ba63e7c12190268aaf1c1c341450b801e13860578cbe879f3cb49fa40c78c26031c1e783468907120c995837317cd120e9958ab2879f1c142ed85b12576137c4169427108d0ac62eb840502fe11ac44140c78c26031a102c4c5099230fa063c2c3068603c407c80f709be101400780ad014e02bc1588205053e09240fa91f5068e233c33c92c30906031c239807709b250042b18169173e1382102c34301e203e407b8405001e02b405380af05620a841a382611b124a4ca1384df0e0e19e496191cd190a2aa42d2892302ca06041aa9401194628fc5ed8bb718162fe40a586c2826f05e43fb40fb81f60dec60f8b25186e2f3c6218205059204da07dcaad14ce2b0c5468557079e2b4a063c5a51112167c2d6850b01f6031a2d6cabd06e62fc2063caad1586031c3df8ad08ac7158c501459f946629222b1ca59147e485c5264557951a0b2453340c7951a031c561450b97f22f6c5db8d3f180d13868318aa089b71afc43384d486ff2c34592837f14cd0ac61588343068e4b0c33c86db23410bee13b82fb06c10ac61a180f7001e02b405380af0586073c20280f101f20d1c38385750cf24b0ca1384df15520ac4124829f03ea120c26d81ab16be2424232847309b24a1c0b3816889b70d8c65f42b18aea1c1c8e692c3001e0a8413082671202080c2a48181251a46ec3f287730f760ac2247c48f09ad120e374884888c71f943b987bb08c50ac62318375136a0dcc1588ac488c7118c1bd8bfd181e491c5de4463950a0ac454c43f3853e45cca3043ef82f6008c26b85c087a3461c23286e308d6005422e94bb0ec10ea63ea8d1e874f204c22e432585861ddc33b91a08637027c1434167a1062eec8d9892c82bf2a5c1bd8bf681f7049c1e040f39be2135a03bc78108ca016a030c6f30d62478202ec1310dd5003e02e8077001e190403040e98262023e382859e801f01dc2a9805d00c2023c00780e914122bd437d80f315c610145748ae7019631ec57693c901d615148f986be81e703a40078a0900ba2bd40e380770aa6052c29a882710421d043c3815f23ae0c24570407780ba0184382808f00ee03cc95d85db221a4cfc23e887908fd01de0308705239a017403080e9001e023c07d870500ee080c97f8035284e25c41e8407780ba01840b380e9001e023c07d84050e0a098c03b85fe82cf0174047800f01d2282457a8ae3038e052c31f840501f6059c5748af1104a080c9d793d3078a46dc3f294ad15bd017603080e9001e023c13e88a306361ddc02e85d718410c6e074800f011e018413e945515e22b7c202922d15d21f9406385ad0f760fcc92383cd15de47f416bca5b05030dcc570427d8aea32dc38284df04f90176030800f01d201742ba88a3144901760308705011e03cc65b805d040600d413ed2bb10b60b5c416801080bb023c07480610e0a1014131805d00ee17fc2ab40f381d20184047800f11462bc40ce81c280c303cc03091b7019a47d4047800f01d209f41098a0915ee2bd45738af126ea0c940e887e906da10143eb8ae515d2118c2418aec84fb03cc03091b70406003c074847d02ce46dc10a85b501d22a0c0668661070e07449a6885082cf282457a8af1227a2b8a07dcae7143a19445bf40f380c21c1c2da91f50cc2003c074872f0aea15bc57b836d15ca09f456a40cb9b12150c9e483b680cb0f94802406181d248bc07487d9038e0a0418d806100ca15c42a281df0bb2175c2a983ef0c85019618d800f01d22bdc9ba91ff06da0744065805511d22b92030c0610502023c33e406185020c6c2a9808f001e03a41d384050bae1764032856b0ae203cc53a8d4d01f6018459b8ba516fe2e9c5b08b870c7e4e2c2e684e10b5a20841e187f50d464022030c65100c2111c7f18b670c6e12f45d0816681f7353407d8b37174a2d845c3938b279e484a07dc651245a018428587e5088e1eec9098b5881e7017407d80f31a9a158c26d8ba50b9a2d821d3c3a9144d0c6e07483a7063648bc074800f271a08641018035038651246718a83213e0ccc47043a7a84e0a0418d84051b12080c047800f01d2019407b83a71a9a194c59b8ba516fe2e9c5b08b8705b218fc94e84e10b5a1a8c93146538ca20b64030844716ce19c43578ca9114e4012030cb3b175a0dec03046519706111c5ab43a78e72258c1d3934708fd0c6e0478405063603dc13145ffa84e137ca24865328150a0600780e90e0e19440ef82810aea15148c2856f15ee192c2028ae90bae2bc447f8ba10d2a2b942ff8aee85031944101803503be1c1c0478281080a362495d92c310b60b5c2d7862708ee1a7487d81590702218c2f991030302518413280fb01e606ea34ecaab06fa11c402685f128c20992328c6510aea101418dc00f01d22ba40478af70dea28240e38adf15ce2bc418d8aed27920192328c08f0502097c522826289b735c4910434b9f4e03b2127c6510dd5023e074808f0696094426d8705049e10146c4869d07a22dfa34ec0e9011e0d2c128873f09b7023c1a58251049e10146c480e909b60ca4a218fa728922a0c84f8ce289b70d1c047834b04a2093c2028d8901d2) (ReplayFast.packedGroup 6 0xf82406c2df1019163e38186828b17162c2c7484d875a3a4a00ec8f1003921260a791f71e6920ee8be8c00904f19e48b34825862e3ae2406c2c917711f7631187b28fb316442c6867287a70f4c44547d5859e2bf23e1c38519011f069dd875e803b0074375471b8e360b7ca0847bf891210aa182c355199e0c1238ac2730e291ef66049181123d1eeea018b008f632b5c2ae8a668ee7101c201875f991e524465e44e58a0613923a6ca0f06da2852282c40b0a091cfe558836d159d1cbe41882be8e3b49cc41e471ba8220b2454747158442144a37ac6e1067d1bce95d81ea8d8f1c1c4a646c380ea254a35bc0f1124909b6185826c89c3071c27046b180ea3d6a351c59d27511a7612d88ae84d31a7413440c5878a031234ec371152919f60da8ca48ce31bec9bf4661a58a216232dc0752891194e27c88548ca3110c45a464f881620ea321c40b0f810b9603a82e48b4b0a7c55f459f853e2a92046c07501191536101854c8ac71bdc95444e18b523fb226fc00f080d062603a818889770e1448c428b85162f32246c23b0ebd118e2258cc0880b38ec7cb8eab12563e920a7c075029d0f4616e81c2840b4a1c1028ac887530c4c18a8e6085f705e417d430d9c7a3ab41868f8e85c30b0c1d442b19f663ab418c8e3c827f0b744a740c7a02e0c549da4065884e11ea007c13f0e0e003c032864b070a20b4158896c802f0c541858ec0801f0ac4032813f002e1c1c063800f080a509c8e685db0b6216bc170815502a20cf616187f685c3192c8ec8385067e080c9ca80af11920d94949867905c20cde14f835f197d0b8615082670636060470882e1091a0dec55042e1a51a118c8dd42b1827e01943258017001e02b4053868105370ceca28878c827f005c0638065069a0a6a065c64f03be0cda00bc0cb0e0e01941c2864b001e02bc07880a703c602b43c680f90376045c3fb80170bb618142d791cd284e03dc202885b018e04f415881ff108e13ec297859f06060ca462d87b1076e1194239813f05c205a2158c2b112020a8200bc7070bae005c37542e19c520f4488942b186aa0a82074c435177e413a065c40500ca0ac407b82e1001e029c0f180ad0f1a0e1406580e9066a0d942eb85d909750b86032800f014e078c056878d05624aec19e838506ca045c3fb821f1b12509c07b80af018e137c27081ff09f614bc18191a119ce158c26b82e08ac7135c2d284ff14c5138603280c705624aec00780a703c602b43c6838506ca0cf408b87f7043e0a8426fc11706aa31a418d44bb9aaa1baa170c56305c24a3456c90171122182c246cadb06e630521e8c2391d0d04fe09f837f1176059a158c34d018f101403280c706820ac41e8825109750f4603280c706820ac400780ad014e0b0c3c692bb067e08646c483d10fed0ac603280c7001e02b40578341214a03dc05382c30f1a0e1423e848d0ad615c412b82a109be0e048c3801506ca21a415844df88ca046c3d887f6891b0194063834108fe11f400780ad015e4bd419690a501ee029c161878d070a509c13080f901e20d9404788cb193201dc22e848d08a7316c65f43d188fa49e41c040c781ee031a0f5d4511099031e03281eb0aea031a0f5c00f015a029c53a878d070a098c95d836504320cec08b87f681d3003c05680a70f1a0e143d883370fee045c1b240c794ea0194007847d21f64f2410c87f705ea10144314065818e01940f583d101ee29d422980e904c9114e063806503d60f4400780f709be080c01a84051b12029c05680af14ea093414f845289bf29d4074826288a74aeca1384e087a3031c03280f714ea137c00780af0ae215ac0f58453049a0f44309c383197d0f4607c80f10bae1764202847d001e029c056878108fe02bc1b28c9f119e0fbc5af846b17420f42229c1eb00ca137c23e800f014e02b406380f714ea1e0405785710ad6097422984050bb2175c6c489110a264bb4285c277197d13fe80290110786374a26fc1eb00ca031c0078cb7080a137c95d9427015e029c05680f704c609946c4829f09c303e423e878108e2204c93c912d06be324a0f5c065018e1c1c2ba827d239a0194063800f0aea32dc44e865b0e0e02bc07b826304ca080c14f81f5006a4b0ca13885b03d616bc302837d155603e431385f122e6005464984d9092d019607b84e10a1651bc27f80650c26003c05680a7015e03c4211857d23e614b42548d3725d9184e00780af0e0a0e1c8f191b701f251942a293eb2356005429588671925142e270800f00ca02b42b781ff0cea19a4057870505861ddc35b91c50116175c37544e180ca03ee38285db284e16bc2d88847011d0196032800f23c61382032c50b001e02bc07d80c70c261014a379145197e316c36380648c6f0f9480d42fb85860bec1b1461381f6003c05691490c25108e2a0854308fe11f43c08471084621b2309c0fb230a031c07b80d08bff045c0dd45cd806a337c11b8c648a171c1c07d800f0ade15a405782c30bae19a45d08cbe87e7374c7cf82371e5503ee063800f0a16478c05780f7080a0fcc14f8ce7229a135c07d806586fe4a34814806520350fce20283f30a1603dc00780ad014e02bc06392ab25da433c97680f101f20b0c1c188cf08fe11f462d842f0f021b1c1b285a506aa40a47678e5b128e148c18990eb06f62c4a2e0c17906c9)) (q (ReplayFast.packedGroup 6 0x3ab47d782411b65289e05480b10045268e4d182e31635287e18483131d51043601c944125ea04341ae43ef81f20fbc1b24a1ba882285e884810b021a0d92255cbe106d62a5a249cac70956124a3eac71b06d61f5458a82c917811f5616f87d486cf0d9c53048ab915627f2507c4a5097e2aea505cb891891281e19883468c8730246c48643286e0ae24dac169197e17440744207840e23124cbc21304c1260e1b9899692fb159c691834692e73acc7e882411b75253e4a781430f1a043c19f497199ce081c1f0496d86560cb41ac8761037508969c982251af20144201487788fa11341da847081a7034c43b496b86ce2aba262c1c3182213145db49638386120a4a7c00b25a9247693286350bf649521acc1bb06b22392462c78d067d22ee68188ee90f717ac293851d20b11f3e00a87ce90bb0dd41b38c2290670d9c61247c1918a0dd41b38c2689272b1c2494067948e2c5c03389e08ba3339c881835f06ba17e47bd44c58b521742255c4ab098a2b4a256c89318290eb656d84ad15a5028608c80a086af3a7c1d68eec802f005c77f83071ff5093e36c86e10dca093a08bc1170601028e0518357050d1c4e0c9896e8dc706540c887c48d8f2c1c1b58a5e8d3f42148d88e83086e39aa33ec71320e640f41e29058893f1a5424f40f38b66509c2ed870501e519363ca86b88c8306c40dd86e301a6008a2e6c07523f5167e38284dc8167003405943b780ea3e9a148c37705210c7e1db83b90a020c7a00fc01f10ba21ea26ec2c31065109e04c8636884704c4887418b88ce2472029c18b00a60fce383800f1c9a176a1e5c42f231a32821bfc96d27190ce60e18ba685ff0f2c81886ad20510a461bc8a06851b0d5c34f418b80a6062c1c2833909ba192c0a885d70e0e0b0c363890e8317014c2ba800f03160e1c2e6867519be345ca57830b062a33c49698c9c8317014c2ba86750e0e003c16186690316175c363892105220a34a57895321390a462ba895301a1062e2ba86690cea15bc2b48707001e0b0c7d18db11f4a1aac2eb86c70f66248445a8f8d061651cc58940d782ae035a063c0931a1d014e0078053284e4aec20485b30bb61c1413183cf05221024921813f08fa4f2403a8a0b0586031c150803b031602641fb878101ae2f7c238418ba05a11fc31b82ff1efa11248038dcb1e4a26d47b490011ca6400c29c80270315031e09f847d08fe167c1f98c8f268e031c4b18a1706fd0fce09f902d0c6e32a4a5782ff1d920c5480542ff87ca283a170c197240d0a468f78290818f52c44d4405380a6003c16185d90bae11f49e480c704ba4d442b581f30c820a7c20482ff05c2338431b897112421bac34a84d7015221cc1f980d781ae3db21f9c47f004605cc09c897285ff003c204847d08fe0b0c04c83fb07ee02d43c08f6d12d6008c0b98139084e0bfc4b940c780a611f49e485d70bb2003c161946f1176102492183f3018e02641fd864d054214b401d84230af9193604c83e1102611fc6378cbd0f824adc8988355099a0b144c140c7801e11fc204946f08fa175c2ec82c30c6e32a422480c70a5a15f432685431bf9031e007894f0c6e0a848978287295e12a484e8c5b0cfa065447483ff018d0fce06885cd07e5253e99883f729a522eea37847d0bae176400782c30812490c09f8cdf052203441f9c3f3129e14b404c848b049d057e45d815e92f725f4729897b1cc1014e029825d26a245aa163ccb3058e4c92029c00f28de050423e80d12792282c03a84a72606490c02993310521285e7618a6a80c312f40304a0fa03a0f1c6e7401fa00e007c6e54a0ba8364f524dacdcb00823c924b6c37906e22c4a4a3c30b062e392231bc96d128e0fa431b45518db215424c3c139031e06c40114971821234541f28d0a92db402481483e3203d238e98c88e292d70b0c5d086d924a9253631086290a25251e80283e7200104fe09f896a87e7251c1f9894c929f251c4a7894c8e3b16d438e427984f202d24b5caff1345253e1f2894e92c70b345054279813209e42ca43f387d20fca4a9c03b2291253e7cd8f29046e373a4a6cdd71e5e08dc7d149479f2e372c11b8f24927f32d40f642e185860e0c5d086d905c223b41af4183802a060a496cec515e524961f18fc48d3f164434f4923832e02e248ccae106ce2b923bac1e10ee9244600784089213150c64d47758eea18ca480c8f90a2522264448f968307004c0c1893a91e30fc4699461b805600bc6b346158c3613c430a43ed879a0fb2477c1c724b123ae02192568cdf24ec8ff46338cde198c3d985ef0c652396089830291c301d44c348d388aa13623dfc1bb11ce1efa216c4d7085a117225cd259071a1bec62344a3841212e425148c597ce0db460a48bb86ea0dcc56048b5a5922f145fb473f8e7e0dec1b58c228927124c56448af81ee020a453c127101922960bd849e91471bdca3b48a1801e3cd40a7945884eb0c4c13a489d870a044c933489189ee4742412c8251c1d222e01791648bff4fdc16f82c91469044e08985fe911334ec7554167a6fa436c4d540e982ce24b422080e8901b2034a5a46278fb2189a441c075047e45d243cc1c3161921b60e18bf090d338f42188e3e90c7071c00c485b870a1e3490581bb02e2135a42ccb6f0be6045e08b811314a60bfa42aceab1c760c647d248518b16) (ReplayFast.packedGroup 6 0x1dc1508267015e4a4c05680f904c2077c0078347214a0c748a0899704320cc470883650fee06fc0b2817b01fa170437d831b0dce160c2c886eb0e1217ac35086bf09aa10bc2a883a510da120c4fe84ef0ab21fa43f293af0f6a208c3c786c90c7218ec1e4865d0c320e4440b877d0ea24c6c1a989148aa3003c150875f14c1118659e82cf175510b65ab8b8316fe44f450e43ef84c2003c1a390a5132e38440df896b15790d863c080d707dd058e22e8465129501de01d824903ba03c407c816300ee42e427c84fb085a4c0c992809728b21b6c541817511d20d843c68f22885b13ec2308a83085a070c3e0446189f601d45418ce3085b52a49c088e8833701d45b7407781e20a7c057816301f2066c12481dd197e339c05380af09ae117447387f700ee10b468385f906bd05e605380f901e20d1c42d855082c7066c01d86bf09a2058c23080bb012e460c134416383ea066c35f84d1049200ec0ee817912c6029ca23945902c505e614f824903ba460c3498179052e15463fb84d3801e134a0b1c6bf09a24a4c2509447001e120c0b189fd0dfa47841a387e90e0611cc3eb8551074a22ac54e9209059e2eba269ca8d080d058e35f84d1099603e4078878d131600545ac81628337134c35f8989007642e427d8a83033605c40bb8175085603a45b649898d7e02bc14f89b489a72e945db803b08c20d9485c84fb01f203c40ee84d909a602943c0878d1312045ca488bb922262db25dcc07519c52ede05784d8974b00ec5db846106ca077423f8703174a1d725dbc0af174f315c3ae4ba5814a2e7e3c084769713003c5c44b9788d22622146c8ed051a1baa5c6c075001e3722135c2a5008e09aa5c4c075029e2e44a2c943a8ebb1d7426a4b87a31215925c0c67515c52df633a8a3295c71394175497392e650b4571496b80ea25922a3c547077912ae255837312d528ce8f682ea93c7278c5194b779f5a41442e59052955f390c5578d6296eb416c70683c320e919762ac865c82d303a435f81689093003c4244b719a3609925b7cf5114fd1d8635a86b30ec12dae659866d0cfe06641ad82c68a4b14948ac45e78bce43b25b4c1df00b2008a2afce051dfa41b42af90888e1f1c3c28b851f20b12d965bc859d185922e627b88b896c3093c2384b5f81aa2922598cb5f16622e045bf82cf03852d7e7d3816112c9058e0b18c9896b31b4436c8d5b0e5124a6189892896032c046df4b5584da3712436c86d25ba09bc2554b4b9fae382411b8f5295b701d49d24aa795b62a9a27fc6a909fd2d1613092431a092d0657082df169d2cde1bb8aa0965f2ef41678c18954f2a9c25f8c14963745f46084a9f953e2c6a24bd2b723020a1434c8496965b15646814b25969e29c45a18b2b037e16a42ac81c100312c8e3588ae0813f06ec089809e96372a842598c0a96333c4478e8f1f04da3c1a56cc27705412b5e56c8ad6962b00ec0ff419f84763f62071c19f01c52c1e7f290ea8aa31ae42a8864c9603368c6e0826d1b5d278e4f1928e94cf299c12182391b352bfe82c8fe91ee609b482b44fd9bca13f46ee4afd87d20f9473c496f817206544b74307860e38e2577c21324852bb60a7876f070e1baa54acc5313d921ae54a886a95d32d145958b4b249a2d02571cae31f592b9603a8d308e2702e401c871295c734ec7594431887a10c47e74adfa2fa2d324f9d1cb18e60aea449c23b1e3112b644984ac93db00e40a149eb8a9a08b217dc01b05f60a1a449c893094a303a258c9ed13d612c44f94adb897a1324550413982721b0256cc2dd295d2b5e4d082c9137d27b625e84a513d92b561668bbc94073f2421b8fd48aaf213c2ab48fda516280a423c8fd115106be0d7884694c749f41d44305897e298a04fc09f06091cbe205872e84db0a541364a4f86e22dda051c59301451a2628386888ca7102c329495583c62552210c1b3084125660e88958944b1b445274077801201da4c5c0f9192517160ef85c4913f02944c5487d85862892169c1df05a5211e0d1889e8727026443e42e787260b9a251c703108d0eb667c84a307592b4e1d4863521392b460e18ba2959f070c59b4a8395062b3c669413b827604e401140b381665102567c37715052b1e1b9837114f92b1653e8a7f00be2642561ca4929221ef2560c14f05761dba55fc9b705c62e8a440d4ab11012af650c89431699087e939821f0dc207aa360c203006a1b0255dc93b04550ea61d48ed5062e384a127c6d1049d2ace95591a301a10dae1b58bd295633e941858f8c94c713245314a9f894a12fc54f4aaf84763892112d0ad123e08920bec17d260d2ab601392a6953b2a745f24aa99f92390421d8fd48f231e447e84aa5842a20f23c8cdbb1d661e447db4a99907a08b254bc44d1f7121ee00693fc8bd721ec2f58ee30a323b7a54ac38305f9181e1388606952711b423e4a8f9f7a3be46e045c187061702546c0d708f927de1dc92fe8c872f444fb43b99812190a06ad2bd01aa03641dc487790ee11fa535d42f1fa1299e70182371e9d190e3218d8909ee4fca4c3c193130d298e2598c4294c303c494449ff952627fc89e8aa08c0f181c15c4a598472090c6d04a538c864e4a4f1c243047e3602219cfab1f6610cc7d649a393460b7416f89e294933024647891e948b50b421a9434946b09841a092fe9467))) (q (q (ReplayFast.packedGroup 6 0x22ba0d7c8c9009200240d7819311b51e0e12a809e8eef1abc82a477380ea4d7237ec37b06ea297a1d0ca5907411bee382937c8b5f252441243b18a5619d422a83b1291909f6428801b1235036e375839b16221e7a047c0af01b216bc04780db0821023e2978b150822509c13e808e8b5f0364216858f0b5d16ee4a385bb1cc11b7616188728cc717cc93d464da88e1a1a2d8c2c30e0615b42b9864c8b5f50ac23f4549a8964f4a26ec61d10a510b636890aa81b302bc06c841087631ad435985ef12010ebe1c292f11a6a014a06cc00f08120364175c52d064a2c52023c3b10086011c6ca40d985d60ebc26885b30e0a022c06c842d234112ee76683e51da5036617583af011606540c880a90b660b0c349868f091603640dd840310e6242206cc0d921f101ce020823300e50ebe2d9870522860b0c35f86bd0a561e541c98543134a100a175c3af032e0baa1d7d15f064b095c1d742eb85861c1435e877709ba1afc29591ab05d6255c02942eb81b60c9412d834c81b7198c37485b5232216c406d800f032a064436e889900a5036e16194470b5e16c4008919109a216cc2da800f054244bc1438195032249ec2f982eb04ca097c06d84bb0a91198e38282c30cc6176c26e8131032e022c26884c52341198e00782c30d0e1bec26886fd0dda1ddc2b48083052e014c331819a8ddb003c37646fd8ade11fa37dc6870e0a003c16186bf0d7a14ac3bb86eda3561b9e04180528d8b1ddca134683a83636c2338c523127d19b662983028cb722e429789808c7b44fc31b46358d7e1af445c852f0f29183e3078afd1cd20f9c7324433868e1b141a64431886610c450145a784be22ba1c5c2c30715160611788af2555143e33c858089d703dc04f897706c912be4b6811687a313ec27b87cf0f0509a607b803704b250ca0fec3971181066e101803503be1f720b7c9fb150629f40b78a5b0336003c1e88990833705bc52d8a7d039229fc37e8ebf0fe21e741c6416f8a1e2a0453e870102de10bc35081c9245a070c3f48789104613ac53d819b14e6052c29a928303fa19c48eb85a7004e14642f28103095d066e31a865504d223d45628967033513ae91687e90e0207240a6863d181a47c40c68865115a13aca6c450f82de1c0c312850f08e629ec32d8a730c960d04341465b94fa1c0491688ad0fd21e2469c923e8a1f1c0c53e87010c6a22142b9856d0aea1e5453f8ac527a2517c47f87e9033629cc3c48387019a052ca3c87b282df29f4336899107a2296c562866d14fa48b43f8879d0e02264431a816f1502196c2878a6e8cb70e1c13e81990d2609a20b7ca7d245a1fc43ce87e9104644e4382816f0cb519b653c8a7d001e29fc37e93d10fe21e743f4873d03920e3452d945f14fa003c31a819b28b2084c539814b293229c21c6c2df071918d653e814f038517e60cb8a1a8bd703c40d783648597003c50c8ae116862cac5a782cb169916e629385292015157e324895e8aa32354a23426b8a7a09aa262c5d7085b235c6d64407801e0fbc2ed870513520dd44d043ef801e39321dfc54323910ede0219300875f093412c805280e700a403943619222101a1adc3112709036e02480da844b42b4112818b08e10ade593892c82f30adc5a5409f82f21a041b0835b03a205e41a0809f001e00e407881af014a065c463836505861afc01180571276098485c84fb080e18d492183bf288a0edc6714361815e0d6e50d809e86370a0c13f85911f15081e2d487d082f30b0c04f803901e203e450d81af03760294657409f80ee1a0404f416586e6066a04fc34700ee003c178817906c212848f6825104ae03c407c809f080e490c5a28657075e339c195835906ca23a40b2929309ae29dc35c86ed040e2c945678ad109d216a497b8ac6840f003c4b58b8d06fa36340cd417986c201dc00782f123da029c16180ad068e1e3403b82570542094407880f902f20d9418d835b06aa1ae4368820686c301dc00782f106c21afc8f6825104ae03c407c840724862d1432b8347013e0ebc19588e915050ebe70894a912ca2c9204fc0f901e2003c99285b911ca195c7088965013d0d8603b8251015e1afc05680a706c211fa18dc31b11ca1bd4a2c437d80ea3ccc5d14361801e101c57d847d01e20d821a9cac7166e29c456f84bf16990cc61d7829684cf283c8be416980ea10b2062c329022d028e5a6889b16a5027e00781bf16562d0c5a78a190ab216a4431409b837e003c59f8b4f14323cdc5a14077813e01dc130809b0682028c2a793df13ee104c5b583648147026c33f866d0682027c07c80f100ee09840078169080e028c60487bd0b7e099a051c0a5001e03149b680a282d3026c33f866d0682027c07c80f100ee0984007840702d230243de82b504cf24d45614169a502003c1be80a3018b195c598409b813e03e403b8261001e0d1c85283ef2282265c1988e1100ea195c1b2809b289e0ebc37581750e124a4c35f84c50942167458d409f815e01dc1308267068219b433f809f0e861194239875d02d1027e15080af04c2003c203809f149209bc4338cbe813f196415080af051203e4078800f01ba0d4c0518605155615246258c5b013e06047088a9f0abe1e4459786ab0b36422c703906f018a3bfa051c0f1001e028c375435381e2003ca23829701471dcc0518a6084cf) (ReplayFast.packedGroup 6 0x6c41de8689082108c61618861133e100c2ca81758aae103a09dc3e91249016e2d2805b0042080409d81970d7e064c0c78017046206ec1b494a9065605d2118c021002e05160d9871280b70084100923d09f604ec0cb814522da4d4402d8017031e064c49d8039295205d492a89550666024c1ac405b85fe1afc8e18bb900b5051609d8193031e005c01c897e8277008405c410f832e1afa02dcab11a3a2fb2010c021082101167c88fd71ec209b47ec402185d644240548193031e016c022801700724aec14d8021115e2c5402984f71575008602d91090152064c0c78197002e043c36081110042231a087c01704c606bc3ef405b90e24aec02282c300724424054805b027223141a383431c9a4b0a02dc193031e21c495d94270586005c01c89ed122e14cc085805b0e0e030c37584010f89016e1a3834d0492253a022c0450586043c00b9177031e064c05486c10ff6014a022c10f053e0b0c00b803916a245dc054891d0d8204ec4c38ffd0f1a016c0698360804318dc1fd8926802f5204084801719d20fa46764017828a08c40108045000633ec6ab80170dae1b7c35d8387061633140578292861732cc66a8d530d560eba149c6d70dbe1aec30942318dae051436f86bb008a0e1c149823106fa282c05784c9156d08c608483e9070e011436b81450dbe1aec1498075097a12fc18580af04622d4a185c8fd1522138456e4293938e12f432140218006042402281450dbe1b5c1c383d50d760a4c01089c70c86331425e8d57061633ea010c6d70dbe1aec1c1838719de33746748cc7087a1ab41a7826d184e277c614802117850a4e1ea8003008a051406e829308b61b5c36f86bb07060d146778cdd198e0c2c35692f2868b042401a848d19fa33c46648e9b068a0954631448d8dbe1b5c35d848d0d5a1abc6ae448d870e0ebc66d830b165d0ebe01a8383070e0eba22dc29307aa000c0a280350dbe0e0c36b838710e21aec66f8d17199633c435683af854a0d3c5e1429382120a4c4388d1085c30d3c5d84293806a33a41ea8cd5054a03746a8937918e222bc12a8d1084630e0c52740458dd21b5c2ed8045006a080c1c288af2472014a022c325075e32cc117800f00720a4c08480450d9a1d4c05b89230ed6026411882e0875f08bc19282890212011436687530ed60ebc17084a104610b86007803508b60f946a98ced05c2025c83e8cd888b700d46a28d3d19ca0b84043809719a20a949ad43afa6320a82118c04502121b343ac87f9028a000c1f48d5d19fe33dc35688b6828b1ba436b823123ba051419285da828b08c4100814504620ebc10081dd0dae116433a862f0c6a0364626845a875f08c449c83af259e0e14854803507060e1c6788d131a2a332c97c8cde875f08c48ee803504064bc413142e9806a0e1c66282e9054a33646648cd70b960b344ee42e9870a0e1c4e08035075e0ba46318cff19fa145c2e5848c875f0e0c1c389c3178108c63a487330efe0ebc6898c9d006a319466f823102111d2639988ae875f1ccc36f86d7070e22bc33a83af0afd1cce399867508b211fa399d2f1283200d20f9c271056a1b8468081f303d51c9e05688c48e472b5c00794b48b4f276c02685a68e4324bc7c646e3889211fa1b4ca4f0dc62d4c1b48bec8dc71a841bc8ce282eb05d448e835c8c2f45d46bf8ecb11d63b522b2c09f0699158604f8264895f23b425745298a52508c52f4529824e1d22065c59127be1ecc34a828d019513b64d08b0d161e13b457c432d8da20cb443544e7908a025c195891c855b0ab441543d18bc64c32122c06d038e1bfc2ae824507190d2645486e3017102f61ce8936807f00fc07b8da8807f037405e8f0b0082139c1e88f71005600fc7c185390476146c03887210e4e42f440187930aca0c7432c83491ed500fe01f8ea512a60f461e8803f1d4a095c7b543d187a23e0a273c03f1d4a33442948f6b09ce1e0a294c03f1d4a003c7b883c707863e0c3cf8f78882f110c49843d19ee202f478580dd0056146c1e389751eba172c7c2414588b202bc04240bd807e3a9405e82491ed502f67b5803f1d4a00ec1e880bd1f0e14a47b28f851ee24dec719844302890f4620b803f1d4a00ec7b880af0ac23e1c0428e3308860f422b0c03f259a3a92294c417007e3a9401d8f7122da02bc8748e331ed60f4498784431f0d105e2178f711f0a0f4471983e908ae3e021e8c03f1d4a3e1401d8f6b028a3d941e88b14828b0c247b88521007e3a94007930f1f0e1aac2f2861910361ea441794151f05023612688bc807f3dc40468f0b001e03dc6d4803f078e3e0ca0a8f6a807f03dc6d48f5d047a01d407c80f10a52023478581df01ba334455c9175007e010c2178f79082e38cc46386d50289105e21c8416811b03dc0468f6a846714ac655408d9b5215842738f710052010406e823300e21c8c3aa808d1eb9139e00784e71f0614ac33b85770a863de41e18f708ac3003c668809f0e6636a42738da90082037430b85608e671d8c7c1461780ea3d721cec5e3020a1ccc3fc93730266185c377839c8f9f15fc8d5805289cf0f1c7b84417882e3dfa118c539011a1d543888753217a14a41188075078e49d49b78838878b094c45742418a3a090485883c509cd1ef63a190fb13ed1e7e29694168f23121c647478f8a5a095c8cd478984aa)) (q (ReplayFast.packedGroup 6 0x34a41ca8027012a02fc98792cd1e7208bc0208faf260a0a943b8876d0e4a1c64860806f01fe0404081820f0416037c07081a10a761e2a05fc09520b21aac82c83171486193420840b7835606940d981130656460c17e4077862e040c03b4095812a0c5c18490590d4a3fa204ac0270b4a02540c28f571ee60a5482c870f0d5645fc82584490ba2441c57f8fe9024a01de2f282f2807f0f9401d839501ba03dc0788de31f5e009c01f829f014e02bc7b981d9012201dc803930f259a3ce415c822f00824c1415287710e4a1c64037812102462a1203bc0f71bc6009c07880f90076077405b900703ba00ec0848076816f41647b981d9023e042434f904b15fe041487e8113102e3594011407788921d7426a867f091213aa01fcd5901ee047c084900700ee45b2003d04307d241ec6a08007007e02dc83f845511a61acc1b083af082102de82183e920f6001c01f80b9051217e473d80b71de6025601d80b5012a0d840798410816f09d43ac87f90626110c35590fd0c2a41dc32c86e2807f410c1f4803f20fe41ec22a80d308fd00fe82183e920f6061400385f91cf600bc2908d411a86110c18b86ab22fe194483b8ff30892046c2fe842b085202dc8fe8465017e27a45288c3f20c207148dd80e507861f940ae888b02021d12003d04307d241ec2fc8e7b005e14846a080f901e200fc0038185014a02ac4ca82c30f0204cc83f83170d5645fc32890771fe611242fe80b68267115423c80d38cf2407201fcd41085e110c21c907f20ee17c406987be800f03dc6fb904307d241ec2fc8e7b1a821ab41e1836120c20ff435b907f0d5e1aec22490770bc6001c01f870308fa117c87e9483112d001e83d8d410d76112483b86b720fe001c01fc4d7090252743e3881721f9001e83f907b099610b43508105005e14841c88d411a861bac342868f062e43f4949917f102e206c40e81870f8e1cd4a4e89370266207c22f814d0fc21d0c5af874b1e8a3144003803e8d771adc5d384d88d6f115446986b50d6631ac37546afa08614841f4907b0bf203dc7e180751cf637dc779823d005e07b43ac87f9001e350483f8561063228342948a130892166c9b990768d5b3f0c03a80f71bee1ab44668ef28d5b39ec290802f07461e9c3fc907b203a1ab45f78455089241fc87e90768d5b0c5c184907f1fe61a9622a852f0a1d17e66a085f88cd7065c50b87ae835f06bc93440b7832a2e5c4ca4093816e25bc0498b9688770c6428f85e308761a94a4e40ef802e03ba27bc1d109ed06be00b81ae871b071c1c643598dbe0d620b3c8a102cd18d600b86b6865b1b841964421a62a25f20dac1b5084118ce0ef895882fb1a6c0be427984f202e225cd1390971184e29586328b9b1b845124589845e2aca2abc039130d062e0c58c8a8a6f28d4132451d870632b228bc1d1196113de0ef889e89cf43344b843598bf60d62270c01714351266295877485230a4439c41e183c21c52243c01128ad116e22d800f00ea376c0578b3508b6003c1b992dc88b71264270845b090e279222dc4e10b9a27bc22d898289c317344f782cd06ea2f1c22d8373151112fe1f792c289332ecc4e84487890e12361ba89d0890f0dd45d9445b81b203ea20ad20104c5100604f834287bb1bf4589837314d90f56a2982648527093c14943bd819a1cba125c0cd0c9d027666184870a120274215934911cd01c67378e910a4201c464883e507d239fc745860501321fcc2458d77048239dc021824b07863a3c48984110afe0374117948f0b11092e7488e6f00e2391c09fc02b0b96504c47882a6811b14b404640738f2a2342038c0711cfe3a441f28e6e80e33a440388e23001e04fc2d28e370b0e076404c8e8f0a2e01cc6bb8e470486170c737839100560f1c1f48e8b048239dc65382a70a6e1ff440083f10ea21c343d483dd25ce0e8c24384151d0909061fb8360827f02640388e2300e63244296832522a2176409f854307ee294c2be801d0cd6014a09fc0711c4614b41928099001e3a4473780731aee176430291511c8e324473b83c307d23a2c24588f90afa04fc47f89f280e339bc0398d7703ca3a4400783e51cfe01c41e383c31d1e39dc1df92d1054222a2038cc911c8e01d474880731aee08f41f28e7f01320fa4745848b0c0a45d40388e8f0bb21bac2178c6a80e3391c03a80731aee170c120807124e239da039c00f00e6521473b40738496388c73780731d1e170c72380310a3a01d411f921d2476329a153c51b048620a48628ca6849722bc12a8e608423092c4574073915e096c73040719c5e0ef4737823b0a720104014921d0ea642f410887550e221d6c392851d078e4794038949f00e61bdc15343bd80ea391a1d7c5b311e50d1659e849913790c2e56a89d885d7276c62e804900962652028c203006a3b44028805513290a4e427847c846315d423f41b18cea18b20a2c4591e8d034e2f88b9681670514069803927d202cc23e80b9002e064c5ce884482eb414c70283c320d9051601c93e908ae18da069c039016d02ce23980b3002e1c4c454841106c206cc97085d7080502ce22b80b30326275c22c805b058600e429881b1028a21844cf8c95046216540698174828b005c0a281b108b2016c298844d016600e405b81930586005c273841106c2210420141b18166064c0c78473002e) (q (ReplayFast.packedGroup 6 0x4360728077008a10bc01e8235045e00ec96683a10286110c6b940e580ee0114217803d046a08bc121823700764b341d08143088638aa03bc03d00ee090c11b8f3880ef00f46f182391b29011601e8235045e011403b80211ae647740bc83a126f6230c0908b551b55008601e8235045e08e46b0937b0042230c0bc800f015e172c08689fc80ef011401e8075046a08bc03b82390076230c58a8179259a363c27c85cb07ca0fa41d0858728fe365c53386ab024a02649ac8d9880ef011401e8235045e367401d8179259a01dc1f483a111862c5404c8a670d560c5c6d584f927760a9489f8bbd09962ed2022c003007a08d41178243046e00ec7a981ff259a230c27c84fb07423c341368f2100ee0fa48a2913f033e299a01ec003046a08bc0728f15007a0644461803b162a3f5c96684f909f6011403b83e9228a44fc7e8819f87f6339c47293490605064611a822f03222abc8ee80e526f608ec78a803d1186048458c419181ca08bc11a8f15007a20bc3d28807078e08ec0c8819f118645b478e8f0705121aac18b8587233a156ca3f4191845e064411a403d885e03941e78235007a2abc2218439033e075c0ec403d846a0394117803d23ba067c21b925303b3224c7e541d78be23152072c235045e03940c88dc081cb08d430081d9155e00ec11782351b2236f46d9844303ae07fc0fc84f91b7e0a7c6d1858707ca0fa46db8dbb198603946dc8db50bc60b9a0ecc22f046a067c01e81d926f60a7c0908b0083b336cc21b92531b71067e6e0819f1e3d072e0d683fb093d050e001803900b603c40a180850326231a0e2c2c30a260a1c34b82fa836f4eec22d41a1895227220cac3c3169106462978b14812b000c04a4187819a09bc15c80ad0ffd04de13782bd0572085436d813706c5038e03487410e5a038c936416b838a516c936416784de0d740d682ac825b0fe465f812d18b618da096c0030b6604b412d8167013e00d20b3c67711a904b634085b30afd0426001878304c5022e1178c970469010613f82c7056a4d5a01ac3ef0821005e4fc812d1419000e0b58cdf02d6059c0848035070a000c06e801701161e241a3877f18c21964117815c800705ac627803502ce14e4084851b0aa60e441c186e90dae0e1c00b81a10006022c63f8cc719ba1e240818c6119da176c020823b0b0e0d3c184832103b62ec44e78be90bd20aac0e585c9258e49620b5c1670aa6042437486d7070e005c0d08003011605ac3c485db030e331417483c718c60c2462c4187802e022c0c386e90dae059c2a9816b0bb61e2401a823902120e0c1c280dd015e0d1c32c815d036e31d20c3c6e90dae059c2a98017011605ac2ed8789000600d411c81090dbe0e14372838715da25ac6ac80dd068e19640ae8c6318b20c4463b416b802e000c0d081d882cf059c675803507060e1c00b81a10006323466b8cfd054a06420b3c167002e05aa0b3c0170342000c0458167032a061a0ecc1951995068600b8d2a832b00d41528383070e320c678819186120b820c3c167199505ae0458cdf02cf095c965415d808200ac28d8539078e2e1a0a6c00f0dcd04ce22a847706c20ff4120845508ca11b423583b3026605ac6548675029a4bf41cd94270821053622a8f47195205ac36f8c79011e128c659859482671d8463e412590121fe440285190bc607f42aa861082471bfc6e34121804202bc686410188aa143a07fc5d90bae18b2079c407134d03961fb914481c300ec14f929a81bf010c29e82371a5d034e1ce841a817f04142f340bb962e0b744f040938cfa0c5c1e04091889611fa03dc07513662b9a01fc7950d79001e01f852303ca001c1f2810900ee009401c80331cd60c4c03d9059012207c43ac87f9012602b4055856113c605bc504812901a62baa049c077004a00fc291800707ca00e47358313012207c43ab880700f641642c28c8928fd01ee00383e500f5024603a8fae80ef001c1f2807720b201ee03d84551e8e401a03bc00707ca34a403d803f0b0a02447358319017e378c03b8093030a0a7488c86ab0eb61d643ab87350ff2201c00088350c2a51fc2f085df0dee22ec2e387f51042197a049c00707ca00fc03d8091017e39ac18c86010212079404980bb0172025c2b089e31645024e00383e5007e01ec0488e6b017e01dc18c86010212079414488190eb21fe4049856113c62c2c069c03f0632001c1f2807b0a46034a049c00707ca0244735803f051220643ac87f900f602fc03b83190a46024c069c449209610ec9b984811af9024e40c8753016a021c3ab88070f5a148c2c284d909aa1a8424085a3298a0f5a03bc6010a4607942c2842f236201dc26c84d50d4212042448093051220643a987570f5a201c2d185c301a6103405a83f1010e0f5a069c10906ca11a423b4093821202ec05c80970ac2278c3588a09025205ba03bd1b11bc6180408481e50b0a06440ca82c3053a44643ab880728fe170c069807701e2158405283651f5e239c0b38055004501de8d8842f021232540498f730bfa01dc7f440d3815e104205fc109012b03dc1754091800e0f94084866b00f7001c1f287b680df03dc0d7403f800e0f941f39051000e0f9476f8109007600fc3358e6a807f001c1f2803f200e00ec084806f1bc6095403d916303220654481406f8b4a3dcc04881d90076) (ReplayFast.packedGroup 6 0x10ac394803f0d7a010411186570c1e3bc41898b6d12ca291226ac0ab014a2e7c17d44af89a202ac16180a501e22e7c1d642c185821e045af42378ae619a411b420587fe06ea0a5c07517f6052c1b98204890f01d42438af0840b003c0a7820512ce25aa249c2df1451121e16f8ba2829701d424384930fa6052c1b98b3e892701d4271448780ea18321efc0b315290dde34a93df075a135a134c3ad1da1044623e801302220ddc7d680750bb216141348edd07be148c2ea8de1047a07b43ab88070ea61f1c2e186710d42175c22f84652092121c249947f20a9124e295827f0c56225421792df1fcd121e009863686ef0f9c088426984d21e3c192852d0f9d044600985431f520ddc76c8111045e08f4a5c84fc86ef154c85d83250af904461bb80131f5201d482085430bae176416185c30a460f7c0f686710eb213cc2c187f9082a411c41a9487085e044481f44158a5609fc28943df805200b427e8c5f0c1d0dde00990410d421aa407f904682ff2e144de80691459004e2ec83bf07ee004c0bf846b06ed0446232847a8193044401c91d50586063c0c986d50192055c0dd43a18a5651321c6c0130586481c02bc057002a00e40c781930741041e08383de86ef0d8c1ef426d8a56176411a826d0af90d6614385128647119401e42b980ea08f40f642478db20d6419d42458d4616845a7420580ea2d020fdd3b71dc5079e257862e839b21745f1836d180905e619186ef03f502063dd8081054601b209bc00f00ca01b45188bcb0f7613ac477407982a61fda036c13700da02bc03c800f07ea137c2df92431812080c0bc81cd187a30ac16f8244839b0334057817904e6080c901800f038e12842498691039a079c381854d090d079e3ed837311650736610847e838f45f416f89fc82f328f41b98a00826f01b4057808500f21364102817905be04dc720819f949a524c5644179801e2b2c1bd8c40826f0814990807980da01940578a6506e62c2a036c065026e01b41b88b0a80db003c032807900da070c61e406d80da073c0e38a4c80db04dc007806500f249643cc880b00da05e4523406d80ca01b4615800f00f2070a036c00f00ca01e492c879b0fda1e5c3b4813700da1574916824703ce30020bcc55d09e904de007806517222bac51086ff071a1e6c3f6922d171d01e603a8b9105be2baa032c00f0a1e019403c813700ea2e245c8821704262d6c0bc8b79040601d4510814f1e6e2e4c332819a826f03dc00781371e8e067c10b823323dd067e00794590a22098a09bcb7906e22fba03cc0650a1e04dc03c8178826f2db409b84f702f305e41b88379180905e65ca8375168d04de09b8377286104de0b783711535019628783f500c901e6a23945880cb04dc06680af0e7e067c92194590572194c0bc86db0b7a511c2518f47039a07d432784152712019403c4415801e28cc20a419f8426067c49983470cf210020cfc137015e1cfc23f8c6b033e163c28b80cd0ae6193c2848251042a084c45f800f09aa171409244d5810a04dc1d484d48a2f085410988bf03f20a820e6c0cd28b2073415c450f8a1e2ccc28b83731769145e0578a8a8a1f0dc45da44f58b3a173a275c79b0fda48b45e444d5953630141b78be2856b00e415a44c5801e03dc04f857e8983165c27a44af95c6127e38283ae88831f0c43541f1842e07c221acc671ca20c3c447409d955210d42208fce8007000c04e44018006100205bc003016d03fe00180fe8197000c06541b1800606c224cc0030ac11226001856480e7000c039434980060d2223cc0030cb5036e00180da8887000c3c1443b80061fba21bc0030bd50ec600183b084fb000c13e438b80060e2a04fc003013d10a6001854687f3000c2574225800608921f7c00309890a36001828c87af000c5b843cf8006189a1e0c0030aad062e001818a875f000c6d643ad800626521d0c0030c810e76001866e8737000c30943958006322a1c8c00311c9060e0018182870f000c24c438580062142089c00302250e0e001851686cb000c3ec401d800600721b1c0030b150d760018b02869f000c31643218006327a18fc0030b990c460018d088613000c31942fb80060d9217ac0030ce50bce001884685d7000c49e42e980060e6a173c00312410b86001891a856b000c48b42ad8006243a155c00312190a960018844850f000c485427f800617ba13ac003120909c6001920a84db000c47c4257800623b212ac00311cd08e6001882c846f000c3d942358006235a107c003119d082e00186ea8377000c0dd42098006279a0ffc0030586443c416894c83fb1a040a641f980060ad42a541f3875a4a7c1048c3b098230e20f8d4690e5d079616e82df137a003c5d541db80ea3ad414e8fd683b3000c48940ef81de22ba0ebc00b0036050a0bcc00b02f1073607b8d008333000c0cc419f8c4618741254137819a102c09b4191819a102c60b8213113a09c4a2c807903e505e600d860682872a94330412598120d82090c5590a91043695d805d80061c1402e85da81cf003417a829a81cb000c47c854d04c501de34982c6808b36cc615804500ee0fa46df407793c2039c39587eb039a46ea022c003001e36cc6df83e907ca2d946dd8db7015e181435d403d87ee0c7a010c22f115e01dc01e8235045e0114072810d0042110c01d92cd0741))))) (q (q (q (ReplayFast.packedGroup 6 0x3aac3868251109900ae2eb85d9064a08c422a852508ae10bc0ce85710aea15ac0e9824106c20fc407581fb1c2e357c021802b047107ee2b585750ae2067419282310bb2175c0e980eb06c20fc412084550a4a1124217802f03f608d47738d87008608e61e183a30f421c349f883aa846b08d411c41fb805e07ec1d187a10e1a0d5ca318ed484734fc449b4235805e090429287cb0f8e1e9c40b83a303f643f442b422387b20a4a075c00f04820d841fd822f08fa0264245820b1dae0fc422f80eb11c611bc7518c09075a217c76889eb1d2d074e03a8325046211542248457085e15d42e181d31c2a3b6c7718ee11db2178c082858508fa117c20d87c9100e51fa0e9c361064a175c2ec823108aa14942248457085e06742b8856b001e074c1f28d851dde3bdc70c8223043a4ee448f83c308b5087610e83608447009c1b082c308be24dc3e587a707460f0c77283ff00bb11ac105805d06ed074e1b08325046211542928457085e06742b58e21005e088c3e587a70746215c9ef83ff075a0d841ff856b27be175c2ec8575001e0b0c23e846b03a6082c02e848f0375088e1188457064a38842248efb020a11547828361085e06742b5800f279624dc240845f16be116c42b821da7be0ffc13492e081a7178c08280d2834735a46ef81a31bcd02f601883190179080601682008317062c1ca82e1093a119c24a420192a21d6c39a87530f8e0c6496b949d096a43ca0f8c9510eb61cd418c92d706f643ca0d1c1050bc64fc420d419d833a003c4bc419d8aea11f400780950bae21ec01981430bb2094c12d8259279221ac150875f0c6d038e2ba80e2827315d40078139016611fa09cc5750ae2518c2b5847f08fa003c01c813903a606740078ed10345078e0079108834708b42da8c4d1531067601c821902b243ec152895482ef0d1c23f83c1152d0406080810f85da11542cf867501fd040634e852b0cea1bb2071c49f0c5d035e33a851105e247b41d840c58e4621e204bc6c706e60d9a03bc0770c523d1a03bc0770346069417d40778be6078c078885902260e44062832b0d2606ec1aa809700ee45ac58a87f70682134a05bc0d706c1025e16d88ae80ef01dc080919080ef03c442c85f307221a4c062800f18420d34318826107424f8a02fc2a307ea20c201fc07700be45a40bb803f0586025c9be819d10fa14ac376409780ee017c8b488af044605dc01f88e10d05019e707829d1c89013612f8265009a27aa02fc05f016e070a02fc07702ee3564033803f081e01dc02f862500ce02dc01f86cb09721e6c08781770c02038c20c85530cae238404b844b08fa0d1c1c08aef076a0c6c4ed88de81c730cc4f880e314ad043e05b806700ee017c312803f0d9605dc25c879b0fda48b42748ba3165a2dfa05bc17700ce00fc9ee807500ee017c31289f50c0202dc91687e9104619744dc8ec3145102de03a8abe80cf019c05b859f0d0d017e05b807700be1c1496183af0d0d017e23f8223021e080403380b702ee01dc01f82c30e06188c30e924f046a1a3c3ca81f10ede08741a082e703b626b45a6805f169d0876161868f09ba188c3ca825f04ca08744ed423580ee02dc174422382ee356403b410f82ee01dc6ac8067021e025c03a86c3013204ec1dd410f8cae043c05b817700ee0a1434782e91621043e03380b702ee01dc915924f2936025c3818b110506043c47042018402051403b420182ee01dc10080b7007e14cc161926904ca09742a2839b292d019e05b80770d661ad426882350d0e019a0ffc26504c20bd450340b7847202dc29f80770a561b6c36986e1044618940ff82aa844701dc11180b70db61b4c01f83ef081908e61118077016e14ac0bb814f007e12842678d59032e314c11c922b0cae43840ed842515d108e60bb80770586513c2c693250cc620c205bc0b7044708e427d822302ee16fca27922b007e19b211cc2c300ee210c2f9822380ee05dc6ac85bf289e053c8c886570942065c11140b782ee01dc6ac803f224205dc0a78077007e464425084cf25b61094a2783492456356405b81db0cae2ba207ac23901ea3ab211cc031005a38f211ac235075d088e56f81db943e0c1c70741a19de20c4c307417781b200fc345806682e32d3459589ad199a2d3a087c1a7275a0afa03bc0670e0a01dc161864d02621ae203bc10f00ed030636281d8811726dc16e8af080ef022c35f84cf0942511ca158171007e45b49a68c5300ee030435c86fb02ed030636782e10d1a1a4c1818e11168e26b44838ae080ef314c8b6842d288e195c060870300ee0a5a060c6570d7e128406081a10c99030603a85af037e21e458d883b0ab6444c0ed84e50855022e35f84a1085a05c401f89ab22da22a42d780c10cae325404b9303066200cc11c8451011613b2060c9ab135a2d345958701018105de2d78ade82e303643268067807e1042022c067008901065228869285900fe01f804108b200fc02086210c4a12bc07880a50156074443f839102ee0d1c1a68223037605c416187290daa08644624223895e25020bbc03f008212bc43f86290c4a05dc01f80410c4a003c31480f7015e35642c488e1123105de0578d5901ee003c1ea403f807e010625786be807f0b0c05580af1ab212bc0e8949b01e20ad4052800f08fe1c0c311861d09aa05dc0b881730726) (ReplayFast.packedGroup 6 0x5d2020c57508f9004e1ae847e800b004c0208005008608c42ec900904a23cec82d83251dc215d4a50811f005615c42b582c306ba144c594820b06c61644822828b1ee9010e00280432011011e01f80b88087004c19280051dc200b40159053008215d4a508047023e08bc0718087085e112c5bd8feb1fca41340f487530eb61f1c39a82a9096604d2002c22f0ad6011c0218005002600b42ba80412942019c07180bf04a215c42ba82c308422e6c97740bf8586170c350894d0b0619c2043c02b0b3e2252002c04300ce094402085752942011c009811f00560c940ce85710ad608bc00782c30b863b746c08ef11d2e009c04c93bb0bb2044420a827f1dae160c2c98ea301be06241358765000a1cd43e6845b00d2034c70d80bf025e13c4264808681a70b0c231844b007e31340c540bf9dba047c76d8e1b2615010e0338251008215d4a5080470026047c0158325033a15c42b5800f0586108c29280431dba2fac6c08ef11dc63a5c01386a90bb2044476b80870a120d741438257227e27a46178edb090201a43bc80be810f0b0c2e185132332160c75185a32202037a021c3250a4a0b0c015842300ce094402085752942011c009811f0ae215ac11793f90ea642f4043804301d2034c82a85d9085e003c161818b050e314c28986530c120c2a069c02d0ae215ac11782c30b86130c33885d90b060d62043c5752942047c0158325033a15c42b58779063241546f38f3d07ce411c2ec811104ae40f48cc80df1eed010e009822f064a149402393f90eae201c016802b0b86021c2cc8042810f004c11783250a4a011c9fc87590ff200b40338251008215d4a5085710ad60b0c2e1867109e6160c2c285870c32411c7bb8099277644fc44081c50d2a1d7c2ec844080cf011c009811f00560c9411785c300ce14948028ec9201625ec354802d27f20c64338875909e61c5a033c5750082528402383250ad608bc00782c30b86019c3508705026200fc20a82790b0600943388ec880cf15d407f4041808e004c08f802b064a15c42ba822f0b863eb47568fb101ea148c0f687530f8e021c03380411f2d019e015859e80833eb408f846300ce22540208fab190e3e3a043cead0a46047c07a81ed0eb21fe47d982b10d5220dc279867080cf3ab408f8463112a01041868b06808f00ac19285710aea0a2403a83bb1f62011ca318f96808f3eb4440876680270c94007804700260a2403a83bb1c7a00e464a4047864a017470a40438ce251fc3bb401380ba39b40ce805d1ad200a401580430c1e15d4a5085710ad608bc29181ed0bb20d84009875307e2398c38690bd008e518c72940479ad2389c29e80df008e38c422f919906ba11d202ec325033a15d400782c30272014c23f80b3225e05dc9034043805606742ba822f1f5a38f47d88db30272148c014805308fe07b40a2844d0eb23ecc7d587f9290d00ae021823108ae034c015845500e239b42248e670bc610bc0ce8d69005208bc192852500ce4b940f64043845e0674118842f0892115401580d3008601d47d88fb31b6603ac88c4043805600b42e1822f064a08c4217844908aa034c1b085d70a4a15c42b582c303a6416c82781050086411c02e8585080619c40e586a109ae061418990ea8087034c118844908aa074c8278105072e416c117842f0056170c2ba819d064a115c016852503da1d4c3e381a306c207542eb85d90ae215ac161824107f640f4021870b010e122c105821d09020f6411a841c83a7170c1178575064a08c4217844908aa00ac0698361005a14940f6875b0e6a1d4c3e381d304460fec82685d70bb215c416181fa8447034c1188449209a1154015822f064a14940f68757100e170c81f858528fd03ae3ad87350ea61f1c0168fb303a63eaa069c19d0462115c069822f005610bc192806722ea03ac1208cf506c20fec01885d70bb215c42ba82c30b8607ee04c848b0416088c10e40eb846210bc117802b064a115c0698067033a0174075406780ea019a075d17501d60f9467a40eb9ada0f0c73840d3805608c422a844908ae10bc192819d045e154c069807522ea03ac0fd805d16ea0f9483283c31bf507ee0ce8231085e112422a802b006208bc2a9832508ae034c03a917506c21b3407581fb0ea61f1c2eb85d90ae215d42b582c30b8609041fd8b750132122c105821d09020f6443782358bba144a10ec099045e0f842c186710d42135c16283ac83f7380484383c307ca41a41fb907881d700ac1178553033a0c94118842f08ae112422a80d300ea0d842eb85d90ae203ac02ec36107fe15ac2eb85d90ae2003c161805d043903ae01886cd0ea61f1c3ad873503a645d407581fb078637cc1f28dfe83f7419c1f2905c81d700c436687530f8e1d6c39a81d30eae201c8ba82c30b8607ec1e190670132122c105822301d644fa0fdc0310d9a1d4c3e3875b0e6a074c3ab88070586170c6ff80990916082c14980eb8b0651fa069c0310a4a03ac3a9875b0eb21f1c39a87a907460d8406983f7151e074c7da83c31b71074e18c85e310de4b5c87984812221034e01883a303a60c640fd83e51ec63f341d280d283f736dc7df83c301a5074e7ed83e51f8d03ae01885af03dd00ae192823108aa149422b842f033a00ac07a8ead1d6e03ac1f28eb081d73ab4120836114963abc1f883a30f42)) (q (ReplayFast.packedGroup 6 0x6cc08781130666056c86980ff049a15140d281b302260c042fd84fb10b202ec0ec8473029e27b442a410f81fe093486981052139041e4b482e3140904162a2807e81ff254c86980ff0a8a041c02a822b066647fc0d981050869041e2a28055045605444f6854500aa08ac19991ff21a616ec08385b51701041e2a281df0736079a082c52b235614ac08240ff81fe15148af805504560ccc8698459213904160fc861f00be0af207fc54500aa08ac0a889ec805f00bc01693b081eb140427c80ba81d706a40c840e98e061c7a009c67b0cd2004a071c68100020d3206fd47328e9035e0ec80ba81ab0b0c4528c6d1da1034e0a887f6817715f400085768157003c27291a30779025667981d880f701d46d84071830608aa022c8af01760112031ce531cbe01ec03180950c36359c72e83c700e21e8c3888e3b16ba034a031c0951ace018c1f28e571c7602ac709852d01aa0234126800d0f9d035604a8d6707ca395c06a8e3b013206da055c075047a03548ba4095812a02aa06ac3c301a7090472a40ab9cb6394c1f48e5e8117150c03fc233000247ca03dc3e51cad01c629083a300c7018c21780711ca60f941f48e571cb60264245860502660ba404a8e551ace0b0c03d8e5d1c76172c09f82a70d0e0fc4083407b81ae000413640638c0210bc7298ca112f60f940018e5680c301843648602808f01d41618047001e22844248f3504060acc045848700f6018c5b98ab5001e01d401f836d1755018e0e4800f00ea09ec03f816f007e074405588e917561e343c084c716c6018c5cc407f801e01d49b3407b80ea0b7c16b8047001e121c03d8f35054601fc09b922d0fce1ee40a782df08e6035403a803f056e2bdc53084bd07d901fe023800f090e48b43f387b90fd21ed416f8047001e2b6c243814f096e0e7ca0483eb0ee60f341e483a514c101ee023800f011601fc2bf807a8117011c00780750926282203fc047001e121c450820300ea01fc045913d2755022e03a922480ff01d45798b630df22ea203dc34d008e003c79a814f269a228442482b324e6088418480e100ea05bc2c08280808f011c03a808b00f601d406f8af680f71c040e784ef0fd21cf49be80e30e0e0b0c0a7807501a60b7403f807b01d226bc47f82d1136103a69a2898480ff053c03f937c81c701d403d80e3133a2bd45048ec30115038e06980df80ea0dd458f40d380ea0792065c5e50062522a062c6b30d6a082a05fc1d113ae0b0c36a40b7892209f2043d0c91f610176043814f06c202bc02e94470259021e02e800f010e0d842df80b70afe4fb407b868101a2426c06240b786c2021c02e80f7013e4d4412e916b288e02bc0964087801e023402e911b082603e407b80dd06c216fc043944f016e08bc04f8eab1f3236c47cb84a7032902de007808d073a0a6432b85af0595021e007808d010e104c02e80f7051202bc270868126621012043c05d082603dc262800f011a446c2bf822f01ba11fc7cc93311b620edc7cb40798b6e0d82033c08503a20ad202ec00f0a21015e0ab807880931814009400d897e0032020c7c1095a129425e8832801b0fcc3408361001a175c063856f0d121c1c16181d90cd21a540098a49080606b40d3843b073a014a006c00f0e0e00340d780410092064c0c782eb0db6015c02987431b1211b410240578e0e1a042ed404983c60032020c2c30c8e00f402b8ed0801b0034383800f08e600d43a185db258607f2006c00f0082005462685d5267e4b0c3838015007a082c161800d02e61a2401f85db27be15bc34092e30d2a014c08e828d14a50106020870705864cfc01e820b0baa012400085690ade461c34092e127be014c11280cb14a501263838041267e176a021c059009e02da020c059009e02dc23b403d8db21924214402b8092100a00ec17f0689004e10586950709001625d8ec88003043c0158325000201d40028eb3053a3f4a002c00100ea0014015819d0aea08bc0078013003a00f4a038043086100f603a82891a760fa409d8f6311520efa00ec56b0ae20c9400085d90bae01d4144800f058600741e9885518a60cb45d082ac803b003c1ef4013800201d40028325007900062ba8325000a000400e803d294200ac009403d87d23ada00ec325000200ac2ba8eb32942004e2b8856b05863bc42ec805d0026144c59483628003017401585750002117423f4001800a08bc01e800122ea0fa41f2802b033a15c42ba856b058617642eb82870a2611f4232846706c6007201ec575291d00766fa83c320bd00060158001003a0174744401d800208bc0028041087a45d402e8005005606742b8856b0c1e33d404c803d07ee176400e4043889a11fa020c001000a06742ba856b045e003c038948f22ea2dd41f1838d077e4202000c22f000a1b343ac87f90eb61cd4015819d087e45d4000804307c601041f1820100ce3fd47fb83231a31019e40784c9116d010e36687590ff21d6c39a87530efa42347fc880f116e0dbc1ad40018aea000423f404196ea0904840401d88d60072000c11f000a00ac2b8856b045e10bc22e917527b60104189800080830014015819d0aea11f4232817507c6003c161802b084606742ba8813165212c403485d906c637e2000c005045e10bc8ba802b023e1174366875b0e6a0b0c211819d00020104232841f060a) (q (ReplayFast.packedGroup 6 0x3c76881250451019600080471b61005603a8ba913ea00549d94055801e00541be404f808e0d1c57780110811012603a939d1451004600a8047029e516410b91f7081603dc02482510492027c7f083650021012600a8047029e516410b840b009208dc023814f12ce516410182170092454c017800f23da01d4569809a8093005401f80f7008e053c02a91f6807b1c0c3a1803d03363ba200ac04f00ca053c023804928b2085410180cd081601b4007807508fa0e0c0b780151e6e367a036c14f008e259ca2c8203009e05a2032c04f00ea0124515800f1452053c0239459042a080c066840b05220e0c51192b10f0e20843988a1c809f013c023814f28b2085c8fb840b01ee01941e7809e80cb03dc0278047029e516410a91f7081601b49a6806504ca00ec04480cd0816008c12a81730376137c16084cd092d0226205814f01ee011c8fb806500a901b60e88a8280cb19ec04a8669058d01560708264809f0a8c0368047029e516410a80cd0816013c1c18476809f01d406e814b02dd0126023814f12ce01d47a18075007e2d9c1ba8b3e808b45b46ac8442805f14ac05d402b809e00aa016ca4908b5009e0428062802b0dec5d540139d6e0c3c7c94005820a005445f844528ca08bc009802700ea00040168ec9000a4ed430b80dd0821001645f9271000900b600a88bf088a51941178013004e01d403185b9005a402c8ba901724e240841f29030805b01d400a9465045e4fe43ac87f90ea61f1c45f8445005e151411682a301fa080c2a9831912c243ac0de8045009200b48ba8fdd0236400c2f192d707a2106c0bc818d1839012607e831921d606f46e58dc3023637442f192d7112e0f4437790e4808b0abc3a78cbb116d00b603a80fd063225849fc87570ef6080c2a9806905ca1bfc0f8802d2006046c7ee82af21b21d3a016c0fd21d6061400583c3005a046417d8c4c805b403c938901907ca408a013c063002a154c7558fa51b62254429387530eb21f1c0138f9726620f0c05e92e31f39009e42a888880270054009810f28c9004e2a2807f002a151411680f9019a0954650400b83be06ac0d290d300aa04440658105001600b4a3283110546004c3fb8065022a3282009c02d0356069418880cb0016004c0138105022203fc86981b30406011408a8113009203640b38ca1039901260df80630aa6281437b8ca1147a43645eb404580aa00b4065800b0026009c869811101fe080c0ef8a2700c6154c99681bf140a041c37b8089008a1e5c41185351471011686c8784805b00b4109812c805b05440ac800b0026009c082811101fe0154869855323fe139415183cb026e300c51e89d316162ffc45181be804f01542a28001110e08aa009c00b020a032c144811101fe015486981b3034a151432c8013001e0004383856f010647fc11585b502b205448e593df041220f40f080250bba328402290171cfa254c9da40138016032c07f8055029200b451e8c0317de01240a8802723fe0a8c09b801302d6274a013c04902a2032c02a81df04a6009a024c0ff001600b45f78a3d21a606940d5844506220a8c09b89d31cb22232013c7f7063a009c046810521a6044403180ff045e084c081402d801600b40ac8476805b0414869811100c6409402a8115239d009e046865900160414065828921a6044403180ff00aa06cc0d281ab03be0ccc0898301225a0bf418887f70bba17ec92f924b09b2009c083809c804f018c26c849b004e07cc0168ece804f126c0f98ecf1cfa40aa009c1df0fee2752005c049001601542a28b9b0455002e86980550222032c08280490a8a08ac0a8833303be06cc1e287f723fe10bc144806301fe06ac32c812f00162754013400b83be1c748e585b501821c1c2b781e1001615140ef80b106ba004c16a412f92a6012602480ff037e04b41098001019601540a4820303be154c097863f064e1e1c41081312676197c6084131837e154c2428a3e825f2f6c0008bdd0dee28e40a48553025e054c3fb89cd24462f52097ca39039206345ec412d849a000411783c5020a032c869811100c603fc02a81a5035615140ef8275063a054419987f7020733146d88f8d1d562ab47d24049849a00041e2842f020a032c144811101fe015486981a5035615140ef8659009209d40698102809315cc0008105019601540d981a50a8a077c109864f0c8a256c0da86cf0db6075c9ef841100922982081c063034a06ac13a8333198a009e6d88f8d1d563e9401382ae8197032c081811d80020502081c3c50a8a0154065800104560ccc18e8047001e044407f90d31b62018c7c681031d5600b403f8fa501be28ec3a740cb878a15149ef90d302220154046807f023a08ac023857f0af605640a883330cb20f2c7558fa526623e5c0658f8c823b04745cd8545078a04749ef80ff21a6080c2a981bf025a01d47d193310b3a2fca096ca19169e4ffc59f411d845e15141e2807f011a434c088806301fe06cc0d281ab03be1964334867b023a053c04a812d07ae0b1c15e412d842625aa08ec0551d563e94016938703de1d4c3ac877d0ff20f447ce8469022a056c18e83330e4104460ef90d300aa042ca408039084e008a087c001082103fe07f8253049a000402a90d3036606940d581df021e0ccc08982fd07ae04441378c090fee103a088c055034a) (ReplayFast.packedGroup 6 0xd84017847d04c6099432a852f0496144c97f94cd003e0f6422d82672929006633280068027001c008808f21bd001e01f8007174e1afa003d42b252610bc1b080070d42003c38086bf085a511c250917d23c21fa441180450092010c117801313fa12ac1678019037e19742ac85ab1fc6158c31c863b0a3e186440b90bd041a006c60d805480370dac4ff40198956003c4fe8011150e28bc2d580eb1545004e00383610d7e12840218011008a003c8be804925261c048f0842d085e1a8407b812908b6006c039801300c60c5c80b83f7003101ce22d81bf00e60b3c02ac055150901ce0078a41088e2f7200dd10d00360cf202ac3730fd2208c16785590cba23ec47b81f70ac618e431d851f0981010e8be8011001e010c094871b06e60442024c6bf0996045406f847316be1f52022c6bf0942001c07b800f013e122408a8043838e025a00cd03120160f948104007807e03dc0078019009229540228043013e01541b0949500ba0ff416c80070f6215745868127142101860aa80d280ab03dc244870308020d84067800f299a192c00882c301f202b405383f9138a2312021c045009200fc008800f015a029c1b0949500aa53341618483022a11f43c080430b821fda02ac0f700ba0ff400f40458092047c00c804501ce132c1d34045809200fc07b804507b603dc007914d227e0fdc28084f90a1a5254039801e80930064024801300c5012601f80f7008b122408a8482803300fc07b801509121c0c26d401388ae1afa008c0130022070c1a94015810a018c071819e802700fc00940118026003c0898011007e0592009c00f0026005408982451f45005602a80131f46003c009915d02463e5a009c0190026005403080a30092021c33c9481008a16ba030c11300ab0dd404a404981ee03341b083f7008e0d2a009c00f0092457403a8015008a196407b80dd0cf21a0404f8fdb080204740528b0d0652004a024c0750385005607b84890c0200541bc805500921cea02ac3711829012603a894306e2290a00ac0bf1a9e003c00a809500aa01240e48060817f003c05f859b012a0ce2094c5bf2409049610c84d282470fa48be411d9fae36fc78e80e91f61029605292ac82370d8c0434119851e1fda059c5cb0165025600780110129045634982968227003c008896a822320340078ad682032c5415040e38fc604a40958aa081b3148c6a3408b8072083a03fc675011601fc29f850701ea140c1d880d9001e2df4448844b0a56533423e8b610356051c89f40d98822038c03f8545020101c6227800280b30fa46e940058a5a01c412884f900b20a8469b8213042a000420881df0c6a00143fb40718a5a0a8427c80591a6e0acc89786bf085a13ec2a280d9022a044407c80ad07220a6c03886910225044635f842d09f615140288c4d04560c0c0884115822a038c20841158a5a0a8406c91150d021222089c4cb094611fa088c00b067501662a2811121421afc27c94470952077c919841101f203c405682d3264e251402c94cc82231a4c35c41018202014a083c107000222bc0718052820f151403f84a9000200fc2eb8705001e3b44626822b23fe0ab407190fb10ce2d7c1b040ef810a281403140eda2fa305200ec07506ea007206fc7030b6247a2066c679013d021e1a8813b010d02ce20880b3019a29a2059c03f016503361b98b0e8193003c2ff88a70e35005e2948016817f2d3c716803f01d902ce057837e814b4f14121823f1b15019e05980a500ce003423d4067882203c42088067014b02cc052800d08f9029620884590586065c0c780af017e029407782f302aa1002059c2c3020e0514064847301660294077848881930514161818f032600e45a8811101be032405280ef0376027c0668d270801044654a81078072494c05482c3020e11cc1e082f7068d041e05781af00b6064c0c782c310e606ec054803916a211fc340855f020e47ac72541078682098429b82b313ed02e600780b90076003c08e803f284e325474c836881db0dcc1b8816e8033038c00c868123da505407a80ed0a564c0c92183bd081d03b634084c508210066a0a868101da041c00c85510575041e08380ed282a1a042bf869d029e0aec353809f00ee11f470f92ee820f519c32b80ed007e5054340857f0d3a2b44560809f00ee46b455a40eda8ce195c0768ad10d0250542bf869d020d03b634094150afe1a740768107829e1c2456081b1013d03b6a338657282a1a042a980ed175a1bc40838b3b0b52174c40a879d11de28aa083d369248626ec6a48b8a81db505456694670cae1a042a98acf067203b410386010c1613140b84019a8ce195c2a98681007e05bc56881230382340c00c85a91675038613b80e08093041c024410f8d362572004c009043d03a611d815c81bf069406f406d8d3601b2073c62501d100a601482b88037006c073410780222e32082ca6b12e5040e0078a6081ff077423c40e18a1a05f206fc1b30715032e03a9032818716d44f940c1807210da05ec0df14762c2205dc8c319cd0276000826481370d3434080c2812b01d4230408981ee0004041406d84ee0d7a032c56d073500c602980651bae01b4144829f1afe04146e580310a42003c2e18dd9062a1aac88b87590eae1fe440383e528fe0fa46e784f31ba60e3c3c8918b0c3101b602985450002)))) (q (q (ReplayFast.packedGroup 6 0x1d6427990fe802f05b446e83c710e9004e0008262800b001c00b801308b6026c00b800500260532002c01708b6004c023801b004e001400c4027802e004c24682dd06ea2c2200dc00d002d006600b8013163a0b744f240058b6a1a1c8d5807f0009005e4d184110027116c00085b500261a1ca22401597e20dd461a401388b616d400082c3021a509c45a924b02bd004614e86ab01b1001e00980110cd2004c00886e10da2001c1a7847d01ea11ac16286e101820bec08193271651004601680190022006c00a8039027a042c2e04011805a005c00986e10db21b4400380110c9600f401080271a6900f600b802d000e0f7200ac02d002e005400986e1000e004407b834d0036018c90280c9007a47bc7d28f971f3a117420b87a10f8e5324a4e4017802202bc02180f700261b643688019013e039400b8109002207d42fb8335063e092c98e404380261b6400b8011000e0cda00cc01700261b8436c86d1000e0ba4190401780261b8436c80f7002e07fc24c4017800e00b407b8013003217b400b8042805b02bc00840198026001c07b80190c96100402140198a62001c07b800f069a16241ee4015800e004407b80af005a006400a8265008716041ee4015802202bc00986e10db21b4414f80150036147405d835f0caa341a00ac0130dc2004414f91f70bea0054003916f03ba006401680f101f2095405380af015a1b6436880f701ca0c7c1318b3906be0b4c28980a10b2900b600a80130bea1b8436c86d1000e03dc244834d0642476c0ff401580261b8436c819900261b8400880ad01e203e412a802d0286192c36c80f714ea010c0fa884f03b2005413140438c961b643688669009900b600980f901e21b84368864b0cb20044057808b0db203dc06e834300c600b469a80c91e263e5c6d880e903b23e82016c011015e004c3708007004f481465f401b800e32fa00cc0130cd22c8400940178dc21b64333834d22de07fa009c013002e00440578007197e0b0c05380ad01ee234c00c867922d24bbc3c685c1024a1fda00cc01b0c79005e0098017002202bc0038019003700440578007197e03dc0c0934f2922339c17d8c512146097406883dc8033135c31e40178586004407880af01f2022c05380ad000e03dc04f84010f1a0bec65f818109ae44fc043860f0192061c0b340138a1213e400880f1014e001c009872f002e159c00c81010b1a09dc91b82e88033001c00b85670cf2005c00980f70031005e00b84f9002202bc003850b0201005e28480f10026004405780f9014e02b400380f7013e07ac08b806d197d004e00880af000e004c56c8cbe8027004c28484f90a02004407880af01f2029c056800701ee003c58a809f0c9e0b4c0d580170e1201e41b185010416043c34c8247030608b200bc01101e213e42848b150c9e03dc04f824d058603e443080170029004e28484f90586004405680f901e2001c2b38013162a4c3c327801700f2005200bc219023100562848501002202bc07c80f125fe045c116806d03060d841ec81028027001c2b385090a02004405380ad01f203c407b82a115b20d942c68273070e0e443a3829b044d001e0098027069a0d1c00386551161001e003801708aa112c0088013004e051401f834d068e005403f807701ee00b4124832f04320cf40ed80f101f209c454f8104802f010c00d8013004e0d341a3800700fe03dc58880168087009c23f8013004e001c1a683470dc200b410d81df0da600544a68455023500b60088013004e0d341a3800700fe01dc07b833f04c20774030401b8022004c013834d068e001c03b801a804f001c33c8012802b001c0098679000e004c03b8011068e0d3400a801b8816259c10980610de9005600380151622004c1a6834700fe03dc1c48017802e2c4436886d901fe07fa00bc011014e02b4003801300ee0b0c030872705f6092410c894521f10056009834d045e0d1c01f800700fe01dc30080110512003c21786210c52092c1c48015018a0b0c030833f0492086c10c80ad01820bec19e82a1129a03840bd80fd0b26183c0d08ef113fa120c0df8a9f12c215245bb8121110500566908013800e0044007808f0026006c00a8027002e18a401685410af100b600d847d002a003c00980270a0a001c008808f002e18a412786e101ee11ac1b0801f299a0f640164027a84a0044047803d08aa001a00ac0130022023c00380270816010c25080c5107e005400b917c8087509400880270816004c00d808f000e03dc00b8629107e02ac9028097162a4aaa00bc00f010a03bc040806305be005a013c0130022023c0038043018a50940648045004d010e00d80130022023c003847f00860116064845900c5010e30294d28037004c008808f000e188c312861d010a006c02f8063019200f60e180148037001c3328011011e001c31287030026003c1058693002a03bc0e182df012d004e00380f714ea010c312801b002611da00dc05d00c9004e07b8a750036010c0098263007a11c41b080070c4a188c381884b299602dc06d403d9b120ff41da83b30079010e003807f0026004407b8a75000e098c132852f08fa010c9388d8907fa0ecc94c847f129a0a7c2ca404380360244238401b80ae004200cc07f04c5004e0038011011e006400980630da2004407b86d901ca17b43708a75001e) (ReplayFast.packedGroup 5 0x5845534011802a000416c85c3085e009c41384490cfa024c018804b004a00ec0088d828063003400092bb007a11f200fc00d0026003c1b08001004e4aec1fb83ff003e02c40548031009a0eb2018c185085e250401f8249006100fe307822f274e098477881a111b22da200fc36107fe0fdc0068013001e0004a5085db004e007c01d803f034201049018cbe8083009c51b82cd00c100fe0009427004e0034a5085db06c2004c00783f7003e00ec130874309ae48340c08027197d007e02590a1197d004e1b08015001a009c00094270026027405c805f007607d4604801f07ee4bfc2a787bd007e011446593db05f2058c03c80a909ad007e000801e806307d41a3806502c601ca010c00107ee3e9c00a400f8002053c961800e80170a849cb40039b96375c02c804900c60f941f48dcf1ba6002c217843900063742005c00b00420f946e78db10082026401d83e91ba6014401180fd0c0a122c021805f0096495402e808f030a369414a85870c36018c29080310745010e938801f0a8a14b406b40318f561e9439b8807026a51fc42e84551bb1008602980311bb201fc010403180a6002c6e586ab00760f946e78db10132017402593bb011e01b2005c07b1b96018c02180591afe372c02a8dd912560f946e79271003e002c1b0801b07f60eb401840559afe372c03f83e51b9e01c46e8843924e2007c494404980ae3dba021c053003500866ea8db10042098c05940418b86172c0468dd4807f16dc2ca403980ce138201bc03700d62852004c3a914c600e40048954807b1b74238402d807a0b34020803f00aa041c01683750e450106164803c807f00f4164840700a900f6024807d007a00fc0218373008101f602483750081012616e807d007e01241b98af880fb5014016404994ba0b34024402d960a0b34016404d809a0d1a003c007017901e600380d480ef0b0c5134035800e00d203ac00701e50146003805080b7001c02d407385862312036c0070c850196161842080c3001c4cd405f800e169202ec00727d1015e003839880ab001c0dc404f800e38d2026c2c30f19012e00380b480470b0c0114049800e263a022c2c30a25010e00389928083001c4df403d800e272a01bc007131900b600389a88033001c7fe80190821009e08380fa803b00341a6400f801e053c0278ae501961a1c00e4015800a070c2d6803f0029006e00384108033003c041801b003202e200dc00f010600042d34019801e000443d8e3506c216cc34392bb003200dc10881f500fa050c379847d009600ac9f3887710261b8c8968463191e139c17f85bb00820c2c076401981120fca008d1170022)) (q (ReplayFast.packedGroup 3 0x9c2e191ab000a14542968011276a405c65c823d00521d5c3bd82e500d200dc4cc84fe8023011c01683b904de0024003400f804e00042e1800f005a011c1b08c09000a09bc14f858100ea000c034874c801f47bc00a400b800e000a004c00921390006000800d08fd0006000805b001600e404e400b80de00060078011009e006400582ef0066008c0068001284e0d8401a847d00564d1c64740119022003e0138001001e004400a8fa70482114c0068001002a0d847d383ff15260eb2008c00f06c20084043400f801a52840008027002a0d84009800f003e031c0088017004a26940189279086601da012c04b0076) (q (ReplayFast.packedGroup 1 0xc8d5802f0a5a426c003400580a6003c2a28001005a011c2da807f269a0014061826f053e002400540058006014c000802d0b6a4d34007807f0546) (ReplayFast.packedGroup 0 0x360004457800300020072001c00d000a014c00785450002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32480 : (runProg 6 (evenMask 217) (s32480,get4 s32480 0) p32480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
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
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h30 h32 h38 h70 h76 h88 h90 h96 h98 h100 h102 h104 h108 h112 h118
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s32480 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R (R Z7644 u28 28) u98 98),(R u1 Z5 1)⟩,⟨(R Z915 u90 90),(R Z4914 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z2013 104),(R (R Z5568 u90 90) u112 112),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2965,Z6873,Z2965,Z2965⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4116 u76 76),(R Z7817 u118 118),(R (R Z191 u76 76) u100 100)⟩,⟨Z1071,Z5086,Z1071,Z1071⟩,⟨Z2295,Z6118,Z2295,Z2295⟩,⟨(R u108 Z3117 108),Z7159,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u1 Z411 1),Z4322,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1285 u90 90),Z5215,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2530 113),Z6446,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7290 u118 118),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4732,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u30 Z1525 30),(R Z5379 u100 100),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R Z2699 u100 100),(R Z6754 u98 98),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3557,Z7464,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R Z7666 u28 28),(R u65 Z32 65)⟩,⟨Z961,(R Z4945 u76 76),Z961,Z961⟩,⟨Z2112,(R Z5671 u100 100),Z2112,Z2112⟩,⟨Z2997,(R Z7051 u118 118),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z238 65),Z4189,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R Z5111 u90 90) u112 112),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2348,(R Z6194 u98 98),Z2348,Z2348⟩,⟨Z3177,(R Z7188 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z460,(R Z4400 u90 90),Z460,Z460⟩,⟨Z1356,Z5297,Z1356,Z1356⟩,⟨(R u49 Z2547 49),(R Z6546 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,Z7329,Z3351,Z3351⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4770 u90 90),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u38 Z1730 38),Z5411,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u38 Z2773 38),Z6778,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3632,(R (R Z7509 u28 28) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3980,(R Z7744 u98 98),(R u1 Z91 1)⟩,⟨Z986,(R (R Z4976 u76 76) u90 90),Z986,Z986⟩,⟨Z2155,Z5851,Z2155,Z2155⟩,⟨(R u63 Z3031 63),(R Z7091 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4252,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1181,(R Z5156 u100 100),Z1181,Z1181⟩,⟨Z2364,Z6282,Z2364,Z2364⟩,⟨(R (R Z3229 u94 94) u118 118),Z7223,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4488,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1429,(R Z5328 u90 90),Z1429,Z1429⟩,⟨(R u113 Z2622 113),Z6618,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3437,Z7367,Z3437,Z3437⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4800,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1821,Z5451,Z1821,Z1821⟩,⟨Z2855,(R Z6805 u88 88),Z2855,Z2855⟩,⟨Z3684,(R Z7542 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z150,(R Z4052 u76 76),Z7773,Z150⟩,⟨(R Z1019 u88 88),Z5061,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z2212 u44 44),(R Z5974 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z7117 u28 28),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨Z370,(R Z4298 u112 112),Z370,Z370⟩,⟨Z1201,(R Z5194 u90 90),Z1201,Z1201⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6362 u88 88) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),(R (R Z7255 u98 98) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4656,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R Z1496 u94 94),(R Z5348 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2669,Z6732,Z2669,Z2669⟩,⟨Z3500,(R Z7408 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4861 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1922 u102 102),(R (R Z5522 u90 90) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2917 49),(R Z6844 u98 98),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3741,(R Z7575 u28 28),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3814,(R (R (R Z7650 u28 28) u98 98) u118 118),(R u65 Z19 65)⟩,⟨Z935,(R Z4921 u76 76),Z935,Z935⟩,⟨(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R Z5575 u90 90),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112)⟩,⟨Z2977,(R Z6881 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z206 1),Z4130,(R Z7849 u118 118),(R u1 Z206 1)⟩,⟨Z1076,(R Z5092 u100 100),Z1076,Z1076⟩,⟨Z2328,Z6138,Z2328,Z2328⟩,⟨(R u63 Z3128 63),(R Z7168 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4348,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u30 Z1294 30),(R (R Z5225 u90 90) u100 100),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u113 Z2534 113),(R Z6460 u28 28),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7297 u98 98),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u30 Z683 30),(R Z4744 u76 76),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5394,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R u49 Z2719 49),Z6761,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3575,(R Z7486 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R (R Z7683 u28 28) u118 118),(R u1 Z38 1)⟩,⟨Z966,(R Z4949 u76 76),Z966,Z966⟩,⟨Z2133,Z5706,Z2133,Z2133⟩,⟨Z3008,Z7062,Z3008,Z3008⟩⟩,⟨⟨(R u70 Z281 70),Z4194,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1141,Z5115,Z1141,Z1141⟩,⟨Z2352,Z6218,Z2352,Z2352⟩,⟨Z3194,(R Z7202 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z472,(R Z4414 u90 90),Z472,Z472⟩,⟨Z1369,Z5312,Z1369,Z1369⟩,⟨(R u49 Z2551 49),(R Z6559 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3392,(R Z7335 u28 28),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z745 79),Z4783,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1771,Z5415,Z1771,Z1771⟩,⟨(R u63 Z2815 63),Z6785,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3639,(R (R Z7523 u88 88) u98 98),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3992,(R Z7755 u98 98),(R u65 Z115 65)⟩,⟨Z998,(R (R (R Z5017 u76 76) u100 100) u112 112),Z998,Z998⟩,⟨(R u108 Z2163 108),(R Z5870 u112 112),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3050 127),(R Z7095 u28 28),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4260 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u32 Z1187 32),(R Z5174 u112 112),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u38 Z2368 38),Z6298,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3237 63),(R (R Z7228 u28 28) u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z512,Z4512,Z512,Z512⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5334 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2633 113),Z6626,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,Z7376,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z765 15),Z4810,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5490 u112 112),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2870,Z6817,Z2870,Z2870⟩,⟨Z3701,(R Z7553 u88 88),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z159,(R Z4064 u76 76),Z7786,Z159⟩,⟨Z1045,Z5070,Z1045,Z1045⟩,⟨(R u108 Z2219 108),(R Z5990 u98 98),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3105 108),(R Z7133 u98 98),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R (R Z377 u6 6) u40 40),Z4304,(R (R Z377 u6 6) u40 40),(R (R Z377 u6 6) u40 40)⟩,⟨Z1236,Z5200,Z1236,Z1236⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6386 u88 88),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3261 127),Z7262,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4680 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z5353 u100 100),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2678,(R Z6738 u98 98),Z2678,Z2678⟩,⟨Z3510,(R (R Z7424 u28 28) u98 98),Z3510,Z3510⟩⟩,⟨⟨Z885,Z4888,Z885,Z885⟩,⟨(R u38 Z1941 38),(R Z5529 u90 90),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2930 49),Z6848,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3760,(R Z7594 u98 98),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R Z7656 u28 28),(R u65 Z23 65)⟩,⟨Z941,(R (R Z4933 u76 76) u112 112),Z941,Z941⟩,⟨(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R (R Z5581 u90 90) u112 112),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112)⟩,⟨Z2986,Z7040,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z213 1),(R Z4152 u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u30 Z1081 30),Z5101,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2338,Z6166,Z2338,Z2338⟩,⟨(R u127 Z3153 127),(R Z7172 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4368,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1298,(R Z5233 u90 90),Z1298,Z1298⟩,⟨(R u113 Z2538 113),(R Z6478 u28 28),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,(R Z7307 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u70 Z706 70),Z4752,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5400,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6765 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3602,(R Z7498 u88 88),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R (R Z7687 u28 28) u118 118),(R u1 Z45 1)⟩,⟨Z971,(R Z4959 u76 76),Z971,Z971⟩,⟨Z2141,(R (R Z5779 u100 100) u112 112),Z2141,Z2141⟩,⟨(R Z3015 u90 90),(R Z7072 u98 98),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u70 Z290 70),(R Z4216 u100 100),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R Z1155 u31 31),Z5131,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u38 Z2356 38),Z6232,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3198,(R Z7207 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z482,(R Z4432 u100 100),Z482,Z482⟩,⟨Z1376,(R Z5317 u100 100),Z1376,Z1376⟩,⟨(R (R Z2593 u98 98) u118 118),Z6570,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3412,(R Z7353 u98 98),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z750 79),Z4787,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1791,(R Z5419 u90 90),Z1791,Z1791⟩,⟨(R u127 Z2837 127),(R (R Z6794 u28 28) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3649,(R (R (R Z7529 u88 88) u98 98) u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4020,(R Z7763 u98 98),(R u65 Z126 65)⟩,⟨Z1005,(R Z5041 u76 76),Z1005,Z1005⟩,⟨Z2169,(R Z5907 u28 28),Z2169,Z2169⟩,⟨(R u127 Z3061 127),Z7106,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4274 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1192,(R Z5179 u112 112),Z1192,Z1192⟩,⟨Z2393,Z6318,Z2393,Z2393⟩,⟨(R u127 Z3249 127),(R Z7235 u28 28),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4576 u100 100) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u30 Z1454 30),(R Z5338 u90 90),(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨Z2645,Z6690,Z2645,Z2645⟩,⟨Z3467,(R Z7393 u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4816 u90 90) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1874 38),Z5507,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2883 u40 40),(R Z6823 u28 28),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3708,(R Z7561 u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4084 u76 76) u100 100),(R Z7794 u118 118),Z164⟩,⟨Z1052,(R Z5074 u90 90),Z1052,Z1052⟩,⟨Z2241,Z6014,Z2241,Z2241⟩,⟨(R u108 Z3109 108),Z7137,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u104 (R u70 Z383 70) 104),Z4308,(R u104 (R u70 Z383 70) 104),(R u104 (R u70 Z383 70) 104)⟩,⟨Z1259,(R Z5204 u112 112),Z1259,Z1259⟩,⟨(R u49 Z2511 49),(R Z6402 u28 28),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),Z7268,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4696 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5359 u112 112),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2686,Z6744,Z2686,Z2686⟩,⟨Z3524,(R Z7445 u98 98),Z3524,Z3524⟩⟩,⟨⟨Z889,(R Z4899 u112 112),Z889,Z889⟩,⟨Z1977,(R (R (R Z5547 u90 90) u100 100) u112 112),Z1977,Z1977⟩,⟨(R u113 Z2946 113),Z6855,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3764,Z7604,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3847,(R Z7661 u28 28),(R u65 Z27 65)⟩,⟨Z951,(R (R Z4938 u76 76) u90 90),Z951,Z951⟩,⟨Z2104,(R Z5585 u90 90),Z2104,Z2104⟩,⟨Z2990,Z7045,Z2990,Z2990⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4176 u112 112),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1089,(R Z5107 u90 90),Z1089,Z1089⟩,⟨Z2343,(R Z6178 u88 88),Z2343,Z2343⟩,⟨(R u127 Z3164 127),Z7180,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4376 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1308,(R (R Z5273 u100 100) u112 112),Z1308,Z1308⟩,⟨(R u49 Z2543 49),(R Z6492 u28 28),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,(R Z7314 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z720 u94 94),Z4761,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5405,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u38 Z2761 38),Z6773,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3617,(R (R Z7503 u28 28) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3886,(R Z7738 u98 98),(R u70 (R u65 Z66 65) 70)⟩,⟨Z977,(R (R Z4966 u76 76) u90 90),Z977,Z977⟩,⟨Z2145,(R Z5843 u112 112),Z2145,Z2145⟩,⟨(R u63 Z3019 63),(R Z7082 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R u70 Z297 70) u102 102),(R Z4240 u112 112),(R (R u70 Z297 70) u102 102),(R (R u70 Z297 70) u102 102)⟩,⟨(R Z1176 u88 88),Z5137,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2360,(R Z6248 u28 28),Z2360,Z2360⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7214 u88 88),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z492,Z4460,Z492,Z492⟩,⟨Z1389,Z5324,Z1389,Z1389⟩,⟨(R u49 Z2598 49),(R Z6594 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3432,(R Z7359 u98 98),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z754 79),Z4796,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1813 u100 100),(R Z5428 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2847 127),(R Z6800 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3672,(R Z7536 u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4036 u112 112),(R Z7767 u98 98),(R u65 Z130 65)⟩,⟨Z1012,(R (R Z5053 u76 76) u112 112),Z1012,Z1012⟩,⟨(R u108 Z2178 108),Z5958,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3071,(R Z7112 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z346 79),Z4286,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u32 Z1197 32),(R Z5188 u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6342 u118 118),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3253 127),(R Z7249 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4636 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1492,Z5344,Z1492,Z1492⟩,⟨Z2664,(R Z6702 u118 118),Z2664,Z2664⟩,⟨Z3493,(R (R Z7399 u28 28) u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4825 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1911,(R Z5515 u90 90),Z1911,Z1911⟩,⟨(R u104 Z2902 104),(R Z6828 u28 28),(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3722,(R Z7565 u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z179,(R Z4100 u76 76),Z7807,Z179⟩,⟨Z1059,Z5081,Z1059,Z1059⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),Z6102,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨(R u108 Z3113 108),Z7148,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u104 (R u70 Z394 70) 104),(R Z4314 u90 90),(R u104 (R u70 Z394 70) 104),(R u104 (R u70 Z394 70) 104)⟩,⟨Z1277,(R Z5208 u90 90),Z1277,Z1277⟩,⟨(R u113 Z2526 113),Z6426,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),Z7279,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4716 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5375 u100 100),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2695,Z6748,Z2695,Z2695⟩,⟨Z3546,Z7453,Z3546,Z3546⟩⟩,⟨⟨(R Z911 u90 90),(R Z4904 u76 76),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u104 Z2006 104),(R (R Z5562 u90 90) u112 112),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2955 113),(R Z6861 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3773,(R Z7628 u118 118),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3800,(R (R Z7646 u28 28) u98 98),(R u1 Z9 1)⟩,⟨Z917,(R (R Z4917 u76 76) u112 112),Z917,Z917⟩,⟨Z2029,(R Z5569 u90 90),Z2029,Z2029⟩,⟨Z2966,Z6878,Z2966,Z2966⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4120 u76 76),Z7839,(R (R Z192 u76 76) u100 100)⟩,⟨Z1072,Z5087,Z1072,Z1072⟩,⟨Z2300,(R Z6122 u28 28),Z2300,Z2300⟩,⟨Z3119,Z7160,Z3119,Z3119⟩⟩,⟨⟨(R u1 Z414 1),Z4324,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1286 u90 90),Z5219,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2531 113),(R (R Z6454 u28 28) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),Z7291,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z669,(R Z4733 u76 76),Z669,Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5380 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2700,Z6755,Z2700,Z2700⟩,⟨Z3561,Z7465,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R (R Z7676 u28 28) u118 118),(R u65 Z34 65)⟩,⟨Z962,(R Z4946 u76 76),Z962,Z962⟩,⟨Z2113,Z5692,Z2113,Z2113⟩,⟨Z3002,Z7052,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z239 65),Z4190,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,(R Z5112 u90 90),Z1129,Z1129⟩,⟨Z2349,Z6198,Z2349,Z2349⟩,⟨(R u30 Z3186 30),(R Z7192 u98 98),(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩,⟨⟨Z462,(R Z4404 u90 90),Z462,Z462⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5303 u112 112),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u49 Z2548 49),(R Z6554 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3352,(R Z7330 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z742 79),(R Z4774 u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1736,(R Z5412 u112 112),Z1736,Z1736⟩,⟨Z2775,(R Z6779 u88 88),Z2775,Z2775⟩,⟨Z3633,(R (R (R Z7510 u28 28) u88 88) u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3984,(R Z7745 u98 98),(R u1 Z92 1)⟩,⟨Z989,(R (R Z4978 u76 76) u90 90),Z989,Z989⟩,⟨Z2156,(R Z5865 u112 112),Z2156,Z2156⟩,⟨(R u63 Z3037 63),(R Z7092 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4254,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u32 Z1184 32),(R Z5168 u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u38 Z2365 38),(R Z6286 u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3232 63),Z7224,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4500 u112 112),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5330 u90 90) u100 100),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2623 113),Z6619,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3439,(R Z7368 u118 118),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z762 15),Z4801,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1822,Z5453,Z1822,Z1822⟩,⟨Z2859,(R Z6806 u28 28),Z2859,Z2859⟩,⟨Z3686,(R Z7543 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z155,(R Z4056 u76 76),(R Z7774 u118 118),Z155⟩,⟨(R Z1021 u88 88),(R Z5063 u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2214 u44 44),Z5978,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3099,(R Z7128 u98 98),Z3099,Z3099⟩⟩,⟨⟨(R Z374 u6 6),(R Z4300 u112 112),(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R u32 Z1202 32),Z5195,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6366 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),(R Z7256 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4660 u112 112),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R Z1497 u94 94),Z5349,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2670,(R Z6734 u88 88),Z2670,Z2670⟩,⟨Z3501,(R (R Z7409 u88 88) u118 118),Z3501,Z3501⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4865 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1929 38),(R Z5525 u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2920 49),(R Z6845 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3756,(R Z7577 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R (R Z7651 u28 28) u98 98),(R u65 Z20 65)⟩,⟨Z938,(R Z4922 u76 76),Z938,Z938⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R (R Z5577 u90 90) u112 112),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨Z2978,Z6882,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z207 1),Z4132,Z7850,(R u1 Z207 1)⟩,⟨Z1077,Z5095,Z1077,Z1077⟩,⟨Z2329,Z6146,Z2329,Z2329⟩,⟨(R u63 Z3140 63),Z7169,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4356 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1295 30),(R Z5228 u90 90),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R u113 Z2535 113),(R Z6462 u28 28),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,Z7299,Z3317,Z3317⟩⟩,⟨⟨(R u30 Z690 30),(R (R Z4747 u76 76) u112 112),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u32 (R u30 Z1621 30) 32),Z5395,(R u32 (R u30 Z1621 30) 32),(R u32 (R u30 Z1621 30) 32)⟩,⟨(R u113 Z2738 113),(R Z6762 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3578,(R Z7488 u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R Z7684 u28 28),(R u1 Z39 1)⟩,⟨Z967,(R Z4950 u76 76),Z967,Z967⟩,⟨Z2134,(R (R Z5770 u100 100) u112 112),Z2134,Z2134⟩,⟨Z3012,Z7065,Z3012,Z3012⟩⟩,⟨⟨(R u70 Z284 70),Z4196,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1142,Z5120,Z1142,Z1142⟩,⟨(R u38 Z2353 38),Z6222,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u30 Z3195 30),(R (R Z7203 u28 28) u88 88),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨Z475,(R Z4416 u90 90),Z475,Z475⟩,⟨Z1370,(R Z5313 u90 90),Z1370,Z1370⟩,⟨(R u113 Z2569 113),(R (R Z6562 u98 98) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3395,(R Z7339 u28 28),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z747 79),Z4784,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1787,Z5416,Z1787,Z1787⟩,⟨(R u63 Z2820 63),Z6790,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3641,(R (R Z7525 u88 88) u98 98),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3996 u90 90),(R Z7756 u98 98),(R u65 Z116 65)⟩,⟨Z999,(R (R Z5032 u76 76) u112 112),Z999,Z999⟩,⟨(R u108 Z2165 108),(R Z5871 u112 112),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3051 127),(R Z7097 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4262,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1189,Z5175,Z1189,Z1189⟩,⟨Z2380,(R Z6302 u28 28),Z2380,Z2380⟩,⟨(R u63 Z3241 63),(R Z7229 u28 28),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4560 u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5335 u90 90),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 Z2634 113),Z6662,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3460,Z7385,Z3460,Z3460⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4812,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5491,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2872,(R (R Z6819 u28 28) u98 98),Z2872,Z2872⟩,⟨Z3703,(R Z7554 u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4068 u76 76) u90 90),Z7791,Z160⟩,⟨Z1046,Z5071,Z1046,Z1046⟩,⟨(R u108 Z2223 108),Z5994,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3106,(R Z7134 u98 98),Z3106,Z3106⟩⟩,⟨⟨(R Z378 u40 40),Z4305,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1248,Z5201,Z1248,Z1248⟩,⟨(R Z2477 u44 44),(R Z6390 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3263 127),(R Z7263 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4684,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u32 (R u30 Z1503 30) 32),Z5355,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨Z2680,Z6739,Z2680,Z2680⟩,⟨Z3517,(R Z7426 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z886,(R Z4894 u112 112),Z886,Z886⟩,⟨(R (R u38 (R Z1946 u6 6) 38) u40 40),(R Z5530 u90 90),(R (R u38 (R Z1946 u6 6) 38) u40 40),(R (R u38 (R Z1946 u6 6) 38) u40 40)⟩,⟨(R u49 Z2932 49),Z6852,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3761,(R (R Z7595 u98 98) u118 118),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,(R Z7657 u28 28),(R u65 Z24 65)⟩,⟨Z948,(R Z4934 u76 76),Z948,Z948⟩,⟨Z2083,(R (R Z5582 u90 90) u112 112),Z2083,Z2083⟩,⟨Z2987,(R Z7041 u28 28),Z2987,Z2987⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4160,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1083,(R Z5102 u90 90),Z1083,Z1083⟩,⟨Z2339,Z6168,Z2339,Z2339⟩,⟨(R u127 Z3154 127),(R Z7174 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4372 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1305 30),(R Z5234 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u113 Z2540 113),(R Z6482 u28 28),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3321,(R (R Z7308 u28 28) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u70 Z708 70),Z4753,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5401,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),(R Z6767 u28 28),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3613,(R (R Z7499 u88 88) u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3880,(R Z7733 u98 98),(R u70 (R u65 Z62 65) 70)⟩,⟨Z973,(R (R Z4962 u76 76) u112 112),Z973,Z973⟩,⟨Z2142,(R (R Z5784 u100 100) u112 112),Z2142,Z2142⟩,⟨(R Z3016 u90 90),Z7074,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u70 Z294 70),Z4224,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1167,(R Z5134 u112 112),Z1167,Z1167⟩,⟨(R u38 Z2357 38),(R Z6238 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3209,(R Z7211 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z483,Z4440,Z483,Z483⟩,⟨Z1381,Z5320,Z1381,Z1381⟩,⟨Z2594,Z6578,Z2594,Z2594⟩,⟨Z3417,(R Z7354 u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z751 79),(R Z4789 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,(R (R Z5421 u90 90) u100 100),Z1808,Z1808⟩,⟨(R u127 Z2840 127),(R (R Z6796 u88 88) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3651,(R (R Z7530 u88 88) u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4024,(R (R Z7764 u98 98) u118 118),(R u65 Z127 65)⟩,⟨Z1006,(R (R Z5043 u76 76) u112 112),Z1006,Z1006⟩,⟨Z2172,(R Z5915 u98 98),Z2172,Z2172⟩,⟨(R u127 Z3062 127),(R (R Z7108 u28 28) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4276 u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u32 Z1193 32),(R Z5183 u112 112),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6326,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3250 127),(R (R Z7236 u28 28) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4580 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1473 u31 31),(R Z5339 u90 90),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2647,(R Z6694 u118 118),Z2647,Z2647⟩,⟨Z3488,(R Z7395 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4819 u90 90),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u38 Z1875 38),(R Z5509 u90 90),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R Z2884 u40 40),(R Z6825 u28 28),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3710,(R (R Z7562 u88 88) u118 118),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z165,(R Z4092 u76 76),Z7795,Z165⟩,⟨Z1053,Z5075,Z1053,Z1053⟩,⟨(R u108 Z2271 108),Z6018,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3110,Z7142,Z3110,Z3110⟩⟩,⟨⟨(R u104 Z386 104),Z4310,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1260,Z5205,Z1260,Z1260⟩,⟨(R u49 Z2518 49),(R Z6404 u28 28),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),Z7269,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4704,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 (R u30 Z1512 30) 32),Z5360,(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨Z2688,Z6745,Z2688,Z2688⟩,⟨Z3536,(R Z7450 u98 98),Z3536,Z3536⟩⟩,⟨⟨Z902,(R Z4900 u112 112),Z902,Z902⟩,⟨(R Z2001 u40 40),(R (R Z5548 u90 90) u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2947 113),Z6857,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3765,Z7609,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3848,(R Z7663 u28 28),(R u65 Z28 65)⟩,⟨Z952,(R Z4939 u76 76),Z952,Z952⟩,⟨Z2107,(R Z5586 u90 90),Z2107,Z2107⟩,⟨Z2991,Z7047,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z232 65),Z4180,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1091 30),(R Z5108 u90 90),(R u30 Z1091 30),(R u30 Z1091 30)⟩,⟨Z2344,Z6182,Z2344,Z2344⟩,⟨(R u127 Z3165 127),Z7185,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4384 u90 90) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1312 u28 28),(R Z5274 u100 100),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u49 Z2544 49),(R Z6534 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,(R Z7317 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z728 15),Z4767,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5407,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u38 Z2767 38),Z6775,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3618,(R (R Z7504 u28 28) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3918 u90 90),(R (R Z7739 u98 98) u118 118),(R u70 (R u65 Z67 65) 70)⟩,⟨Z980,(R (R (R Z4969 u76 76) u90 90) u100 100),Z980,Z980⟩,⟨Z2146,Z5846,Z2146,Z2146⟩,⟨(R u63 Z3023 63),(R (R Z7083 u28 28) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z4242,(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,⟨(R Z1177 u88 88),(R Z5152 u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2361,(R Z6254 u98 98),Z2361,Z2361⟩,⟨(R Z3226 u94 94),(R Z7215 u28 28),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z503,Z4464,Z503,Z503⟩,⟨Z1390,Z5325,Z1390,Z1390⟩,⟨(R u49 Z2609 49),Z6598,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3433,(R (R Z7360 u98 98) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z757 79),Z4797,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1814 u100 100),(R Z5429 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2849 127),(R Z6802 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3680,(R (R Z7537 u88 88) u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z139,Z4040,(R (R Z7768 u98 98) u118 118),Z139⟩,⟨Z1016,Z5057,Z1016,Z1016⟩,⟨Z2181,Z5962,Z2181,Z2181⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7114 u28 28),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z349,Z4288,Z349,Z349⟩,⟨Z1198,(R Z5189 u112 112),Z1198,Z1198⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6346,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),(R Z7251 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4644,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1493,Z5345,Z1493,Z1493⟩,⟨Z2665,Z6706,Z2665,Z2665⟩,⟨Z3495,(R (R Z7401 u88 88) u98 98),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4835,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1918 u102 102),(R (R Z5517 u90 90) u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6839 u98 98),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3733,(R (R Z7566 u88 88) u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4104 u76 76),Z7812,(R Z188 u76 76)⟩,⟨Z1063,Z5082,Z1063,Z1063⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6106,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u108 Z3114 108),Z7149,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4315 u90 90),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1280,Z5209,Z1280,Z1280⟩,⟨(R u113 Z2527 113),Z6434,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7281 u118 118),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4720 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z5376 u100 100),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R Z2696 u100 100),(R Z6750 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3547,Z7458,Z3547,Z3547⟩⟩,⟨⟨(R Z912 u90 90),(R Z4905 u76 76),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u104 Z2007 104),(R Z5564 u90 90),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2956 113),Z6862,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3774,Z7629,Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3810,(R (R Z7648 u28 28) u98 98),(R u1 Z12 1)⟩,⟨Z922,(R Z4918 u76 76),Z922,Z922⟩,⟨(R u104 Z2066 104),(R Z5571 u90 90),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2968,(R Z6879 u118 118),Z2968,Z2968⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4126,Z7841,(R (R Z193 u76 76) u100 100)⟩,⟨Z1074,(R Z5088 u90 90),Z1074,Z1074⟩,⟨Z2319,(R Z6124 u28 28),Z2319,Z2319⟩,⟨Z3124,Z7162,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z415 1),(R Z4332 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1287,Z5221,Z1287,Z1287⟩,⟨(R u113 Z2532 113),(R (R Z6456 u28 28) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),(R Z7292 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z671,(R Z4735 u76 76),Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5381 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),Z6756,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3566,(R Z7466 u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R Z7677 u28 28),Z35⟩,⟨Z964,(R Z4947 u76 76),Z964,Z964⟩,⟨Z2115,Z5701,Z2115,Z2115⟩,⟨Z3003,(R Z7054 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u70 Z275 70),Z4191,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1130,(R Z5113 u90 90),Z1130,Z1130⟩,⟨(R u38 Z2350 38),Z6202,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u30 Z3190 30),Z7194,(R u30 Z3190 30),(R u30 Z3190 30)⟩⟩,⟨⟨Z463,(R (R Z4408 u90 90) u112 112),Z463,Z463⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5309 u112 112),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u49 Z2549 49),(R Z6556 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,(R (R Z7333 u28 28) u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z743 79),Z4777,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R Z5413 u112 112),Z1765,Z1765⟩,⟨Z2806,(R Z6781 u28 28),Z2806,Z2806⟩,⟨Z3635,(R (R Z7511 u28 28) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3986,(R (R Z7746 u98 98) u118 118),(R u1 Z100 1)⟩,⟨(R Z995 u28 28),(R (R Z4987 u76 76) u112 112),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z2158 u44 44),Z5868,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3045 127),(R (R Z7093 u88 88) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4256,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1185,Z5171,Z1185,Z1185⟩,⟨(R u38 Z2366 38),Z6290,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3233 63),(R Z7225 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z510 u90 90),Z4504,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5332 u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2624 113),(R Z6622 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3445,Z7374,Z3445,Z3445⟩⟩,⟨⟨(R u15 Z763 15),(R Z4803 u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1828,(R Z5470 u100 100),Z1828,Z1828⟩,⟨Z2860,Z6815,Z2860,Z2860⟩,⟨Z3688,(R (R Z7544 u88 88) u118 118),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z156,(R Z4058 u76 76),Z7775,Z156⟩,⟨(R Z1022 u88 88),Z5066,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u108 Z2217 108),(R Z5982 u28 28),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3100 108),(R Z7129 u98 98),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R (R Z375 u6 6) u40 40),Z4302,(R (R Z375 u6 6) u40 40),(R (R Z375 u6 6) u40 40)⟩,⟨Z1205,Z5196,Z1205,Z1205⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6370 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),Z7257,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z618,Z4664,Z618,Z618⟩,⟨Z1499,Z5350,Z1499,Z1499⟩,⟨Z2671,Z6735,Z2671,Z2671⟩,⟨Z3505,Z7415,Z3505,Z3505⟩⟩,⟨⟨Z864,(R Z4867 u100 100),Z864,Z864⟩,⟨(R u38 Z1930 38),(R Z5526 u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2921 49),(R (R Z6846 u98 98) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3758,(R Z7591 u98 98),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R Z7652 u28 28),(R u65 Z21 65)⟩,⟨Z939,(R (R Z4923 u76 76) u90 90),Z939,Z939⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z5579 u90 90),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z2981,(R Z6883 u118 118),Z2981,Z2981⟩⟩,⟨⟨(R u1 Z211 1),(R Z4136 u90 90),(R Z7851 u118 118),(R u1 Z211 1)⟩,⟨(R u30 Z1078 30),(R Z5098 u112 112),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2330,Z6158,Z2330,Z2330⟩,⟨(R u127 Z3151 127),(R Z7170 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4360,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1296,(R (R Z5231 u90 90) u112 112),Z1296,Z1296⟩,⟨(R u113 Z2536 113),(R Z6470 u28 28),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,Z7304,Z3318,Z3318⟩⟩,⟨⟨(R Z693 u6 6),(R Z4750 u76 76),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u32 (R (R Z1631 u28 28) u31 31) 32),Z5396,(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u32 (R (R Z1631 u28 28) u31 31) 32)⟩,⟨(R u113 Z2739 113),Z6763,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3579,(R (R Z7489 u28 28) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R (R Z7685 u28 28) u118 118),(R u1 Z43 1)⟩,⟨Z969,(R Z4951 u76 76),Z969,Z969⟩,⟨Z2135,(R Z5771 u100 100),Z2135,Z2135⟩,⟨(R Z3013 u90 90),(R Z7066 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u70 Z285 70),(R Z4200 u90 90),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R Z1153 u31 31),(R Z5123 u112 112),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2354,(R Z6226 u118 118),Z2354,Z2354⟩,⟨(R u30 Z3196 30),(R (R Z7205 u88 88) u98 98),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨Z478,(R Z4420 u90 90),Z478,Z478⟩,⟨Z1371,Z5314,Z1371,Z1371⟩,⟨(R u113 Z2571 113),(R (R Z6564 u98 98) u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3397,(R Z7340 u28 28),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z748 79),(R Z4785 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1788,Z5417,Z1788,Z1788⟩,⟨(R u63 Z2826 63),(R Z6791 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3642,(R (R Z7527 u88 88) u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4000,(R (R Z7757 u98 98) u118 118),(R u65 Z117 65)⟩,⟨Z1000,(R (R Z5038 u76 76) u112 112),Z1000,Z1000⟩,⟨(R u108 Z2166 108),Z5883,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3056 127),Z7098,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4264,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u32 Z1190 32),Z5176,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2381,(R Z6310 u98 98),Z2381,Z2381⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7230 u28 28),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4568 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5336 u90 90) u112 112),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2635 113),(R Z6666 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3463,Z7387,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z767 15),(R Z4813 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,(R Z5503 u112 112),Z1871,Z1871⟩,⟨(R Z2880 u40 40),(R Z6820 u28 28),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3704,(R (R Z7555 u88 88) u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z161,(R Z4072 u76 76),(R Z7792 u118 118),Z161⟩,⟨Z1048,Z5072,Z1048,Z1048⟩,⟨(R u108 Z2224 108),Z5998,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3107 108),(R (R Z7135 u98 98) u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z379 u6 6) u40 40),Z4306,(R (R Z379 u6 6) u40 40),(R (R Z379 u6 6) u40 40)⟩,⟨Z1254,Z5202,Z1254,Z1254⟩,⟨(R Z2478 u40 40),(R (R Z6394 u88 88) u118 118),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3264,Z7264,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z634 15),Z4688,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5356,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2682,Z6740,Z2682,Z2682⟩,⟨Z3519,(R (R Z7432 u28 28) u118 118),Z3519,Z3519⟩⟩,⟨⟨Z887,Z4897,Z887,Z887⟩,⟨(R (R u38 (R Z1948 u6 6) 38) u40 40),(R Z5531 u90 90),(R (R u38 (R Z1948 u6 6) 38) u40 40),(R (R u38 (R Z1948 u6 6) 38) u40 40)⟩,⟨(R u113 Z2940 113),Z6853,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3762,(R Z7596 u98 98),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,(R (R Z7658 u28 28) u118 118),(R u65 Z25 65)⟩,⟨Z949,(R Z4936 u76 76),Z949,Z949⟩,⟨Z2086,(R (R Z5583 u90 90) u112 112),Z2086,Z2086⟩,⟨Z2988,(R Z7043 u98 98),Z2988,Z2988⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4164,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u30 Z1085 30),(R Z5103 u90 90),(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨Z2340,Z6170,Z2340,Z2340⟩,⟨(R u127 Z3162 127),(R Z7176 u28 28),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4373 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u30 Z1306 30),Z5255,(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2541,(R (R Z6486 u28 28) u118 118),Z2541,Z2541⟩,⟨Z3323,(R (R Z7310 u88 88) u98 98),Z3323,Z3323⟩⟩,⟨⟨(R u70 Z712 70),(R Z4754 u90 90),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5402,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2750 u118 118),(R Z6769 u98 98),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3614,(R Z7500 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R Z7735 u98 98),(R u65 Z63 65)⟩,⟨Z974,(R Z4963 u76 76),Z974,Z974⟩,⟨Z2143,(R (R Z5785 u100 100) u112 112),Z2143,Z2143⟩,⟨(R Z3017 u90 90),(R Z7080 u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),Z4228,(R (R u70 Z295 70) u102 102),(R (R u70 Z295 70) u102 102)⟩,⟨Z1168,Z5135,Z1168,Z1168⟩,⟨Z2358,Z6242,Z2358,Z2358⟩,⟨Z3215,(R Z7212 u88 88),Z3215,Z3215⟩⟩,⟨⟨Z484,Z4452,Z484,Z484⟩,⟨Z1382,Z5321,Z1382,Z1382⟩,⟨(R u49 Z2595 49),Z6586,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3418,(R Z7356 u98 98),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z752 79),Z4792,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1809,(R Z5424 u90 90),Z1809,Z1809⟩,⟨(R u127 Z2841 127),(R Z6797 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3654,(R Z7533 u88 88),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4028,(R Z7765 u98 98),(R u65 Z128 65)⟩,⟨Z1010,(R (R Z5051 u76 76) u112 112),Z1010,Z1010⟩,⟨(R u108 Z2174 108),Z5943,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3063 127),(R Z7109 u28 28),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4282,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1194,Z5186,Z1194,Z1194⟩,⟨(R (R Z2396 u102 102) u112 112),Z6334,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3251 127),(R Z7237 u28 28),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4588 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,Z5340,Z1490,Z1490⟩,⟨Z2656,(R Z6696 u118 118),Z2656,Z2656⟩,⟨Z3489,Z7396,Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4823 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1879 38),(R (R Z5511 u90 90) u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2885 u40 40),(R Z6826 u28 28),(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3716,(R Z7563 u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z167,(R Z4096 u76 76),(R Z7796 u118 118),Z167⟩,⟨Z1057,Z5076,Z1057,Z1057⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z6022 u118 118),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u108 Z3111 108),(R Z7143 u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u70 Z390 70),Z4312,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1273,Z5206,Z1273,Z1273⟩,⟨(R u49 Z2524 49),(R Z6410 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7270 u118 118),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4708,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5361,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2691,(R Z6746 u118 118),Z2691,Z2691⟩,⟨Z3539,(R (R Z7451 u98 98) u118 118),Z3539,Z3539⟩⟩,⟨⟨Z903,Z4901,Z903,Z903⟩,⟨(R Z2002 u40 40),(R (R Z5549 u90 90) u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2952 113),Z6859,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3767,(R Z7610 u118 118),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3849,(R Z7664 u28 28),(R u65 Z29 65)⟩,⟨Z953,(R (R Z4942 u76 76) u100 100),Z953,Z953⟩,⟨Z2108,(R (R Z5613 u100 100) u112 112),Z2108,Z2108⟩,⟨Z2992,Z7049,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z233 65),Z4184,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1094 30),(R Z5109 u90 90),(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨Z2345,(R Z6186 u28 28),Z2345,Z2345⟩,⟨(R u127 Z3166 127),(R Z7186 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z455,(R Z4392 u90 90),Z455,Z455⟩,⟨Z1341,(R Z5276 u100 100),Z1341,Z1341⟩,⟨(R u49 Z2545 49),(R Z6538 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3328,(R (R Z7318 u88 88) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z731 15),Z4768,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5408 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u38 Z2769 38),Z6776,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3619,(R (R Z7506 u28 28) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3934 u100 100),(R Z7740 u98 98),(R u65 Z69 65)⟩,⟨Z982,(R (R Z4972 u76 76) u90 90),Z982,Z982⟩,⟨Z2153,(R Z5847 u112 112),Z2153,Z2153⟩,⟨(R u63 Z3024 63),(R (R Z7085 u88 88) u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R u70 Z299 70) u102 102),Z4244,(R (R u70 Z299 70) u102 102),(R (R u70 Z299 70) u102 102)⟩,⟨(R Z1179 u88 88),(R (R Z5153 u100 100) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u38 Z2362 38),Z6270,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7217 u98 98),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4468,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1392,Z5326,Z1392,Z1392⟩,⟨(R u49 Z2610 49),Z6614,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3434,(R Z7361 u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z759 15),Z4798,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1815 u100 100),(R Z5430 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2850 127),(R Z6803 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3682,(R Z7538 u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z141,Z4044,Z7770,Z141⟩,⟨(R Z1017 u88 88),Z5058,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R Z2187 u98 98),Z5966,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7115 u28 28),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨Z353,Z4290,Z353,Z353⟩,⟨(R u32 Z1199 32),Z5191,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6350 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7253 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z567,Z4648,Z567,Z567⟩,⟨(R Z1494 u94 94),Z5346,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2666,(R Z6710 u118 118),Z2666,Z2666⟩,⟨Z3496,(R Z7403 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4846,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1919 u102 102),(R Z5518 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2912,(R Z6840 u98 98),Z2912,Z2912⟩,⟨Z3735,(R (R Z7568 u28 28) u98 98),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4108 u76 76) u112 112),(R Z7815 u118 118),(R (R Z189 u76 76) u100 100)⟩,⟨Z1064,(R Z5084 u112 112),Z1064,Z1064⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),Z6110,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,⟨Z3115,(R Z7150 u118 118),Z3115,Z3115⟩⟩,⟨⟨Z406,(R Z4316 u90 90),Z406,Z406⟩,⟨(R Z1282 u90 90),Z5210,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2528 113),Z6438,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),(R Z7288 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4724,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u30 Z1518 30),(R Z5377 u100 100),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R Z2697 u100 100),Z6751,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3553,(R Z7459 u118 118),Z3553,Z3553⟩⟩,⟨⟨Z913,(R Z4906 u76 76),Z913,Z913⟩,⟨(R u104 Z2009 104),(R Z5565 u90 90),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2958 113),Z6870,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3793,Z7631,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3813,(R (R Z7649 u28 28) u98 98),(R u1 Z18 1)⟩,⟨Z934,(R Z4920 u76 76),Z934,Z934⟩,⟨(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R (R Z5573 u90 90) u112 112),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112)⟩,⟨Z2976,Z6880,Z2976,Z2976⟩⟩,⟨⟨Z194,Z4128,(R Z7842 u118 118),Z194⟩,⟨Z1075,Z5090,Z1075,Z1075⟩,⟨Z2326,(R Z6130 u98 98),Z2326,Z2326⟩,⟨(R u63 Z3127 63),Z7167,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4344,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u30 Z1293 30),(R Z5223 u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u113 Z2533 113),(R Z6458 u28 28),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3295 127),(R Z7293 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u30 Z677 30),(R (R Z4737 u76 76) u90 90),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5393 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2707 49),Z6758,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3572,Z7467,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R Z7682 u28 28),(R u1 Z37 1)⟩,⟨Z965,(R (R Z4948 u76 76) u112 112),Z965,Z965⟩,⟨Z2125,(R Z5704 u112 112),Z2125,Z2125⟩,⟨Z3005,(R Z7058 u98 98),Z3005,Z3005⟩⟩,⟨⟨(R u70 Z276 70),Z4192,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1136,(R Z5114 u90 90),Z1136,Z1136⟩,⟨Z2351,Z6210,Z2351,Z2351⟩,⟨(R u30 Z3192 30),(R Z7200 u118 118),(R u30 Z3192 30),(R u30 Z3192 30)⟩⟩,⟨⟨Z471,(R Z4412 u90 90),Z471,Z471⟩,⟨(R (R Z1366 u28 28) u31 31),Z5311,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u49 Z2550 49),(R Z6558 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3359,(R Z7334 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z744 79),Z4781,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1770,(R Z5414 u112 112),Z1770,Z1770⟩,⟨(R u63 Z2814 63),(R Z6783 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3637,(R (R Z7522 u88 88) u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3988,(R Z7747 u98 98),(R u1 Z104 1)⟩,⟨(R Z996 u28 28),(R (R Z5014 u76 76) u100 100),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z2162 u44 44),(R Z5869 u112 112),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3049 127),(R Z7094 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4258 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1186,Z5173,Z1186,Z1186⟩,⟨Z2367,(R Z6294 u88 88),Z2367,Z2367⟩,⟨(R u63 Z3234 63),Z7226,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4508,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5333 u90 90),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2632 113),(R Z6624 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3446,(R Z7375 u118 118),Z3446,Z3446⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4809 u112 112),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1834,(R Z5472 u100 100),Z1834,Z1834⟩,⟨Z2863,(R Z6816 u118 118),Z2863,Z2863⟩,⟨Z3697,(R Z7545 u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z158,(R Z4060 u76 76),(R Z7785 u118 118),Z158⟩,⟨Z1023,(R Z5069 u112 112),Z1023,Z1023⟩,⟨(R u108 Z2218 108),(R Z5984 u28 28),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3101,(R Z7131 u98 98),Z3101,Z3101⟩⟩,⟨⟨(R (R Z376 u6 6) u40 40),Z4303,(R (R Z376 u6 6) u40 40),(R (R Z376 u6 6) u40 40)⟩,⟨Z1235,(R Z5198 u100 100),Z1235,Z1235⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6378 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),Z7259,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4672,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5351,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2673,(R Z6736 u28 28),Z2673,Z2673⟩,⟨Z3506,(R Z7421 u118 118),Z3506,Z3506⟩⟩,⟨⟨Z875,Z4886,Z875,Z875⟩,⟨(R u38 Z1932 38),(R (R Z5528 u90 90) u112 112),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2927 49),(R Z6847 u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3759,(R Z7593 u98 98),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R Z7654 u28 28),(R u65 Z22 65)⟩,⟨Z940,(R Z4925 u76 76),Z940,Z940⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z5580 u90 90),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨Z2984,(R Z7039 u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u1 Z212 1),Z4140,(R Z7852 u118 118),(R u1 Z212 1)⟩,⟨Z1080,Z5099,Z1080,Z1080⟩,⟨Z2331,(R Z6162 u118 118),Z2331,Z2331⟩,⟨(R u127 Z3152 127),Z7171,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4364,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1297,(R Z5232 u90 90),Z1297,Z1297⟩,⟨(R u113 Z2537 113),(R Z6472 u28 28),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3319,(R Z7305 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u70 Z702 70),Z4751,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1659,(R Z5399 u112 112),Z1659,Z1659⟩,⟨(R u113 Z2743 113),Z6764,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3589,(R (R Z7491 u88 88) u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R Z7686 u28 28),(R u1 Z44 1)⟩,⟨Z970,(R (R Z4952 u76 76) u90 90),Z970,Z970⟩,⟨Z2136,(R Z5773 u100 100),Z2136,Z2136⟩,⟨(R Z3014 u90 90),Z7067,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u70 Z287 70),Z4204,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R Z1154 u31 31),(R Z5128 u100 100),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2355,Z6230,Z2355,Z2355⟩,⟨(R u30 Z3197 30),(R Z7206 u88 88),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨Z481,Z4424,Z481,Z481⟩,⟨Z1375,Z5315,Z1375,Z1375⟩,⟨(R u113 Z2576 113),(R Z6566 u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3399,(R (R Z7341 u28 28) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z749 79),Z4786,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1789,(R Z5418 u90 90),Z1789,Z1789⟩,⟨(R u127 Z2834 127),(R Z6793 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3644,(R (R Z7528 u88 88) u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4012 u100 100),(R Z7758 u98 98),(R u65 Z118 65)⟩,⟨Z1004,(R Z5039 u76 76),Z1004,Z1004⟩,⟨Z2168,(R Z5899 u88 88),Z2168,Z2168⟩,⟨(R u127 Z3057 127),Z7104,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4266,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u32 Z1191 32),Z5177,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2384,Z6314,Z2384,Z2384⟩,⟨(R u127 Z3248 127),(R Z7234 u28 28),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4572 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u30 Z1452 30),(R Z5337 u90 90),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u113 Z2636 113),Z6670,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3465,Z7392,Z3465,Z3465⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4814 u90 90),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u38 Z1873 38),(R Z5505 u112 112),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2882 u40 40),(R Z6821 u28 28),(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3706,(R Z7556 u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z162,(R Z4076 u76 76),Z7793,Z162⟩,⟨Z1051,Z5073,Z1051,Z1051⟩,⟨(R u108 Z2225 108),Z6006,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3108,(R Z7136 u98 98),Z3108,Z3108⟩⟩,⟨⟨(R u70 Z380 70),Z4307,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1256,Z5203,Z1256,Z1256⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6398 u88 88),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3265 63),Z7266,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z643,Z4692,Z643,Z643⟩,⟨(R u30 Z1510 30),Z5358,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2684,Z6742,Z2684,Z2684⟩,⟨Z3521,(R Z7444 u98 98),Z3521,Z3521⟩⟩,⟨⟨Z888,(R Z4898 u112 112),Z888,Z888⟩,⟨(R (R u38 (R Z1950 u6 6) 38) u40 40),(R (R Z5544 u90 90) u100 100),(R (R u38 (R Z1950 u6 6) 38) u40 40),(R (R u38 (R Z1950 u6 6) 38) u40 40)⟩,⟨(R u113 Z2943 113),(R Z6854 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3763,(R Z7603 u118 118),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3842,(R Z7659 u28 28),(R u65 Z26 65)⟩,⟨Z950,(R Z4937 u76 76),Z950,Z950⟩,⟨Z2099,(R Z5584 u90 90),Z2099,Z2099⟩,⟨Z2989,Z7044,Z2989,Z2989⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4172,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u30 Z1087 30),(R (R Z5105 u90 90) u100 100),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2342,Z6174,Z2342,Z2342⟩,⟨(R u127 Z3163 127),(R Z7178 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4374 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1307 30),(R Z5270 u100 100),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u49 Z2542 49),(R Z6490 u28 28),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,(R Z7311 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u70 Z715 70),(R Z4758 u100 100),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5404 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u38 Z2756 38),Z6771,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3616,(R (R (R Z7502 u28 28) u88 88) u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R Z7737 u98 98),(R u65 Z64 65)⟩,⟨Z976,(R Z4965 u76 76),Z976,Z976⟩,⟨Z2144,(R Z5834 u112 112),Z2144,Z2144⟩,⟨Z3018,Z7081,Z3018,Z3018⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z4232,(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨Z1171,Z5136,Z1171,Z1171⟩,⟨(R u38 Z2359 38),(R Z6246 u28 28),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R Z3224 u118 118),(R (R Z7213 u88 88) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z485,(R Z4456 u112 112),Z485,Z485⟩,⟨Z1388,(R Z5323 u112 112),Z1388,Z1388⟩,⟨(R u49 Z2597 49),Z6590,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,(R Z7358 u98 98),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z753 79),(R Z4795 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1812 u100 100),(R (R Z5427 u90 90) u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2846 127),(R Z6798 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3661,(R Z7535 u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4032,(R (R Z7766 u98 98) u118 118),(R u65 Z129 65)⟩,⟨Z1011,(R (R Z5052 u76 76) u112 112),Z1011,Z1011⟩,⟨(R u108 Z2175 108),Z5951,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3068,(R Z7110 u28 28),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z344 79),Z4284,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u32 Z1196 32),(R Z5187 u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6338,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3252 127),(R Z7248 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4624,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1491,(R Z5342 u100 100),Z1491,Z1491⟩,⟨Z2661,Z6698,Z2661,Z2661⟩,⟨Z3491,(R Z7397 u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4824 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1897,(R Z5514 u90 90),Z1897,Z1897⟩,⟨(R u104 Z2891 104),(R (R Z6827 u28 28) u118 118),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3719,(R (R Z7564 u88 88) u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z173,(R Z4098 u76 76),Z7805,Z173⟩,⟨Z1058,(R Z5078 u100 100),Z1058,Z1058⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),Z6026,(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,⟨Z3112,Z7144,Z3112,Z3112⟩⟩,⟨⟨(R u104 (R u70 Z392 70) 104),(R Z4313 u90 90),(R u104 (R u70 Z392 70) 104),(R u104 (R u70 Z392 70) 104)⟩,⟨Z1274,Z5207,Z1274,Z1274⟩,⟨(R u113 Z2525 113),Z6414,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),Z7271,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4712 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 (R u30 Z1514 30) 32),Z5362,(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R Z2694 u100 100),Z6747,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3542,(R Z7452 u98 98),Z3542,Z3542⟩⟩,⟨⟨Z906,Z4902,Z906,Z906⟩,⟨(R u104 Z2004 104),(R (R Z5550 u90 90) u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2953 113),Z6860,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3771,(R Z7621 u118 118),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3854,(R (R Z7665 u28 28) u118 118),(R u65 Z30 65)⟩,⟨Z960,(R Z4944 u76 76),Z960,Z960⟩,⟨Z2110,(R Z5649 u112 112),Z2110,Z2110⟩,⟨Z2994,Z7050,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z237 65),Z4188,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u70 Z1108 70),(R Z5110 u90 90),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2347,(R Z6188 u28 28),Z2347,Z2347⟩,⟨Z3175,Z7187,Z3175,Z3175⟩⟩,⟨⟨Z459,(R Z4396 u90 90),Z459,Z459⟩,⟨Z1355,Z5295,Z1355,Z1355⟩,⟨(R u49 Z2546 49),(R Z6540 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3335,(R Z7319 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z735 15),Z4769,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1723 38),Z5410,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u38 Z2770 38),(R Z6777 u118 118),(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3620,(R (R Z7508 u28 28) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,(R Z3976 u76 76),(R Z7742 u98 98),Z88⟩,⟨Z983,(R (R (R Z4975 u76 76) u90 90) u112 112),Z983,Z983⟩,⟨Z2154,(R Z5849 u112 112),Z2154,Z2154⟩,⟨(R u63 Z3025 63),(R Z7089 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z300,Z4248,Z300,Z300⟩,⟨(R Z1180 u88 88),(R Z5154 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u38 Z2363 38),Z6278,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R (R Z3228 u94 94) u118 118),Z7218,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4476 u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1393,(R Z5327 u90 90),Z1393,Z1393⟩,⟨(R u113 Z2621 113),Z6616,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3436,Z7362,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z760 15),(R Z4799 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1817,Z5440,Z1817,Z1817⟩,⟨(R u127 Z2852 127),(R (R Z6804 u88 88) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3683,(R Z7540 u88 88),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z149,Z4048,Z7772,Z149⟩,⟨(R Z1018 u88 88),(R Z5059 u90 90),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2189,Z5970,Z2189,Z2189⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z7116 u28 28) u118 118),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨Z359,Z4292,Z359,Z359⟩,⟨(R u32 Z1200 32),Z5193,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6354 u28 28) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3256 127),(R Z7254 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4652,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1495 u94 94),Z5347,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2668,Z6731,Z2668,Z2668⟩,⟨Z3498,(R Z7407 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4848,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1920 u102 102),(R Z5519 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2914 49),(R Z6842 u98 98),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3739,(R Z7574 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4112 u76 76),Z7816,(R Z190 u100 100)⟩,⟨Z1070,Z5085,Z1070,Z1070⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R Z6114 u88 88),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,⟨(R u108 Z3116 108),Z7151,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u1 Z408 1),Z4320,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1283 u90 90),(R Z5212 u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2529 113),(R Z6442 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7289,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4728,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u30 Z1519 30),(R (R Z5378 u100 100) u112 112),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2698 u100 100),(R Z6752 u28 28),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3555,Z7462,Z3555,Z3555⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4907 u76 76) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u104 Z2010 104),(R Z5566 u90 90),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2961,(R Z6872 u118 118),Z2961,Z2961⟩,⟨Z3794,(R (R Z7643 u28 28) u98 98),Z3794,Z3794⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32480 ok32480)
