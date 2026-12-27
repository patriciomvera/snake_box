import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s30532 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 57349) (lf 57349)) (node (lf 15100813457) (lf 131952938975276) (lf 15100813457) (lf 15100813457)) (node (lf 7315628107) (lf 9002758795676143108132) (lf 7315628107) (lf 7315628107)) (lf 8389500973)) (node (node (lf 80999653353768227677749252) (lf 3391869) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167038635) (lf 119860592590926) (lf 129205167038635) (lf 129205167038635)) (node (lf 1089990970954121427) (lf 990883184735125542) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 9298276040563618513108)) (node (node (lf 10182981046451145187346) (lf 8265105194513416765456) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 91882494582086001678942224) (lf 9396019212) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9224371956382669815962) (lf 120958225186866) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 114852675792889672658419804)) (node (node (lf 1286173) (lf 8265096193911231774748) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 747674511205515276) (lf 102816351084699) (lf 102816351084699)) (lf 1925351) (lf 3326235))) (node (node (node (lf 1409392645) (lf 3424599) (lf 1409392645) (lf 1409392645)) (node (lf 30239724216359) (lf 102266258800686) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912858300559) (lf 90167201628196) (lf 114912858300559) (lf 114912858300559)) (lf 8855513644349823500462)) (node (node (lf 3154255887) (lf 6346382602065745772560) (lf 3154255887) (lf 3154255887)) (node (lf 33538124898317) (lf 117659958689846) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832803989) (lf 846770195682263082) (lf 14832803989) (lf 14832803989)) (lf 16577880279)) (node (node (lf 954848893111279748) (lf 1245208) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1089973376620322962) (lf 14966636582) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 6241820701) (lf 1044936275868319800) (lf 6241820701) (lf 6241820701)) (lf 1056863)) (node (node (lf 121508719730843) (lf 1376296) (lf 121508719730843) (lf 121508719730843)) (node (lf 16980091067) (lf 8560136003903971360780) (lf 16980091067) (lf 16980091067)) (lf 7047274567) (lf 3326245))) (node (node (node (lf 891803995751956615) (lf 3539297) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1035927981531652230) (lf 8265069182209072152622) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 53331750412305) (lf 120957285662756) (lf 53331750412305) (lf 53331750412305)) (lf 16175186152)) (node (node (lf 3288604689) (lf 94567664025616) (lf 3288604689) (lf 3288604689)) (node (lf 103915460010125) (lf 123159932829786) (lf 103915460010125) (lf 103915460010125)) (node (lf 16711868629) (lf 936849882931986480) (lf 16711868629) (lf 16711868629)) (lf 16712130793)) (node (node (lf 7896026202252887867526) (lf 138548666662936) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1107986675685277846) (lf 13556768842) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9298167940976811344028) (lf 115462277578826) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8658067577)) (node (node (lf 778273) (lf 123156577386536) (lf 778273) (lf 778273)) (node (lf 1507488) (lf 90169885884436) (lf 1507488) (lf 1507488)) (lf 66528037642281) (lf 3178801))) (node (node (node (lf 10403029131) (lf 3482023) (lf 10403029131) (lf 10403029131)) (node (lf 101716168335525) (lf 116560715481146) (lf 101716168335525) (lf 101716168335525)) (node (lf 1728595) (lf 909818389160394790) (lf 1728595) (lf 1728595)) (lf 16309182643)) (node (node (lf 5570453523) (lf 116557896908816) (lf 5570453523) (lf 5570453523)) (node (lf 96218677297294) (lf 8855419056655101018196) (lf 96218677297294) (lf 96218677297294)) (node (lf 51133398278219) (lf 1044943972181000240) (lf 51133398278219) (lf 51133398278219)) (lf 16980599027)) (node (node (lf 1946378251) (lf 8264925057125391384604) (lf 1946378251) (lf 1946378251)) (node (lf 16711622825) (lf 122609640243282) (lf 16711622825) (lf 16711622825)) (node (lf 12987084341976450695200) (lf 134155988795496) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3260681)) (node (node (lf 999887088542466190) (lf 113261241024556) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 6107553867) (lf 111060607123476) (lf 6107553867) (lf 6107553867)) (lf 1117024664621449384) (lf 3359035)))) (node (node (node (node (lf 1161938600137375748) (lf 3490127) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10773348923201055662084) (lf 8265069181109560524844) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 6241787917) (lf 7674611236765148987428) (lf 6241787917) (lf 6241787917)) (lf 7584211023)) (node (node (lf 86321394720901) (lf 3539325) (lf 86321394720901) (lf 86321394720901)) (node (lf 1053944579064430763) (lf 123159530176596) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1089990970954113170) (lf 846770192460939306) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 1135041812513980628)) (node (node (lf 86321931657363) (lf 9150666003643397701648) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466419) (lf 122604942622732) (lf 1466419) (lf 1466419)) (node (lf 53332555816989) (lf 990889781804892210) (lf 53332555816989) (lf 53332555816989)) (lf 114852675792886373586534460)) (node (node (lf 51131384569877) (lf 6420241649148895789096) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126003273486450858) (lf 765688909715030028) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 1876069) (lf 3490077))) (node (node (node (lf 11074117765) (lf 3490139) (lf 11074117765) (lf 11074117765)) (node (lf 100617059377319) (lf 117659421818926) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532717255) (lf 7674674287159932289060) (lf 131405532717255) (lf 131405532717255)) (lf 62129722695761)) (node (node (lf 9731956871) (lf 8264843985735028801552) (lf 9731956871) (lf 9731956871)) (node (lf 26941055082509) (lf 123159127523406) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 11409391658) (lf 1761367) (lf 1761367)) (lf 16577650871)) (node (node (lf 3691192343) (lf 119856968712216) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 1826864) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890978005) (lf 127555966140476) (lf 123709890978005) (lf 123709890978005)) (lf 974959)) (node (node (lf 121506840682637) (lf 119858042454056) (lf 121506840682637) (lf 121506840682637)) (node (lf 12684992669) (lf 115458116829196) (lf 12684992669) (lf 12684992669)) (lf 16577798375) (lf 3260711))) (node (node (node (lf 9740061028098951397380) (lf 3309923) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 31339370061863) (lf 9298167915131978907694) (lf 31339370061863) (lf 31339370061863)) (node (lf 62128917192721) (lf 891802893421166628) (lf 62128917192721) (lf 62128917192721)) (lf 1990771)) (node (node (lf 114909770817677) (lf 8043555114444149587984) (lf 114909770817677) (lf 114909770817677)) (node (lf 846771849111306380) (lf 138554572243056) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16711868569) (lf 990895278289027120) (lf 16711868569) (lf 16711868569)) (lf 136905641238713)) (node (node (lf 3825410069) (lf 6420223628153316507676) (lf 3825410069) (lf 3825410069)) (node (lf 31339772715033) (lf 14093639762) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826911) (lf 134153975529546) (lf 1826911) (lf 1826911)) (lf 8658034785)) (node (node (lf 778263) (lf 8855392010868080934952) (lf 778263) (lf 778263)) (node (lf 1468220762757849094) (lf 747678909252026388) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 136905372803303) (lf 3326257))) (node (node (node (lf 13624270987) (lf 3277173) (lf 13624270987) (lf 13624270987)) (node (lf 101166412513444) (lf 131953878499386) (lf 101166412513444) (lf 101166412513444)) (node (lf 12470512451469814947858) (lf 91266713255974) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 68727597867109)) (node (node (lf 14161191059) (lf 131951059927056) (lf 14161191059) (lf 14161191059)) (node (lf 26941189365801) (lf 8855419057754612645974) (lf 26941189365801) (lf 26941189365801)) (node (lf 138003542139091) (lf 1044950569250865200) (lf 138003542139091) (lf 138003542139091)) (lf 16846315739)) (node (node (lf 6107389979) (lf 1277980) (lf 6107389979) (lf 6107389979)) (node (lf 33539064487979) (lf 666609717912698892) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101304993) (lf 8117504252211544850506) (lf 15101304993) (lf 15101304993)) (lf 3244301)) (node (node (lf 6509830173) (lf 131952938975276) (lf 6509830173) (lf 6509830173)) (node (lf 58829979607051) (lf 9932996628) (lf 58829979607051) (lf 58829979607051)) (lf 7181262891) (lf 3326269)))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 1138823) (lf 1138823)) (node (lf 125905692598437) (lf 8265105209906579554348) (lf 125905692598437) (lf 125905692598437)) (node (lf 1495254455284219916) (lf 828752495148138532) (lf 1495254455284219916) (lf 1495254455284219916)) (lf 16175194343)) (node (node (lf 6346382602072256233604) (lf 3441023) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417261) (lf 138552827412566) (lf 1417261) (lf 1417261)) (node (lf 64327135158293) (lf 990885382684278826) (lf 64327135158293) (lf 64327135158293)) (lf 8121147495)) (node (node (lf 117108525703317) (lf 92369177608216) (lf 117108525703317) (lf 117108525703317)) (node (lf 1378164161762451474) (lf 1004413777510744084) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 68725718605853) (lf 115461069619256) (lf 68725718605853) (lf 68725718605853)) (lf 139104664395965)) (node (node (lf 85837127663781805736280084) (lf 8855211866882985787432) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 936825693676109836) (lf 1548349) (lf 1548349)) (lf 7852630117) (lf 3473695))) (node (node (node (lf 319495) (lf 3342685) (lf 319495) (lf 319495)) (node (lf 127004935774343) (lf 138550143057966) (lf 127004935774343) (lf 127004935774343)) (node (lf 8191291231262545068174) (lf 7453331372673524531236) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129454063665)) (node (node (lf 13892706443) (lf 92368640737296) (lf 13892706443) (lf 13892706443)) (node (lf 59926672416781) (lf 123159530176596) (lf 59926672416781) (lf 59926672416781)) (node (lf 16577650899) (lf 936842188229836842) (lf 16577650899) (lf 16577650899)) (lf 13872528070710259515496)) (node (node (lf 10268893319) (lf 100065759117336) (lf 10268893319) (lf 10268893319)) (node (lf 101717107957911) (lf 11946156082) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733455517) (lf 8560226102284798001212) (lf 121510733455517) (lf 121510733455517)) (lf 115457138689183988937637950)) (node (node (lf 121508719730837) (lf 6863008542915004121128) (lf 121508719730837) (lf 121508719730837)) (node (lf 516155) (lf 936825695555420172) (lf 516155) (lf 516155)) (lf 16040911015) (lf 3244331))) (node (node (node (lf 1188972293469110278) (lf 3342697) (lf 1188972293469110278) (lf 1188972293469110278)) (node (lf 7046766631) (lf 116560447045686) (lf 7046766631) (lf 7046766631)) (node (lf 132505178595473) (lf 936838889694953508) (lf 132505178595473) (lf 132505178595473)) (lf 16577896691)) (node (node (lf 114359947894926) (lf 9297933711458680799248) (lf 114359947894926) (lf 114359947894926)) (node (lf 61026184060971) (lf 8265123242996786741326) (lf 61026184060971) (lf 61026184060971)) (node (lf 16711950489) (lf 13288128560) (lf 16711950489) (lf 16711950489)) (lf 2056315)) (node (node (lf 12416393367) (lf 7822176177757792567324) (lf 12416393367) (lf 12416393367)) (node (lf 1405154423445192728) (lf 15570108511) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 778319) (lf 134154378182736) (lf 778319) (lf 778319)) (lf 3195139)) (node (node (lf 1319055) (lf 95669054717996) (lf 1319055) (lf 1319055)) (node (lf 127008023109831) (lf 846758097833033748) (lf 127008023109831) (lf 127008023109831)) (lf 132506789388457) (lf 3309875))) (node (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 127555698237604) (lf 1753174) (lf 127555698237604) (lf 127555698237604)) (node (lf 133605092925651) (lf 115459861659686) (lf 133605092925651) (lf 133605092925651)) (lf 13724936101522781798484)) (node (node (lf 14161240211) (lf 116557896908816) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688745) (lf 9298167939321234718810) (lf 62125695688745) (lf 62125695688745)) (node (lf 138003407855819) (lf 1098999263142838320) (lf 138003407855819) (lf 138003407855819)) (lf 16846119099)) (node (node (lf 12550643867) (lf 119857237147676) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550600218) (lf 6789140486433576091660) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 1098999263142969436) (lf 843877) (lf 843877)) (lf 3178773)) (node (node (lf 10805813401) (lf 9297978762848117375020) (lf 10805813401) (lf 10805813401)) (node (lf 128657491869899) (lf 6272640672762163413028) (lf 128657491869899) (lf 128657491869899)) (lf 16846250155) (lf 3211591)))) (node (node (node (node (lf 1089541) (lf 3293523) (lf 1089541) (lf 1089541)) (node (lf 1026915284316102788) (lf 9298167914032467279916) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 100949364644900102929465358) (lf 909817289648767012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16040943791)) (node (node (lf 774704907278172292) (lf 83572547584016) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 59926672416811) (lf 131956428636256) (lf 59926672416811) (lf 59926672416811)) (node (lf 14295916693) (lf 801734199408476202) (lf 14295916693) (lf 14295916693)) (lf 16712130803)) (node (node (lf 7822122132367603810436) (lf 95667712540696) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 102266796662930) (lf 122605479493652) (lf 102266796662930) (lf 102266796662930)) (node (lf 8389402717) (lf 8560226100085774745656) (lf 8389402717) (lf 8389402717)) (lf 139104597278908)) (node (node (lf 103914386186389) (lf 95668786282536) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570745373) (lf 76973062094860) (lf 68723570745373) (lf 68723570745373)) (lf 15638241445) (lf 3195173))) (node (node (node (lf 13355835527) (lf 3440993) (lf 13355835527) (lf 13355835527)) (node (lf 819750800968704134) (lf 119858445107246) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 6510223439) (lf 108862657576996) (lf 6510223439) (lf 6510223439)) (lf 111225898279995991730552880)) (node (node (lf 7600842263877932630150) (lf 8264898028930557345808) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 59927477723149) (lf 119861129461846) (lf 59927477723149) (lf 59927477723149)) (node (lf 16577650839) (lf 11945787440) (lf 16577650839) (lf 16577650839)) (lf 13872528070710125199416)) (node (node (lf 14429642899) (lf 119856968712216) (lf 14429642899) (lf 14429642899)) (node (lf 135801968418983) (lf 12617244732) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218653) (lf 120959567364166) (lf 139103322218653) (lf 139103322218653)) (lf 2023663)) (node (node (lf 8117414157133615939732) (lf 113260972589096) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12617973920) (lf 9003056020057410568204) (lf 12617973920) (lf 12617973920)) (lf 9076870068535266164902) (lf 3359023))) (node (node (node (lf 5033271307) (lf 3285391) (lf 5033271307) (lf 5033271307)) (node (lf 7046766629) (lf 131953610063926) (lf 7046766629) (lf 7046766629)) (node (lf 131955422773392) (lf 1098968476817391652) (lf 131955422773392) (lf 131955422773392)) (lf 16577880275)) (node (node (lf 1812111379) (lf 100065222246416) (lf 1812111379) (lf 1812111379)) (node (lf 96218744414351) (lf 9298167932724164952142) (lf 96218744414351) (lf 96218744414351)) (node (lf 136353804877976) (lf 14764703792) (lf 136353804877976) (lf 136353804877976)) (lf 8389615675)) (node (node (lf 12416458905) (lf 8855211860285916020764) (lf 12416458905) (lf 12416458905)) (node (lf 101717107875993) (lf 1826924) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827023) (lf 127558113624156) (lf 1827023) (lf 1827023)) (lf 3293443)) (node (node (lf 1826971) (lf 9297942734051098345516) (lf 1826971) (lf 1826971)) (node (lf 126457663250566) (lf 97866467393556) (lf 126457663250566) (lf 126457663250566)) (lf 9150666052579048063144) (lf 3424567))) (node (node (node (lf 24740957921293) (lf 3506553) (lf 24740957921293) (lf 24740957921293)) (node (lf 10994736881380184383498) (lf 2031736) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 133605361377491) (lf 134151559610406) (lf 133605361377491) (lf 133605361377491)) (lf 139104933028069)) (node (node (lf 15944596496403) (lf 131951059927056) (lf 15944596496403) (lf 15944596496403)) (node (lf 62125695672337) (lf 1004393985764278284) (lf 62125695672337) (lf 62125695672337)) (node (lf 9224371956933029675210) (lf 108863597101106) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 68727329366109)) (node (node (lf 12550627467) (lf 116558702215196) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393267) (lf 8117306059743079727116) (lf 138001394393267) (lf 138001394393267)) (lf 1594336947366314084) (lf 3375385)) (node (node (lf 10805780625) (lf 116559775957036) (lf 10805780625) (lf 10805780625)) (node (lf 1053962173398212746) (lf 91270471270436) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 68727060930661) (lf 3342663))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 155653) (lf 155653)) (node (lf 1843361) (lf 136350985551916) (lf 1843361) (lf 1843361)) (node (lf 6241738765) (lf 765702099828031524) (lf 6241738765) (lf 6241738765)) (lf 110016824881924623630630956)) (node (node (lf 86321394720907) (lf 3416479) (lf 86321394720907) (lf 86321394720907)) (node (lf 129204227498123) (lf 123159127523406) (lf 129204227498123) (lf 129204227498123)) (node (lf 981902380739747986) (lf 1044926380263669798) (lf 981902380739747986) (lf 981902380739747986)) (lf 1135043461982863588)) (node (node (lf 10182981044251920580612) (lf 8265123208911926280208) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11216124826914795126800) (lf 14966423564) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1810525) (lf 127555295051826) (lf 1810525) (lf 1810525)) (lf 114852675792889672658419772)) (node (node (lf 33537051025429) (lf 9298113862040845713436) (lf 33537051025429) (lf 33537051025429)) (node (lf 138001260109995) (lf 765688905688498188) (lf 138001260109995) (lf 138001260109995)) (lf 1990887) (lf 3375389))) (node (node (node (lf 2483134469) (lf 3490135) (lf 2483134469) (lf 2483134469)) (node (lf 56628540203047) (lf 1425454) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405666967751) (lf 1098968476816900132) (lf 131405666967751) (lf 131405666967751)) (lf 1974385)) (node (node (lf 5301739535) (lf 6420169578360718196752) (lf 5301739535) (lf 5301739535)) (node (lf 59927477723179) (lf 131953610063926) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443416725) (lf 111062083518506) (lf 16443416725) (lf 16443416725)) (lf 16577880247)) (node (node (lf 1237015) (lf 113259898847256) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 11409285162) (lf 1499191) (lf 1499191)) (node (lf 68725718556701) (lf 111063291478076) (lf 68725718556701) (lf 68725718556701)) (lf 1007735)) (node (node (lf 88521223348365) (lf 113260972589096) (lf 88521223348365) (lf 88521223348365)) (node (lf 103916399599773) (lf 846753703007846412) (lf 103916399599773) (lf 103916399599773)) (lf 7047274535) (lf 3162407))) (node (node (node (lf 1677860871) (lf 3162467) (lf 1677860871) (lf 1677860871)) (node (lf 1384489) (lf 8855419035764380090414) (lf 1384489) (lf 1384489)) (node (lf 7584096337) (lf 127554355527716) (lf 7584096337) (lf 7584096337)) (lf 16175186128)) (node (node (lf 5436219409) (lf 6715389541134645952528) (lf 5436219409) (lf 5436219409)) (node (lf 103365704237220) (lf 131956428636256) (lf 103365704237220) (lf 103365704237220)) (node (lf 14430150809) (lf 990893079265738800) (lf 14430150809) (lf 14430150809)) (lf 136905775456441)) (node (node (lf 1253401) (lf 8043708241229526974488) (lf 1253401) (lf 1253401)) (node (lf 1107986675685179542) (lf 14966931530) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1135030266232520860) (lf 120959835799626) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8658067569)) (node (node (lf 221207) (lf 131952670539816) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 8560027921910960783380) (lf 1630279) (lf 1630279)) (lf 13282196226605860044900) (lf 3211569))) (node (node (node (lf 11476770955) (lf 3506545) (lf 11476770955) (lf 11476770955)) (node (lf 128104447402149) (lf 117660227125306) (lf 128104447402149) (lf 128104447402149)) (node (lf 50033618231379) (lf 936839987327270950) (lf 50033618231379) (lf 50033618231379)) (lf 9224480056519836713138)) (node (node (lf 10134659219) (lf 117657408552976) (lf 10134659219) (lf 10134659219)) (node (lf 130853629149350) (lf 9298140914424935563348) (lf 130853629149350) (lf 130853629149350)) (node (lf 104576584825608357357961242) (lf 108858899480624) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16980599019)) (node (node (lf 3959660571) (lf 8855220867485170778140) (lf 3959660571) (lf 3959660571)) (node (lf 16711622809) (lf 6051198665889813790732) (lf 16711622809) (lf 16711622809)) (node (lf 106390194929471084095471648) (lf 16375513196) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3293449)) (node (node (lf 1318945) (lf 116559775957036) (lf 1318945) (lf 1318945)) (node (lf 7181393995) (lf 115458653700116) (lf 7181393995) (lf 7181393995)) (lf 1925227) (lf 3391803)))) (node (node (node (node (lf 1106053) (lf 3539279) (lf 1106053) (lf 1106053)) (node (lf 1315106069458231300) (lf 8265096202707324796972) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 7315529741) (lf 8117333094534983532580) (lf 7315529741) (lf 7315529741)) (lf 7584210991)) (node (node (lf 95117487743109) (lf 3359103) (lf 95117487743109) (lf 95117487743109)) (node (lf 1053937981860438154) (lf 131955623329876) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1744981) (lf 11408900138) (lf 1744981) (lf 1744981)) (lf 1135043461982748884)) (node (node (lf 117108257235091) (lf 85772107743256) (lf 117108257235091) (lf 117108257235091)) (node (lf 32439284424723) (lf 1099000914021089292) (lf 32439284424723) (lf 32439284424723)) (node (lf 6241869909) (lf 8560136028093227171896) (lf 6241869909) (lf 6241869909)) (lf 139105067245789)) (node (node (lf 51131384569869) (lf 94569274638376) (lf 51131384569869) (lf 51131384569869)) (node (lf 1126003273486450842) (lf 828739301008605196) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 7315726437) (lf 3522845))) (node (node (node (lf 11074183301) (lf 3178845) (lf 11074183301) (lf 11074183301)) (node (lf 96218610196615) (lf 119858445107246) (lf 96218610196615) (lf 96218610196615)) (node (lf 113813078204559) (lf 8560118002699601379364) (lf 113813078204559) (lf 113813078204559)) (lf 62129722695729)) (node (node (lf 11745239183) (lf 9297861653864642740240) (lf 11745239183) (lf 11745239183)) (node (lf 59926672416805) (lf 131955220676686) (lf 59926672416805) (lf 59926672416805)) (node (lf 12618104422856248672278) (lf 134151828045866) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9150697582724241866934)) (node (node (lf 5838675991) (lf 123155503644696) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407757334) (lf 122609103093808) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218715) (lf 12617351228) (lf 139103322218715) (lf 139103322218715)) (lf 974943)) (node (node (lf 121508719763613) (lf 123156577386536) (lf 121508719763613) (lf 121508719763613)) (node (lf 16980091053) (lf 120955675049996) (lf 16980091053) (lf 16980091053)) (lf 15638257863) (lf 3309863))) (node (node (node (lf 1188963496839135236) (lf 3342691) (lf 1188963496839135236) (lf 1188963496839135236)) (node (lf 3288670247) (lf 102266795671606) (lf 3288670247) (lf 3288670247)) (node (lf 12396716473473078771728) (lf 909817291930681380) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 7852679251)) (node (node (lf 87970662170764) (lf 8264916043329066860560) (lf 87970662170764) (lf 87970662170764)) (node (lf 103365704188044) (lf 8043735292514105196622) (lf 103365704188044) (lf 103365704188044)) (node (lf 16711950549) (lf 1044938474622779440) (lf 16711950549) (lf 16711950549)) (lf 16712114361)) (node (node (lf 10330428900450345598996) (lf 92369446043676) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279136297) (lf 14966997074) (lf 66524279136297) (lf 66524279136297)) (node (lf 794719) (lf 115462680232016) (lf 794719) (lf 794719)) (lf 8657969249)) (node (node (lf 86441664369572614215221262) (lf 8855401018067335692328) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1468229558850871302) (lf 765693303735009300) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 132506789404841) (lf 3162419))) (node (node (node (lf 11476885643) (lf 3309941) (lf 11476885643) (lf 11476885643)) (node (lf 127554691580068) (lf 138550948364346) (lf 127554691580068) (lf 127554691580068)) (node (lf 12470512453668838203410) (lf 97867675353126) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 68727597867093)) (node (node (lf 12013723795) (lf 138548129792016) (lf 12013723795) (lf 12013723795)) (node (lf 26941189365777) (lf 8855446079352376918102) (lf 26941189365777) (lf 26941189365777)) (node (lf 138003542139083) (lf 115455969345584) (lf 138003542139083) (lf 138003542139083)) (lf 16846315707)) (node (node (lf 85232590957988797898440714) (lf 113260167282716) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 67623924949019) (lf 6125057699778824273932) (lf 67623924949019) (lf 67623924949019)) (node (lf 123709890896033) (lf 8560235120479169036368) (lf 123709890896033) (lf 123709890896033)) (lf 3260685)) (node (node (lf 2214797329) (lf 138550008840236) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519692063694858) (lf 134150351650836) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 16040943819) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3195219) (lf 1204359) (lf 1204359)) (node (lf 125905424130181) (lf 8265123224305089069100) (lf 125905424130181) (lf 125905424130181)) (node (lf 1495254456089575436) (lf 846766893926055972) (lf 1495254456089575436) (lf 1495254456089575436)) (lf 16175194319)) (node (node (lf 702640716170477700) (lf 3506559) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941055131685) (lf 123159932829786) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327672045589) (lf 1044928579018031146) (lf 64327672045589) (lf 64327672045589)) (lf 8121147479)) (node (node (lf 117108257235077) (lf 94568200896536) (lf 117108257235077) (lf 117108257235077)) (node (lf 1378164162030886930) (lf 1004417076045676564) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 6510321749) (lf 120958627840056) (lf 6510321749) (lf 6510321749)) (lf 139105000128732)) (node (node (lf 85837127663781805736280076) (lf 9150359772062875484200) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064438813) (lf 945832893065068556) (lf 33539064438813) (lf 33539064438813)) (lf 7315693605) (lf 3490079))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (node (lf 100617059360903) (lf 100067235512366) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092566125265038) (lf 7674692301558441803812) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 111225898279995991999184976)) (node (node (lf 11745222791) (lf 92368640737296) (lf 11745222791) (lf 11745222791)) (node (lf 33538124849165) (lf 131955623329876) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134423) (lf 990885383758381098) (lf 14430134423) (lf 14430134423)) (lf 13872528070710259515448)) (node (node (lf 12282175639) (lf 113259898847256) (lf 12282175639) (lf 12282175639)) (node (lf 135802102669491) (lf 14966734898) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053766813) (lf 990895279363031100) (lf 139103053766813) (lf 139103053766813)) (lf 2056439)) (node (node (lf 121508719730829) (lf 100066832859176) (lf 121508719730829) (lf 121508719730829)) (node (lf 516151) (lf 945832894810177548) (lf 516151) (lf 516151)) (lf 16577781959) (lf 3260715))) (node (node (node (lf 1188972293469110276) (lf 3178861) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 3288670245) (lf 117659958689846) (lf 3288670245) (lf 3288670245)) (node (lf 132506252353681) (lf 9002947946860493013028) (lf 132506252353681) (lf 132506252353681)) (lf 16846332147)) (node (node (lf 114359947894924) (lf 95667175669776) (lf 114359947894924) (lf 114359947894924)) (node (lf 91277957943850287122169870) (lf 9150566958536455831630) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 136354475983060) (lf 13556596784) (lf 136354475983060) (lf 136354475983060)) (lf 8389615731)) (node (node (lf 101715631349909) (lf 94568469331996) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416639145) (lf 15571083368) (lf 12416639145) (lf 12416639145)) (node (lf 1843423) (lf 120960372670546) (lf 1843423) (lf 1843423)) (lf 3219847)) (node (node (lf 1826977) (lf 95669054717996) (lf 1826977) (lf 1826977)) (node (lf 118211393151111) (lf 9932505108) (lf 118211393151111) (lf 118211393151111)) (lf 136904835899561) (lf 3326259))) (node (node (node (lf 15944059559947) (lf 3408249) (lf 15944059559947) (lf 15944059559947)) (node (lf 1400875) (lf 1785946) (lf 1400875) (lf 1400875)) (node (lf 118211795902611) (lf 120957419880486) (lf 118211795902611) (lf 118211795902611)) (lf 139104933028083)) (node (node (lf 14161436819) (lf 117657408552976) (lf 14161436819) (lf 14161436819)) (node (lf 62125695688721) (lf 9298239996915272777818) (lf 62125695688721) (lf 62125695688721)) (node (lf 120410684874907) (lf 127550597431344) (lf 120410684874907) (lf 120410684874907)) (lf 9298289549712696230074)) (node (node (lf 14698127515) (lf 123155772080156) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124557991190806554) (lf 6936714439023520940044) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 942181) (lf 3277077)) (node (node (lf 10805813393) (lf 102266124582956) (lf 10805813393) (lf 10805813393)) (node (lf 119860593516682) (lf 747687701318516772) (lf 119860593516682) (lf 119860593516682)) (lf 15772246187) (lf 3227975)))) (node (node (node (node (lf 106501) (lf 3342675) (lf 106501) (lf 106501)) (node (lf 125355601207428) (lf 9298239971626505338924) (lf 125355601207428) (lf 125355601207428)) (node (lf 100949364644900102929432590) (lf 936838887815643172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16040911055)) (node (node (lf 774704907479523460) (lf 83572547584016) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 33538124898341) (lf 138553498501216) (lf 33538124898341) (lf 33538124898341)) (node (lf 134705007206611) (lf 828755797172748330) (lf 134705007206611) (lf 134705007206611)) (lf 16712130791)) (node (node (lf 954848893111279762) (lf 95667712540696) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 133053390700723) (lf 11006631972) (lf 133053390700723) (lf 133053390700723)) (node (lf 6510321693) (lf 936849884811231288) (lf 6510321693) (lf 6510321693)) (lf 1056891)) (node (node (lf 121506572230805) (lf 8855220874082240544808) (lf 121506572230805) (lf 121506572230805)) (node (lf 1423205656064000028) (lf 101164465455116) (lf 1423205656064000028) (lf 1423205656064000028)) (lf 16443547813) (lf 3227941))) (node (node (node (lf 11208417415) (lf 3473761) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981531660455) (lf 123156980039726) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7583965263) (lf 111061680865316) (lf 7583965263) (lf 7583965263)) (lf 111225898279994892218925104)) (node (node (lf 1187857) (lf 8855193839290336739344) (lf 1187857) (lf 1187857)) (node (lf 103915460059301) (lf 123159664394326) (lf 103915460059301) (lf 103915460059301)) (node (lf 135804116164807) (lf 1044932977064558640) (lf 135804116164807) (lf 135804116164807)) (lf 136905775554793)) (node (node (lf 12282159239) (lf 123155503644696) (lf 12282159239) (lf 12282159239)) (node (lf 135801968320663) (lf 14966816828) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103053717661) (lf 13288439878) (lf 139103053717661) (lf 139103053717661)) (lf 2023647)) (node (node (lf 8117414157133615939724) (lf 116559507521576) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1540280) (lf 1098955282677858316) (lf 1540280) (lf 1540280)) (lf 1908841) (lf 3408175))) (node (node (node (lf 5033385995) (lf 3375473) (lf 5033385995) (lf 5033385995)) (node (lf 3825606697) (lf 138550679928886) (lf 3825606697) (lf 3825606697)) (node (lf 1080987069898670224) (lf 828753594659766310) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16577880243)) (node (node (lf 3422724115) (lf 102264245534736) (lf 3422724115) (lf 3422724115)) (node (lf 131403384971431) (lf 8265105231896812109908) (lf 131403384971431) (lf 131403384971431)) (node (lf 136354475983000) (lf 15570108464) (lf 136354475983000) (lf 136354475983000)) (lf 8255332411)) (node (node (lf 828750302635278484) (lf 9297933718055750565916) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 136901614297257) (lf 16375513183) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843297) (lf 14764834908) (lf 1843297) (lf 1843297)) (lf 3178761)) (node (node (lf 1237135) (lf 100067101294636) (lf 1237135) (lf 1237135)) (node (lf 126458200121478) (lf 101165002326036) (lf 126458200121478) (lf 126458200121478)) (lf 1080992019110461608) (lf 3506487))) (node (node (node (lf 1946296333) (lf 3187075) (lf 1946296333) (lf 1946296333)) (node (lf 102816082665643) (lf 2064508) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410953375891) (lf 7674737338654227218470) (lf 120410953375891) (lf 120410953375891)) (lf 139104933028053)) (node (node (lf 15944596496389) (lf 138548129792016) (lf 15944596496389) (lf 15944596496389)) (node (lf 62125695639569) (lf 1004396184787566604) (lf 62125695639569) (lf 62125695639569)) (node (lf 8191345281055680184474) (lf 111062620389426) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 68727329366077)) (node (node (lf 14698111115) (lf 117658213859356) (lf 14698111115) (lf 14698111115)) (node (lf 103916399583387) (lf 8560027917512914272268) (lf 103916399583387) (lf 103916399583387)) (lf 1892581) (lf 3408153)) (node (node (lf 1319065) (lf 117659287601196) (lf 1319065) (lf 1319065)) (node (lf 6241787979) (lf 8117315080136474017828) (lf 6241787979) (lf 6241787979)) (lf 8389533805) (lf 3162443))))) (node (node (node (node (node (lf 155655) (lf 3408207) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 138550008840236) (lf 1351717) (lf 1351717)) (node (lf 7315480589) (lf 6936741473815424745508) (lf 7315480589) (lf 7315480589)) (lf 1957999)) (node (node (lf 95117487743115) (lf 3441021) (lf 95117487743115) (lf 95117487743115)) (node (lf 129205167055019) (lf 131955220676686) (lf 129205167055019) (lf 129205167055019)) (node (lf 1089988771796639890) (lf 9003056034351061729318) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 1135043461982863572)) (node (node (lf 10182981046450943836164) (lf 9298140877041540218896) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11216124826914795094032) (lf 990868890211549196) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6510321755) (lf 11946262578) (lf 6510321755) (lf 6510321755)) (lf 114852675792889672658288700)) (node (node (lf 33537050976269) (lf 8265105201110486532124) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001260044443) (lf 6789167508031340363788) (lf 138001260044443) (lf 138001260044443)) (lf 1990891) (lf 3391773))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794660253702) (lf 113261375242286) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 114912858267791) (lf 97867541135396) (lf 114912858267791) (lf 114912858267791)) (lf 62129856946281)) (node (node (lf 5301985295) (lf 85771570872336) (lf 5301985295) (lf 5301985295)) (node (lf 59926403964941) (lf 8265123232001670463546) (lf 59926403964941) (lf 59926403964941)) (node (lf 134705007206549) (lf 120957688315946) (lf 134705007206549) (lf 134705007206549)) (lf 16577781975)) (node (node (lf 1677910035) (lf 116558433779736) (lf 1677910035) (lf 1677910035)) (node (lf 31339772796967) (lf 14966669354) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369885) (lf 115461338054716) (lf 8389369885) (lf 8389369885)) (lf 1007727)) (node (node (lf 103914654638229) (lf 116559507521576) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100906021037) (lf 111060070252556) (lf 139100906021037) (lf 139100906021037)) (lf 6912794663) (lf 3211559))) (node (node (node (lf 1677860869) (lf 3195235) (lf 1677860869) (lf 1677860869)) (node (lf 26940786663461) (lf 9298140893534214635566) (lf 26940786663461) (lf 26940786663461)) (node (lf 6510223377) (lf 11006738468) (lf 6510223377) (lf 6510223377)) (lf 132507124957392)) (node (node (lf 82209907429036952849072140) (lf 6862963493724590800912) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 95119165653132) (lf 138553498501216) (lf 95119165653132) (lf 95119165653132)) (node (lf 16711950551) (lf 1044936275599491120) (lf 16711950551) (lf 16711950551)) (lf 16712130745)) (node (node (lf 1677910037) (lf 9298113859841822457880) (lf 1677910037) (lf 1677910037)) (node (lf 1107986125593821334) (lf 13959422032) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1135028616763703452) (lf 127556905664586) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8658067553)) (node (node (lf 221199) (lf 136350717116456) (lf 221199) (lf 221199)) (node (lf 47834057990151) (lf 738671709997269012) (lf 47834057990151) (lf 47834057990151)) (lf 13282160193960349040680) (lf 3244337))) (node (node (node (lf 13624254603) (lf 3178869) (lf 13624254603) (lf 13624254603)) (node (lf 128105521160359) (lf 119859250413626) (lf 128105521160359) (lf 128105521160359)) (node (lf 12470512453668972429395) (lf 990883183661023270) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 2007157)) (node (node (lf 10403094675) (lf 119856431841296) (lf 10403094675) (lf 10403094675)) (node (lf 130853629149326) (lf 9298167936022699835476) (lf 130853629149326) (lf 130853629149326)) (node (lf 104576584825608357357895706) (lf 990902974870536240) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16980599003)) (node (node (lf 6107144219) (lf 100066027552796) (lf 6107144219) (lf 6107144219)) (node (lf 1116994424628641944) (lf 666609713886167052) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 12987084341976450596896) (lf 990900776921169990) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3178765)) (node (node (lf 2214830105) (lf 119858310889516) (lf 2214830105) (lf 2214830105)) (node (lf 6107521035) (lf 120956211920916) (lf 6107521035) (lf 6107521035)) (lf 7315742795) (lf 3506491)))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 1138821) (lf 1138821)) (node (lf 1315106069726666756) (lf 8855392013067104190508) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 7315628045) (lf 765702103854563364) (lf 7315628045) (lf 7315628045)) (lf 7449731119)) (node (node (lf 95118293082253) (lf 3383707) (lf 95118293082253) (lf 95118293082253)) (node (lf 1053944578930204810) (lf 138552693194836) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 64327672045651) (lf 891806189405732906) (lf 64327672045651) (lf 64327672045651)) (lf 2023543)) (node (node (lf 117108525670547) (lf 85772107743256) (lf 117108525670547) (lf 117108525670547)) (node (lf 63225878470707) (lf 9932890132) (lf 63225878470707) (lf 63225878470707)) (node (lf 8389369947) (lf 111063023042616) (lf 8389369947) (lf 8389369947)) (lf 139105067245757)) (node (node (lf 85835946946058649289785356) (lf 94569274638376) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1126003273486385306) (lf 846753699786522636) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 7852597349) (lf 3359007))) (node (node (node (lf 90169886736517) (lf 3244381) (lf 90169886736517) (lf 90169886736517)) (node (lf 127005338443943) (lf 123156980039726) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405532717199) (lf 828752498637864996) (lf 131405532717199) (lf 131405532717199)) (lf 70926084186161)) (node (node (lf 13892722831) (lf 6346436645261274316816) (lf 13892722831) (lf 13892722831)) (node (lf 33538393350157) (lf 117661971955796) (lf 33538393350157) (lf 33538393350157)) (node (lf 12618104422856248573974) (lf 891806191956049962) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2039929)) (node (node (lf 5838921751) (lf 131951596797976) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730988573316399126) (lf 122610311200816) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709890977949) (lf 134153036005436) (lf 123709890977949) (lf 123709890977949)) (lf 909407)) (node (node (lf 103914386137229) (lf 131952670539816) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091037) (lf 9396125708) (lf 16980091037) (lf 16980091037)) (lf 15638257831) (lf 3162411))) (node (node (node (lf 1188972292932157444) (lf 3178857) (lf 1188972292932157444) (lf 1188972292932157444)) (node (lf 57727649128487) (lf 1490998) (lf 57727649128487) (lf 57727649128487)) (node (lf 132506252353743) (lf 8117504231320823922724) (lf 132506252353743) (lf 132506252353743)) (lf 7852679219)) (node (node (lf 936836693155233932) (lf 8855211853688846254096) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1433647) (lf 8043744299713359953998) (lf 1433647) (lf 1433647)) (node (lf 15101239449) (lf 103361341259824) (lf 15101239449) (lf 15101239449)) (lf 16712016057)) (node (node (lf 101715094462613) (lf 6715371533333206204444) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524279136281) (lf 14764728412) (lf 66524279136281) (lf 66524279136281)) (node (lf 778331) (lf 120960238452816) (lf 778331) (lf 778331)) (lf 3162371)) (node (node (lf 1319067) (lf 8855446054063609479208) (lf 1319067) (lf 1319067)) (node (lf 1468229559387742214) (lf 93468420816916) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 136904835915945) (lf 3195187))) (node (node (node (lf 13624369291) (lf 3342709) (lf 13624369291) (lf 13624369291)) (node (lf 1044936279962468516) (lf 1687630) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12470512453668972421138) (lf 101166210285606) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 13724936103172250681444)) (node (node (lf 14161207443) (lf 102264245534736) (lf 14161207443) (lf 14161207443)) (node (lf 62125695688749) (lf 9298167937122211463254) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510733373595) (lf 1044956066809086000) (lf 121510733373595) (lf 121510733373595)) (lf 16846250203)) (node (node (lf 10537361555) (lf 116558702215196) (lf 10537361555) (lf 10537361555)) (node (lf 94902964506261946789871642) (lf 6272631652368769122316) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101206689) (lf 990906274479308880) (lf 15101206689) (lf 15101206689)) (lf 3293453)) (node (node (lf 6509830169) (lf 100067101294636) (lf 6509830169) (lf 6509830169)) (node (lf 129207314800843) (lf 8560226080294565445652) (lf 129207314800843) (lf 129207314800843)) (lf 16040943787) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3227987) (lf 1204363) (lf 1204363)) (node (lf 94569275629700) (lf 9298140892434703007788) (lf 94569275629700) (lf 94569275629700)) (node (lf 1695823) (lf 11006246948) (lf 1695823) (lf 1695823)) (lf 16175194287)) (node (node (lf 774698310208405636) (lf 3539327) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538393350187) (lf 131956025983066) (lf 33538393350187) (lf 33538393350187)) (node (lf 14832804051) (lf 93465736511530) (lf 14832804051) (lf 14832804051)) (lf 8121147447)) (node (node (lf 117108525670533) (lf 94568200896536) (lf 117108525670533) (lf 117108525670533)) (node (lf 133603213631667) (lf 990873288258060308) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057749) (lf 12348915768) (lf 68725987057749) (lf 68725987057749)) (lf 139105000128700)) (node (node (lf 85837127663781805736230924) (lf 9297933724652820332584) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860077) (lf 990868890009862156) (lf 68723570860077) (lf 68723570860077)) (lf 7852564517) (lf 3522847))) (node (node (node (lf 4765048839) (lf 3375457) (lf 4765048839) (lf 4765048839)) (node (lf 127005875364007) (lf 116559910174766) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092016033906830) (lf 8560136017098110894116) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 111225344864161882050265136)) (node (node (lf 13892706439) (lf 7600815242275805528080) (lf 13892706439) (lf 13892706439)) (node (lf 59927477723173) (lf 136353669906516) (lf 59927477723173) (lf 59927477723173)) (node (lf 16577650887) (lf 1044928579286925354) (lf 16577650887) (lf 16577650887)) (lf 13872496543863466164280)) (node (node (lf 14429659287) (lf 116558433779736) (lf 14429659287) (lf 14429659287)) (node (lf 101717107859607) (lf 12348809272) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218709) (lf 1044938474891575356) (lf 139103322218709) (lf 139103322218709)) (lf 2056431)) (node (node (lf 6936696433977169445004) (lf 7896026211044618059816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516143) (lf 990868891083964428) (lf 516143) (lf 516143)) (lf 16577781927) (lf 3309867))) (node (node (node (lf 1138699) (lf 3244397) (lf 1138699) (lf 1138699)) (node (lf 57727649128485) (lf 119858981978166) (lf 57727649128485) (lf 57727649128485)) (node (lf 131956429430990) (lf 8560280132286187012132) (lf 131956429430990) (lf 131956429430990)) (lf 16443662547)) (node (node (lf 1204243) (lf 95667175669776) (lf 1204243) (lf 1204243)) (node (lf 91277957943850287122137102) (lf 9298140911126400680014) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123159665344664) (lf 13959299120) (lf 123159665344664) (lf 123159665344664)) (lf 8389615723)) (node (node (lf 10805780629) (lf 6715389547731715719196) (lf 10805780629) (lf 10805780629)) (node (lf 12416639129) (lf 884799) (lf 12416639129) (lf 12416639129)) (node (lf 1827035) (lf 14093746258) (lf 1827035) (lf 1827035)) (lf 3260675)) (node (node (lf 1269911) (lf 7822203208151649861676) (lf 1269911) (lf 1269911)) (node (lf 126458200178887) (lf 990873288056373268) (lf 126458200178887) (lf 126458200178887)) (lf 136905372803241) (lf 3359031))) (node (node (node (lf 1946263563) (lf 3424633) (lf 1946263563) (lf 1946263563)) (node (lf 32438747504683) (lf 1835104) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605361361107) (lf 127554489745446) (lf 133605361361107) (lf 133605361361107)) (lf 136905641320661)) (node (node (lf 7748434236364146507923) (lf 119856431841296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941055115281) (lf 9298240000213807661152) (lf 26941055115281) (lf 26941055115281)) (node (lf 138003407855771) (lf 134148204101680) (lf 138003407855771) (lf 138003407855771)) (lf 2072701)) (node (node (lf 12550627475) (lf 131951865233436) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648939) (lf 90169349013516) (lf 103916399648939) (lf 103916399648939)) (lf 942183) (lf 3293461)) (node (node (lf 1319069) (lf 8264979109117012951084) (lf 1319069) (lf 1319069)) (node (lf 128656686538890) (lf 6789149506826970382372) (lf 128656686538890) (lf 128656686538890)) (lf 1126030764498567338) (lf 3260743)))) (node (node (node (node (lf 172037) (lf 3359063) (lf 172037) (lf 172037)) (node (lf 125355869642884) (lf 9298276000423524368428) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912858300615) (lf 990882084149395492) (lf 114912858300615) (lf 114912858300615)) (lf 16040911023)) (node (node (lf 1171471) (lf 8855121781696298680336) (lf 1171471) (lf 1171471)) (node (lf 24741897609229) (lf 138554572243056) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330785941) (lf 103365502009386) (lf 121510330785941) (lf 121510330785941)) (lf 16712130775)) (node (node (lf 954846693886673028) (lf 100065759117336) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 133053122240658) (lf 14966620196) (lf 133053122240658) (lf 133053122240658)) (node (lf 68725987057693) (lf 8560280143281303289912) (lf 68725987057693) (lf 68725987057693)) (lf 1056887)) (node (node (lf 103914386186381) (lf 100066832859176) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107373) (lf 828739304498331660) (lf 12685107373) (lf 12685107373)) (lf 134155989721252) (lf 3260709))) (node (node (node (lf 13355901063) (lf 3490145) (lf 13355901063) (lf 13355901063)) (node (lf 1035923583082487942) (lf 131953073193006) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436465169) (lf 114360215797796) (lf 5436465169) (lf 5436465169)) (lf 132507192074449)) (node (node (lf 3288473615) (lf 9297915697060171284496) (lf 3288473615) (lf 3288473615)) (node (lf 95119232770189) (lf 136353804124246) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798001593970114710) (lf 846777889042399280) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712130805)) (node (node (lf 14429642887) (lf 131951596797976) (lf 14429642887) (lf 14429642887)) (node (lf 828762948696850582) (lf 13288333382) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1135030266232520916) (lf 134153707094086) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 1958111)) (node (node (lf 8117414155484147122316) (lf 117659019165736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12617973920) (lf 6272631656766815633428) (lf 12617973920) (lf 12617973920)) (lf 66528037642343) (lf 3506479))) (node (node (node (lf 5033517067) (lf 3441009) (lf 5033517067) (lf 5033517067)) (node (lf 7046832169) (lf 1523770) (lf 7046832169) (lf 7046832169)) (node (lf 1080987069898670224) (lf 11140464678) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16846315731)) (node (node (lf 5570207763) (lf 1179664) (lf 5570207763) (lf 5570207763)) (node (lf 131403384971407) (lf 8855401042256591503444) (lf 131403384971407) (lf 131403384971407)) (node (lf 136354475966616) (lf 884784) (lf 136354475966616) (lf 136354475966616)) (lf 8255266875)) (node (node (lf 1269787) (lf 95667980976156) (lf 1269787) (lf 1269787)) (node (lf 136901614297241) (lf 16376389748) (lf 136901614297241) (lf 136901614297241)) (node (lf 12987084341976450695248) (lf 134155183489116) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3211529)) (node (node (lf 1826967) (lf 102266124582956) (lf 1826967) (lf 1826967)) (node (lf 1035945575865442438) (lf 103364025614356) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1117020816129425576) (lf 3522871))) (node (node (node (lf 3020038157) (lf 3219847) (lf 3020038157) (lf 3020038157)) (node (lf 96218878664843) (lf 116562057658446) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605092909203) (lf 891803992932794406) (lf 133605092909203) (lf 133605092909203)) (lf 136905641205973)) (node (node (lf 46731190542357) (lf 8855364976076177129488) (lf 46731190542357) (lf 46731190542357)) (node (lf 11215841098488869093392) (lf 122604942131212) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9224371956933029675162) (lf 114361155321906) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68727329235005)) (node (node (lf 14698373275) (lf 119857237147676) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393259) (lf 738667311950757900) (lf 138001394393259) (lf 138001394393259)) (lf 1925349) (lf 3424537)) (node (node (lf 15100813465) (lf 119858310889516) (lf 15100813465) (lf 15100813465)) (node (lf 7315529803) (lf 8560036937906308562980) (lf 7315529803) (lf 7315529803)) (lf 68727060930605) (lf 3244363))))) (node (node (node (node (node (lf 155659) (lf 3457359) (lf 155659) (lf 155659)) (node (lf 1315075283132653572) (lf 8043708252224643252268) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 7315628113) (lf 93469494558756) (lf 7315628113) (lf 7315628113)) (lf 7584211047)) (node (node (lf 95118293049483) (lf 3506557) (lf 95118293049483) (lf 95118293049483)) (node (lf 837765199746654346) (lf 138552290541646) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1089990970819895442) (lf 1098969576329019430) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 1117027414004498644)) (node (node (lf 10182981046451145187332) (lf 9298167898639304491024) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11216124826914660876304) (lf 1004423672578670604) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 68725987057755) (lf 134152364916786) (lf 68725987057755) (lf 68725987057755)) (lf 114852675792889672121417788)) (node (node (lf 51129237020685) (lf 9298140883638609985564) (lf 51129237020685) (lf 51129237020685)) (node (lf 846779546229620890) (lf 6936741460621285212172) (lf 846779546229620890) (lf 846779546229620890)) (lf 133056612319460) (lf 3440925))) (node (node (node (lf 10000375941) (lf 3391835) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192706764806) (lf 116559910174766) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 131405666967695) (lf 101166076067876) (lf 131405666967695) (lf 131405666967695)) (lf 70926084186217)) (node (node (lf 9731956875) (lf 85771570872336) (lf 9731956875) (lf 9731956875)) (node (lf 33538393350181) (lf 117661569302606) (lf 33538393350181) (lf 33538393350181)) (node (lf 1098999269653364884) (lf 127554758180906) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16577781943)) (node (node (lf 1677910023) (lf 117657945423896) (lf 1677910023) (lf 1677910023)) (node (lf 93696104730989123407855654) (lf 778288) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 105181121531399715726983196) (lf 120958896275516) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 1007711)) (node (node (lf 103914654638221) (lf 117659019165736) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021021) (lf 114358605185036) (lf 139100906021021) (lf 139100906021021)) (lf 16040927463) (lf 3227943))) (node (node (node (lf 2751668241) (lf 3260771) (lf 2751668241) (lf 2751668241)) (node (lf 2751782949) (lf 8855446057362144362542) (lf 2751782949) (lf 2751782949)) (node (lf 7583965201) (lf 134151425392676) (lf 7583965201) (lf 7583965201)) (lf 16175136976)) (node (node (lf 114908697059469) (lf 94567664025616) (lf 114908697059469) (lf 114908697059469)) (node (lf 103365704237196) (lf 136355548954736) (lf 103365704237196) (lf 103365704237196)) (node (lf 15101255833) (lf 12616958000) (lf 15101255833) (lf 15101255833)) (lf 16712114409)) (node (node (lf 2214797333) (lf 6346436651858344083484) (lf 2214797333) (lf 2214797333)) (node (lf 1515577) (lf 14966980688) (lf 1515577) (lf 1515577)) (node (lf 1135030266232471708) (lf 13556875338) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8658034801)) (node (node (lf 778267) (lf 138549740404776) (lf 778267) (lf 778267)) (node (lf 1468229559387799623) (lf 91269397528596) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 13282196222757368004648) (lf 3309873))) (node (node (node (lf 11476787339) (lf 3228021) (lf 11476787339) (lf 11476787339)) (node (lf 128105521160357) (lf 123157785346106) (lf 128105521160357) (lf 128105521160357)) (node (lf 12470404365078758055954) (lf 1044926379994775590) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 66528306159701)) (node (node (lf 12013707411) (lf 123154966773776) (lf 12013707411) (lf 12013707411)) (node (lf 130853629116558) (lf 8265123247394833252438) (lf 130853629116558) (lf 130853629116558)) (node (lf 121510733439179) (lf 114356457701424) (lf 121510733439179) (lf 121510733439179)) (lf 16980598971)) (node (node (lf 3959644179) (lf 102265050841116) (lf 3959644179) (lf 3959644179)) (node (lf 1531963) (lf 81373255860236) (lf 1531963) (lf 1531963)) (node (lf 15101305041) (lf 1098987168515063878) (lf 15101305041) (lf 15101305041)) (lf 3195149)) (node (node (lf 2214830097) (lf 123156845821996) (lf 2214830097) (lf 2214830097)) (node (lf 58829174300683) (lf 127553281785876) (lf 58829174300683) (lf 58829174300683)) (lf 7315742763) (lf 3522875)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 95119098552453) (lf 9298113870836938735660) (lf 95119098552453) (lf 95119098552453)) (node (lf 1495245659191197708) (lf 9002776810074652622884) (lf 1495245659191197708) (lf 1495245659191197708)) (lf 16175194347)) (node (node (lf 95118293049477) (lf 3408255) (lf 95118293049477) (lf 95118293049477)) (node (lf 1053944579064422538) (lf 123159664394326) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 51132995624981) (lf 936842186350526506) (lf 51132995624981) (lf 51132995624981)) (lf 8121147507)) (node (node (lf 86321931657349) (lf 92369177608216) (lf 86321931657349) (lf 86321931657349)) (node (lf 63225878437907) (lf 14966489108) (lf 63225878437907) (lf 63225878437907)) (node (lf 6241869853) (lf 114361557975096) (lf 6241869853) (lf 6241869853)) (lf 139105067049149)) (node (node (lf 85837127537679366701088780) (lf 7822194198753371848744) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1126002723126591642) (lf 9395634188) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7047258149) (lf 3408159))) (node (node (node (lf 1105927) (lf 3293533) (lf 1105927) (lf 1105927)) (node (lf 100616656707719) (lf 131953073193006) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092566125297862) (lf 103365099356196) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129722499121)) (node (node (lf 11745222795) (lf 6420223621556246741008) (lf 11745222795) (lf 11745222795)) (node (lf 59927477755949) (lf 119860995244116) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430134471) (lf 909820590465564714) (lf 14430134471) (lf 14430134471)) (lf 66528306077753)) (node (node (lf 10268893331) (lf 138548666662936) (lf 10268893331) (lf 10268893331)) (node (lf 101717107957927) (lf 14966161456) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766869) (lf 7674737350748855124028) (lf 139103053766869) (lf 139103053766869)) (lf 909375)) (node (node (lf 121506572181645) (lf 138549740404776) (lf 121506572181645) (lf 121506572181645)) (node (lf 1135011022429847708) (lf 134149814779916) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 16040911047) (lf 3195179))) (node (node (node (lf 1188972293469028356) (lf 3309929) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 3825541159) (lf 113261912113206) (lf 3825541159) (lf 3825541159)) (node (lf 123709085573265) (lf 8560226089090658467876) (lf 123709085573265) (lf 123709085573265)) (lf 7718199347)) (node (node (lf 936836693155233932) (lf 9150359758868735950864) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 26941189349415) (lf 8265105228598277226574) (lf 26941189349415) (lf 26941189349415)) (node (lf 16711852185) (lf 1098981670956531760) (lf 16711852185) (lf 16711852185)) (lf 1121531563521933496)) (node (node (lf 10268893333) (lf 92369446043676) (lf 10268893333) (lf 10268893333)) (node (lf 66524279021593) (lf 14967079004) (lf 66524279021593) (lf 66524279021593)) (node (lf 778327) (lf 13959528528) (lf 778327) (lf 778327)) (lf 3187075)) (node (node (lf 1319063) (lf 9298239969427482083368) (lf 1319063) (lf 1319063)) (node (lf 12027736550504854511622) (lf 765693307761541140) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 136905372803301) (lf 3277107))) (node (node (node (lf 13624500363) (lf 3252619) (lf 13624500363) (lf 13624500363)) (node (lf 127555698237606) (lf 1736788) (lf 127555698237606) (lf 127555698237606)) (node (lf 120410953392339) (lf 114360350015526) (lf 120410953392339) (lf 120410953392339)) (lf 13724918087124272316500)) (node (node (lf 12013756563) (lf 113259361976336) (lf 12013756563) (lf 12013756563)) (node (lf 26941189333009) (lf 8855446081551400173658) (lf 26941189333009) (lf 26941189333009)) (node (lf 138003542139035) (lf 120953527566384) (lf 138003542139035) (lf 138003542139035)) (lf 16846250171)) (node (node (lf 10537361547) (lf 117658213859356) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550665754) (lf 738667307924226060) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1013431976714698912) (lf 9003056057440805912656) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3457297)) (node (node (lf 6509830161) (lf 7822239236948668891180) (lf 6509830161) (lf 6509830161)) (node (lf 120410416439435) (lf 990873289130475540) (lf 120410416439435) (lf 120410416439435)) (lf 16846250187) (lf 3162439)))) (node (node (node (node (lf 80273610948740) (lf 3277139) (lf 80273610948740) (lf 80273610948740)) (node (lf 125355869667493) (lf 8855446056262632734764) (lf 125355869667493) (lf 125355869667493)) (node (lf 44535523139655) (lf 891802890870849572) (lf 44535523139655) (lf 44535523139655)) (lf 16040943823)) (node (node (lf 774704907479523466) (lf 6346364587667236257808) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941055131661) (lf 138553095848026) (lf 26941055131661) (lf 26941055131661)) (node (lf 16443416787) (lf 97867943788586) (lf 16443416787) (lf 16443416787)) (lf 7986667575)) (node (node (lf 702645114753925252) (lf 8855211858086892765208) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 133603213598867) (lf 1004423673115541524) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332555767837) (lf 134152767569976) (lf 53332555767837) (lf 53332555767837)) (lf 139104999932092)) (node (node (lf 86322065875085) (lf 95668786282536) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860061) (lf 1044912086343614476) (lf 68723570860061) (lf 68723570860061)) (lf 16443580645) (lf 3178789))) (node (node (node (lf 11208351879) (lf 3408225) (lf 11208351879) (lf 11208351879)) (node (lf 127005875298439) (lf 117659421818926) (lf 127005875298439) (lf 127005875298439)) (node (lf 1712209) (lf 846766897147379748) (lf 1712209) (lf 1712209)) (lf 111225898279995991998988336)) (node (node (lf 13892968591) (lf 7822176171160722800656) (lf 13892968591) (lf 13892968591)) (node (lf 59926403915789) (lf 138552693194836) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430036119) (lf 1098971775352274986) (lf 14430036119) (lf 14430036119)) (lf 13872528070710259417144)) (node (node (lf 12282159251) (lf 117657945423896) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 14966784056) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890928797) (lf 115462009143366) (lf 123709890928797) (lf 123709890928797)) (lf 2056415)) (node (node (lf 8117288054694580748428) (lf 102265856147496) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685090977) (lf 1044912086612508684) (lf 12685090977) (lf 12685090977)) (lf 15503777959) (lf 3326251))) (node (node (node (lf 2885787659) (lf 3342701) (lf 2885787659) (lf 2885787659)) (node (lf 3825541157) (lf 123157516910646) (lf 3825541157) (lf 3825541157)) (node (lf 123159329751184) (lf 1044925280752042020) (lf 123159329751184) (lf 123159329751184)) (lf 16443662515)) (node (node (lf 1543675923) (lf 8855220860888101011472) (lf 1543675923) (lf 1543675923)) (node (lf 91277957943849737030778894) (lf 8855446074954330406990) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1117015867253227672) (lf 14093533232) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 8389615707)) (node (node (lf 12416393365) (lf 94568469331996) (lf 12416393365) (lf 12416393365)) (node (lf 16711622839) (lf 884831) (lf 16711622839) (lf 16711622839)) (node (lf 1827031) (lf 134154512400466) (lf 1827031) (lf 1827031)) (lf 3285391)) (node (node (lf 1269903) (lf 8855220876281263800364) (lf 1269903) (lf 1269903)) (node (lf 117661570228358) (lf 81371108605972) (lf 117661570228358) (lf 117661570228358)) (lf 1117024664621465828) (lf 3408183))) (node (node (node (lf 15944059559941) (lf 3449251) (lf 15944059559941) (lf 15944059559941)) (node (lf 10994736874783114616842) (lf 1966192) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 120410819158163) (lf 11140956198) (lf 120410819158163) (lf 120410819158163)) (lf 139104664576213)) (node (node (lf 1220629) (lf 123154966773776) (lf 1220629) (lf 1220629)) (node (lf 62125695672361) (lf 1004384090159480844) (lf 62125695672361) (lf 62125695672361)) (node (lf 138003407790235) (lf 101167015591986) (lf 138003407790235) (lf 138003407790235)) (lf 68727732084845)) (node (node (lf 14698111123) (lf 138548935098396) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648923) (lf 7674584201973245181964) (lf 103916399648923) (lf 103916399648923)) (lf 942187) (lf 3326229)) (node (node (lf 15100813469) (lf 8855274919476792344620) (lf 15100813469) (lf 15100813469)) (node (lf 128657491845258) (lf 6936723459416915230756) (lf 128657491845258) (lf 128657491845258)) (lf 8389501035) (lf 3293511)))) (node (node (node (node (lf 303109) (lf 3408215) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 100067235512366) (lf 1368103) (lf 1368103)) (node (lf 131405666967755) (lf 1044925280483147812) (lf 131405666967755) (lf 131405666967755)) (lf 16040714415)) (node (node (lf 1140973575) (lf 6198808649475800924176) (lf 1140973575) (lf 1140973575)) (node (lf 59926403964965) (lf 7600896327959819272246) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443482325) (lf 8560136020396645777450) (lf 16443482325) (lf 16443482325)) (lf 16712130743)) (node (node (lf 954848892909928580) (lf 102264782405656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 133053390676114) (lf 11140849702) (lf 133053390676114) (lf 133053390676114)) (node (lf 8389369941) (lf 990893080339775544) (lf 8389369941) (lf 8389369941)) (lf 1056879)) (node (node (lf 121506572230797) (lf 102265856147496) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107357) (lf 103363488743436) (lf 12685107357) (lf 12685107357)) (lf 1892455) (lf 3309861))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981128999046) (lf 136351119769646) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 62128917192783) (lf 115459727441956) (lf 62128917192783) (lf 62128917192783)) (lf 132507124957392)) (node (node (lf 3288473613) (lf 6420241635954756255760) (lf 3288473613) (lf 3288473613)) (node (lf 103915460059277) (lf 138552827412566) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101255893) (lf 12348489776) (lf 15101255893) (lf 15101255893)) (lf 136905775554745)) (node (node (lf 14429905047) (lf 136349643374616) (lf 14429905047) (lf 14429905047)) (node (lf 1107986675685277862) (lf 14966898758) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1008927827197329564) (lf 114362765934666) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 137455464202462)) (node (node (lf 8117414157133615890572) (lf 119858042454056) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1540256) (lf 738671705970737172) (lf 1540256) (lf 1540256)) (lf 66528037642341) (lf 3522863))) (node (node (node (lf 9597722763) (lf 3457393) (lf 9597722763) (lf 9597722763)) (node (lf 7046897705) (lf 113262180548666) (lf 7046897705) (lf 7046897705)) (node (lf 131956429430928) (lf 891803990382477350) (lf 131956429430928) (lf 131956429430928)) (lf 16846315699)) (node (node (lf 3422773267) (lf 113259361976336) (lf 3422773267) (lf 3422773267)) (node (lf 131403384938639) (lf 8265123246295321624660) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794139) (lf 16375513136) (lf 1794139) (lf 1794139)) (lf 8255135803)) (node (node (lf 1946378259) (lf 95667980976156) (lf 1946378259) (lf 1946378259)) (node (lf 12416524441) (lf 122609103372362) (lf 12416524441) (lf 12416524441)) (node (lf 12986944728738600452128) (lf 15570141288) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3227913)) (node (node (lf 1826959) (lf 1409068) (lf 1826959) (lf 1826959)) (node (lf 1663051) (lf 108861583835156) (lf 1663051) (lf 1663051)) (lf 1117024664621465768) (lf 3277113))) (node (node (node (lf 3020136461) (lf 3375485) (lf 3020136461) (lf 3020136461)) (node (lf 129204361732267) (lf 117661569302606) (lf 129204361732267) (lf 129204361732267)) (node (lf 133605361344659) (lf 9002947947960004640806) (lf 133605361344659) (lf 133605361344659)) (lf 139104664461525)) (node (node (lf 10182728842672787832836) (lf 8265096187314162008080) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11216124826914795126824) (lf 1004406080392364044) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9224371956933029609626) (lf 115460666966066) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 68726792364093)) (node (node (lf 8043618171440365453450) (lf 8043708243428550230044) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001394393243) (lf 9002749775282748817420) (lf 138001394393243) (lf 138001394393243)) (lf 1990885) (lf 3490073)) (node (node (lf 1319057) (lf 123156845821996) (lf 1319057) (lf 1319057)) (node (lf 5436432397) (lf 747687705345048612) (lf 5436432397) (lf 5436432397)) (lf 7584194605) (lf 3375437))))))
set_option maxRecDepth 524288 in
private def p30532 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d563aa80088ea31d44004474d8e9a00221b9c3b106e50db61d8836c86df0ec41b7437187620dc2271c54d09c512ae2a784aa895b153c256441b8aa2106a778c54b0ac115762a5855c8abf152c2af4dcb8aaa372a71bc5b71c6d39560f78e549ceb17a473a4e3b8cc238ea6f7c5931bdd365e2998d969b5716646d54daf805636ba21ac559086913e62aa84f888631564218442f8ab210ba219c559086512f62ab84bc8a03155428044fd8aaa13f227dc55509f513fe2aa84fe8adf154c2b74eef8b36390a72cc1f51cb13bb62cb86829dd7036c188877102093ba6068803704793b9e0a58ee590721df643b877c9dc708e411f85b105c93b8630a82e48f1f1e3c0e54edf8b2e176476ec5830d05208e3ed883f10451f6643b87d89db700dc0f04ed98c2a190276bc1f901a13b5611c823b001615ec10d4c7198e231e2769c1fb077d3b463ba886a85bf1cfc16f81e09d9f00fc2db83dc9d9b02cc057801697ab2f546648185172931c66388491178d3b2e0558dce9d93058c0c84ec78922354a762c17b014e0782761c7490a2e3ac4760c1e9108206443c5c7ed0f153afe0b486df08c6138a75ec1f902b53aee61f8bc1091e31022b2c54b0ac93ae62ab855309a53ade2d685dc9d6b184430785869d6720e443ac87710e93ac62a581e90a2e1582757c5ad0bb13ab639987129d57198407984849d5317cc2c34ea7839a07540ad4ea58bce015c2bc827710961ede3f587b69d47074c0ee815a9d4303a42434e9f8aae154c26b4e9d8aaa155c2404e9b8b6a16c439f4e9983e2056a5b7c2af05722dba74bc6e70715171e2d080330b8e013c74ac84f0ec720cc3b14e938b560f623fdc5ad04751ee63fd87b89d231b9c1c64e8f8be601bc1464e8d83ea0ee25c3c59b04392e0e5c18b89170e0a645d14b899aea0a545c44b8397062e341518b9899430ab46504e8b85c63a2630e86190b0d3a1e02b82789d032eac7408bac9d0b0984741c34104813a062008ba49cff00ac08b4e7d8e861c1273dcc5d04a2336a73cc6530cae0e3a73bc4031ab539d602e82789ce70b047344e718b361a0a737c0dd004a12446f18e6d9bb2040a3bac8330ee939ae0148214902f165440b881110b221ec3ce886504160d3c3374e6980520872733c7111ccb127c34247778fd61dda731c5810b061bca730c57d0afe1bca6cac5b71b29397e10183bc9cbb080c1df4e5b8c160ed417980a105a539661d683be9caf182c2fe86369cab152c3a584490ac5394e0ff83be9b6b02340438db5006e005a728c591003e37d2727c7ad0f2d1dc63e587709c9b389c39f4e4b8402388a724c6c30e7d391e02e82768f9721ec3e54e458bfe17ec50c4e438056086a720ce410b2a164c6b14e41988a16446234e3f84a6092c5fc4e3d982a091c62e4e3b81e61222194c3b3065108662cc82189c7300e405b83dc9c6f0cbc6ca4e358b320af4719c029043138c603283f29c5f155c6cf801702da0782716c88d0f7138ae2a58563031e38a641b878591061e12713c6e30dc2161a712c1ff1c4702ac068409b8bd6188204bc097001a026a710c06507e9387e1ab83c09c33353c70c8d3e9c3b17bc1f886e90b0d386e2cb86c90bb1034e0ff80d29c3310145d34e178c16088416a4e1580ca0fda709cd4f081a2e9a41ec83f107938460ff80d09c1f0eac38a4e0d8dde382e307873e9c131554378873e9c0f080c1e04e058cc203cc18e4e03815606fe0ff80ca837b06f40e681be9c03163c1054dff8b4a00d41e64dfd841237ee0268df98f321d7643e875c9bef18543214df5856a08326f9c259041137c637c84930ce137be01182b7041937b61bd81e09bd7369c429485590de21526f4c6fb0ce11d5e3ab88690ce1379e354813f0681379624880dd0209378e2ca820c9bc307a40e585610f1a223441a4ddf8c96377606e846a9bb704146ecc79d0ee721643b94dd78d761cfa3bfc77f107e21e26eac4a30235374e30986429ba307440e782e70e720d0a6e7c61505cd373635b87d5111a21c26e5c6e509f904862cc821682370484007811a9b93018c0484dc78bae3716360873e9b8716b41328dc1866a36fe01d823e9b7b17cc03783f49b77039407181e09b5f098410a47a39b5e1e8a6dcc61f05cd36de2ac861f086936d60cb81a3010e07840718093002e065c0d18d789b67367c0f04db18f561fde41987f68ff7223442d47ef90f61fea3a7c74f0fdd36be43d884c8f5b21ec3d64ca3826a07823f8c5e70bca328a3e7c757102d1f363ab87ce8ea71d4c3f847a58f4a21f43e64dad90fa1e926d5c597188d36a63d2887d0f5d369e43d87a29a8b16646a247b190de1ec26d2c0e90932047a6d1c83b0edf21843b74da183e602240db4d9f827204f400b4d9d827604dc00b4d9b8aaa02b4054801708ee13f427d85ef07e93666098812f002d365e372817309f9365601f823e9b270e7c6c8c1f5077d1a2e073831c8d0b1a2c2bf86849b1f36345c182b71929363615582a905262e22601cb6f18420a946014c2398b2308c1588b7e99430ac414b8ca09a4318c43178d209b17039c6c4c6570639361e0b7817307ed361668684051a29360e0e881d7037536062c18315048135fe21d8d7d9586111447c443b888610ec5544d7b806e35e601d81e09aef009c08f4d7585720abc1518b829ae70a8c15782b51805) (ReplayFast.packedGroup 6 0x94c6624fbb84ba09646084fb9907220ec43a885f0d6e1ca431947dd8aca3ed43ee88409f57125c25e4e458016026250bcfab1c8a285a7dbc1e902ca1424787cf0f1de13ed61a681290d2a0caa7d9cfb3056e0ac460f4fb3972e0aac5bd4fb19f622e2c1558b709f630adc1588c109f5f2e741548c2c9f5b315c67982a9176d3eae722860115e93ea609f84bc9e2f1b5c78b4fa78d261aca078ce8110c2350a076c0f101da07827d2c46f09b5261e28c851b0a0a261a7d1c5190a36144c4c14fa18016004404c4f9f86a6381a7cec17103c13e6e296856e9f3305c41c64f978c3e02dc2194f87825a3e1a7cac28b00ce018c0674f67874e3d9a78fc6df1e3d23be21c844511dd368e0b88e968e4b195c34345e18a4a17ec3a181e908863d5c3928f168bbf177c2bd85e0818b368c062410b8216044c00b476f8ede031273bc54b025639dc2b2418d82c60ec40f38f95017e06327cac783017a1d6219ec33d02ee0c627c9c031044d3e2630f8f88867b381419e831a9f2317c414647878dae1c1a0cac78703291e263c48190867b197c27e4137826e0cf27c7c419100f201c41d4f8d8a2a07b4779cef11de61c127c5c489094d3c5e3a28f1684670b9c115823306c93e2605b82e69f0f1a5c1944f858026045a3bdc77b0319202e3c0880a9f070d4c1e04f819112064a3c4c7890fc91eee3f187ba9e43058c36c8f2103253bd60ab811a9bc717f417c84490e8a395477a872590761c946f14f7f91121c127bec02701211fae1b887eb09c9048e1d887e10eb20dbc091830906811fae3f587e482cf059c1b74f23873a3c8a7bdc27b1df702dc77d4f7980121ed27bbc21f0b7609ba7bacef31de13dce0eb80d09ee305f41c54f6f8b36085a7b6c215042e00342be828a9ed703f40c74f69904e20da791c27b077e07340e88f229c5f207441a856490fb16642ee4127811238ba092c127024a0c443aac7cd0ea91ee6139878d82c61e3231bc60b10fa1ee431b4f5382da05bc00b478d872e3d4a0ddc17303751dbe3b7878c900b209c4024f6782e23a427b2c7330e2d3bbe1318eee9ec71a8439f4f6187c23d7e30684188cb7196c39f4f5d80560872201ccd90806334a7adc5f1051d3d660f38f571e5f0e5c7974f578a3a1d142b14f239e461cd41c64f5582c63d4e36c83709ea31404702838a9947155c6514f4f821e042400b4f4d816e115a77ac74b1dea39527a5c21f04d53d2628d807f1e093d1e17082e70c320a327a2c1631e87064c3c288370abd3c562ab8f149e8307e47968f3f83b6056a79ec6df07c2139279dc08b01a53ce6052841a838b14740e24f378de21402445c1fb06be0f020e2c1e908920be403c8e55111620ec0e2876f01893cd60458085002d3cce28084ff08de151a798c2c101a53cbe0b1851d03d220dc3c2807b03253cb60fc80ca9e57003c18e4f29804e024a792c6eb1e493c9e05480d09e4b05d418b838e9e4709ec17248878bf61d0c29281650dae0f84383888709c91e1e3c3877d02953c8638388898f16222278fc16909c93c7613982c49e370a2c1c74f198e8a14643008f179dea158a78ac6a90e7d3c462d6823c8a7307dc29c856e9e0305cc27f4efd8b6e0f6a443c7eb110d222e0f48f1090b73c0431b42d38db2222c305827510b638b43f08efd05a51c7e0be86f109fd18ee07e81908c6b18ec38f86349e2702ac1724f119caa3c3e71481929e1b02ac7704f0b8b2e1772784c16303253c1e03280989e0b064c71485629e071b9427f477b8f0a1dea780c8630ac93bfe0a781e09dfb07141b84863907a218a77dc61f05c93be62d585dc9def0b047354ef58e0e3bce43488369d8b094460f4ebf8b32086a742c845106939de3ac88349caf07d41e04e4780121e4271fc1fb078138f60e588489c5721642bc4e178c261912709c7451c1714747784df1972e33cc1528c929bc7217c31b4de18c2a0b8a3f3c7e7108136d60798661063d366e38285910e0d2e260138db496df029c6cd48959d0a08f2449c54b1bc122460f48e2a911f0ab45c4488d9c7e38f22b0c7490ac1222e3a18e56910716446f848818b2a37a243ec2f11c2d21ee7098d4c90ef1554762486f8a9a3afa430c4051ced20fe3718e0a90670ad45b748298bd2391a3f6c0251bc50b4e1da82d28ac7152c2b1432b87660caa16ac3b505a90cb61d9832c864f0ecc19342d7876a0b5a272c54d09c910662a884188f031fb43c047e78fda1f9a3eec7ed0fb91efe3f687be839720fc0e54789907e1e22404c83f10111fae41f882882d71fac0b547e98fd61fa23e4c7eb0f911e863f587a08fa71fac3e9400990660022417c833105d1db6419876c903320cc40c485f90c2217a403c861100d208643b882090d3220c44048279106209a400c88310011f8e44187e2908b22344224759911a1d62412c88d10492076446881c9007223440147e1911a1f823eac88d0fa9216642c88688fbf21643ef482d90de20b2407c86f101d1ff643787fc8f8b21bc3e2476990de1da2406c87d10191f0e43e87c28f2b21ec3ca474d90f61d32408c87b10211cc644a87309097223c398484991261cc2423c8910e61211644587308af3211c2bc4843908a15e23cac8430af11e4e42585788f2321242bc41cb8f26072a3c6c79103951e063ca81ca8eb31e340e5416b8f0205aa004c7590011)) (q (ReplayFast.packedGroup 6 0x1b3c26b4851803e163c81682ab10a21e842a04b0b8286136a584c0e7023d2c1e2ab855921e52bfe6ec8af695fb0dd47714afb84b2082a57ccff904152bde012810295eb369c3ad4af380c60a2a523c0311fb1290e58c849d15ee15542ac8a4307fa43ac5894a439c622c42345c4a5161d13860d785530aaa128429f44a589c212940d785530aaa1a2c29f4a1783be074c068468b89421382252c4e1093a2bdc25084a5218e1a2c0d88ef48d171cdc2a985550e2a14f2252c1d30949138639b8b1709c2432c38b44e1962e127427090c7142e42fc39e873703be076416081ad1ce63bdc6d782e7075e15f42bf888b06a639fc34580151e35285e5a9873d03be154c2aa8b0716121be437f8b0b15fe166c86282bb20520b9457d864115fa2be4167862b1486141c5234a15863a0e3a270cb17093a2d4c39e81d30c82138450b8af3142a29145834af383a61554579862b1612291616083be942b285c50a862b16b128562a98a14942f15542ac8afd165e2cb42008e311655138639e864109c2431a50ac50515e913866d78f5d0afa15fc8608b4f03be1cf417385530aaa15641f8908b142a13842828a1689c32d7c2708b60942b285457982ed1489422e5958401165d2c5e58b8b19093a2bdc2aa85591c621004588478b892e42ea24ecb0f16a62d6487b849d21f11cc63c58730893b12742c590d90aa615542ac8b2521ea2d2c02b82a50bce1284845840b0eca214c5a3853d0a7e1bd40c0801b0c0643c4040508b8bce1eb43ca908b0c9e192c1b38b3321de2d7287cc40d169d43de5ac8405168542e60738116894b12941df4df38b4600c412882248a83163c6f944a58362154c2aa84a50a81127624e90b8a1c3055c870480b90161062700c2591c0143d62ab85590b461684879cb211d9e2cfa860c5570aaa4302878c0bb0c46116a877c65701ce0c7a876c5550ab238c2768c64b1da23792875c73d0aa615643208454a1d307b43a48ef121cf3acc35b50e58ce2434e0c090d2a1c7193433850e189423a7a86fc2c121994376008889492b7062c4ad50db8df627aa86cc5550ab2435e03785f307f115063888540a1ab195c18f50d38dea150a868c49f0e29433e43a86b6a19b166c7344e3b8aae155471d50cb8e6e1c4c1d590c4a193040c768ced10ce1431e0e983c0a18b00ac5c346398c72158a431ceb30ab918e64318638a1870b3c11250c181d2122285fc1d3077d42e62ab8555217142f60738e7ea177195474e50b981d2120a201c403171d42de0fd836307813bf601f8efc8a2b152c28a866b0ac23acc359477181b619340818771062540b612e902c9b030cbc6c0831ca16b176c2ee86131c9142ce2d69088a1630adc3f650af9bb637ba856c1851bc942ae3528586a1530a2c853c581047942962f983f6a147050c26b50a18ace115284fc62308bd4276848873ea137056484cc15103c1425e29e81730a8d42560b98500a1271bd4336509189ba1a7426a508f82861372815c259205542361ba831e8797168401983caa117179c1528e86a1130cbc11f50878dce1c52842c32f0639420e2fd8ab2a103206c40887a110ca1fb43008670a0fb040c3378469028641f283fc81b0eee040a83ec4a90d5a136283dc5670a7941e67368deea0ef1aa47d450758afa15ec20e83d920e700441fa5071802a0262750c4e71d4141be43886b6a0db005404a506b8d96399a834c0e10c9e11aa833d023109141960038312a0c71b2c34350618d961a1282fc3130fa61e4a82ec4a11de9416e2be85850d0141660088094a0af003c00a8092a0ab00c40a480489bd312443258de8a0a70b3c17f5051856e0822827c04d209b3a542e248fd8b42171220bc41711f9412e32a8484a093037408150478c86175a822c6c70bad410e05d8092a0831d8c0a18048a07f050c08e407580ea1d3281ec0e10e991dfe3bf814a809f00cc027503b8b0a1a0a81cc0330292013a81bc31b0632160c0098240a06b018c14750338ace117a818c581048140be2f9806f051d40b631585c4a057007c700502984c2390a813c5e31c4140966fc8208a047154405281caa04320643cf48ef91de2aa421e88f6a03f16dc01f8240a03b0044049501b883a36f21e3c5a1078d40662738e14a02f159c26a50158caa1a02809c56709b9404642a86028f7f1efc398500f88a20342806c1031da219ba805c657063540262cb8686a00f06bc6bb500580c60a1a1e6c5a100660f32801c025020637641055001895e3ffe2d583da9ffb193c07084689ff703a408e4ff990b21e727fbc57f001e086a7fac59b04353fce1d886d910893fc64b48a7b072e297223ec58307b211f425e4fef8baa190232dc65f0cb53fb636c87069fd7159c22b4fe9804a081a7f3c07b03ce064a7f2c20108a615ba7f1c6770cfe3a227f0c2e505ce09fc11685869ebf02947af4fdf8e7219027c7c1ef01463e3c2b24fdd83f60ee27edc01f04ae16547ecc04f1faf37e41054fd582fa1bc427e4ef38e8a3bca7e9c0a70152005a7e8c1630db20dba7e7c2030add3f3635383449ad314141f084391ad13f2e1d483be86571a5c096832a9f9307fc7e3c36107813f166c98f469eab0e6413a8f5493ef0e641cb89f69f8714740c94fc182561a4c2554fbf83ca3ef62928cc49f7733cc1298c569e43095c60f4cc5872e3c82615cfbb1856) (ReplayFast.packedGroup 6 0xabc5dc8991077e07ec0ff8917008e23325dcc2af0e6a256437d83bf1b2207340ff809716fe02fc45688c504960e3445e8c00976f27645db90ff077e36440ff8096976f27a43178c33174339741df81ff08bd2566729895893b31cd438a857f0afa16645db89d905620abc14c8ba11e56327a4ecc7350e2a276486d8bb89a6b3acc2b24bb98b320efc6c881ff012e443c5dc49d9976e084c1308599077e07440ff89e90c5e34c42fd88d105e602fc4ec8ba105c215f48868dae976f16645db82b1055e39ac5d04c85849632125dbc9e9077e07fc2fd8959932a0bec468489f8732256444f83ba92b3165c2cd8c56913f0e6469a857f0afa227c4ac8bb7052a43fc6068f2b80c636bc39a83bf1b220d4c0e681ff01223cac1c54bb7873234d439a8715113e25642bf8bb697ef02ac1704bb78e6a0efc6c88353039a07fc889838d07160c740078dc9221e2df24acc7350e2a16641098959055a0a545db8cb5077e36440ff8dc892b3166410983bf1b2207fc4ac8dc9221e2eda4acc1cd0e6a0e345fb489f8e6a1c541cc8d35113e0e6469a895918ae320e36685de92b31cd438a8599131625641258c8292b325644c54d359a6a166461b439987320eea4e7c2db0c410e662dd857d139e0e6488482af05323e6487f911718093e661cc89cf22120abc158857d0e6a084c88e8f99221a2e7a7ccc2af05622e7c7cc8063012a0264145911f815607cc068511d85320abc158857d193a36bc5cf511b987610145ba4399939e16ec2be89df0732166c61b90ff052a303488bc06305160b6c135439993be273c2dd87350e2a16741099117073244346959119855a2eb21cccd2b073218c46a751178afa34ac1568295195236bc5d6511580c60252889cbf7186d44460e681d7019544362bf857d0e6a1cf47cc80630516026404a82dd02e20324886510f817e2302886c38b1f3a0cc4075831c9f330e347cc817901312fde4f589dd072e36444a949cf939e4434315910f049a27a4157829917ee22f4602510f93220abc617510d939e3112885c0311be62bd657a804ca1fb07cc0da49cfa1fa18ac39a859b0e2a442412e8601139d442631589e8a20f107c71050fd8e6a166c38a90fd1a56227e44f82f70731227e1cc8d91113d43f612e898a92b343f44ac51058c9a036c18950fd8afe15f439a88bd21fa0e3419780ef06390e6654e83991b2225d287fd0ff055e0ab45be50ff96e60ac461b48bd8afa15ec87f489f85f20efc0ff88bd0732227a881c02b042944060f980ca9657036c59550ff85b608f4008828aa1fb1cd41c4838b05b643ee035828a94370b6c1444959877e36444ac82fb03fe231645088c5072e23424fbc2f1140125664ac89f714352dbe0eb8b6e9fb3007c7ec4ed189223b42857c023215d41e601190789fc33a247f050558e6a190a73bc1ed1ced08ce05982329d4b0a94752502d8bd60fda7e1c24f20a914563a085149f67162c8164f178a0e3c5a7c7c4411f1d3eb67d98fac9f1b07a47e143958e8a3e32169c39505a53a760f48e9c818b07bc0624b2f8a122cba828c02320a143e6012820aa15b00848565023876a408a7b0c0a51ec13cf60b48f3c838b0e640e245618a96158287bc2a521ed3c8609d8f209d3f1aa474f4541803e15027e8c3971fa13e6e0fb8f9a9eaf07a47ab44a581ee12926cbc5551b2d43de02b85e704ed43ce27383f6a1e33d1c143411f9b76047a875c5a70b521cfa7e5c1f51f95436634a8328a19709a42cc826ea183018c02f82e4900f158c403841aa17f005400780c90352024a85dc17309f9428e39c87350cc63ad2845c03d07ad11f6009813908f9418e2f583f8a07316bc1ec502980720782790c22f0685097e12d825f1e41409606d85c69fef168c1124d399a7634f437c8d389fb3091c81280489f533a6c11f81311db53c6e32d831e9d47156405681e09d3f125c7d44e9d8a123bc2691cd270802348a727c5f300de14cc1fb4e2f8756394a6edc6170b0d031617980a10892031472a4dd980da13b41fb4daf80c60a325b0c7350e252cbe0b28b2e96bf07a40c84b2f83d2064a596c7491f4d2cae326831096331d240f68e2f1f8121460d680630f170afc7be43e787ce2d6239dc6570d05171e0128ddb04150f9e1f38b1d21ea214459443e78b761a2c1f3873b0f162c845838b4b01ba00742e38b37029240e43b087730205171e34586cb162e098401485c7160603dc0e981d9167606d40c2894e8e77097459445c78b8e1cf40ef81dd0e76166c58b821700160aec1d582e51ce2160c44a45c78cae0cbc18e831b0026171a58bc59b04c2086a588c7491f6d2bf6006821c95f71fb472788288b8f0cbc0ef8afc87cf122c1f38b11004a163c58385530aae096457d879f0b8e1d8c36590a3009d0f9e588802509162c1c87a85570aaa15645ae84911696120c74e80d5002a19242c283f91686163c0198afb0f2e1d3c3a6879507ce0f2a588c5bb162e2c6458e8b110916155c2aa8b21169609842418ff71d392c4624580f716212c6658b848b21762d2a58bc48b01ee2c1c0e981d90b76123c2488b1d16422d745a7859b0b8e1b2c1308b131cce086c2c18b3b001600a411e8b03036a3b6453c8185129617044ba45c78b8e162c5ac4b138b36418a2e3c01d01ee3a8c59b8e9f04be052435685c69623154c2ab873b1d46))) (q (q (ReplayFast.packedGroup 6 0x27c6135857d0af618840ff89f1077d3a0e34a834d0d6d38e628f87089b9b03bc0f04d859b0a2e6a37bc6f7108937067d284dc9a432dec17c49e98b4a0f3a4adc17d02ea121a17cc213186a0be44ad8d210c3e45244f44d21842630d417c895b1a420aac154916508b22ec26b4c13f0685326664c82089a43084c61a82f913d3256c4f44c998f361f1417f495ba29a256a555ce590d09256e89584590b12090c00f82090f361f144ad912b15552e9e2509120955718bc121857d0af6188416682fd017e2e9a4adc2430b12007c104879b0f8a256c89582430afa15ec555862092b732644ad8bb09933030c4634aab859a02fc17e42f9986a084c2be82f919320a4c15591490c3e116430f8aab11f2025c6c9843d1b5e32c264cc9e905f30be415580971cb2448a17cc2430afe15f42c48d2105260be404b81811b22364c72c81f5036606b46d783c1179e32cc1a9831b1932036c475851f0b8d18c613582db196218c465a4d2192b6025c6c881f5036606742be87350ade44ac71084ff13ca279c6b489e09a3740443cd432b9b9a0caa68cc0ef22b1326e065914701a530d61098253134123360ff83bf0106067446649898d9a2622616c1651f021e1a466c1ff16f602ac4668fc4973b00941044b858a961cc47c649d7838606424c8c2a705560aa45d1490982c20022466c7350e7a1ce46e082de917b22f446688bd05ee44a245ec8bd1359235e3ec90d8919b455c4f448bda2ce263245dc0330b4a0892456c8af115a264446682ef13ad22e67678e3905c122761ec80b305c117168b7803f0c3e40e21ccc4dd09b6125425e42138426277c1cc857d0af61ce469083c116f6073c0fd85c5219622742cc8b7d05b6286c145837500223a0a44ed0cb0e7209c42cd86cf113a2e1445c8d1b0452452245cc2f905da22d411488d2916b29e444c834d11b122762be857b0e720b6c5ce8a1a8b8b2dec70388af0c3e17142cc8c2d04b6227445d845d2285227612d82f9117222d421f845d16ed17165bd88af059a162444e8b7d1f5a30b412d88bd11ae37cc2d18da7109a17143158c44913b2dec457861f1c0e166c22d873916f60f040fd86cf113a3464885489da2d230d445d8909069e22725cec37521ba0a2a5c2cb85173a0a5c64d4c2d9f6230b25c2c2b105322e12690c21307822dec86d4d1b94f229641a6892c9a33348468d862b1a312df68b08b7ca2f7180478b48bf80c222fa8bcc065012945de6da834496d705bc0bc83ae91af2ffc1588b6a915f235c17c82ed05ee22ba5bbcc5105622dda8baca2305da29da8b9d13f147b270c1748a3ca27f0bb417b899893e30d4c89f89f0a2e305f41c74ac98c022b22600cc011889084e1098a76a2df00fc11e42138426277c8b6c5ff188945ae8b189de96fb303414b8b7ca2d30bdc8b3c2f911654476057911c8f47168c6f987a30b89459606188f8a2c7453453b516185620a645b6515fa29a442a604cc51053230225dbc735176d457634a8514a24f075c89382e0933705f40b983ae91af266c45d82e911ad266e17582f51335456e01e84b707b545661bb831ea2af0bd447c51558106454e6cf84da8427084c53b514991d20bac517510b91f230d617a89c292b3007488542138732277c8a4821304c215f42bd83b7229a27c48a98c3512b1454e1768a231d0a454630f8454a29f29d44b48b1114e5453617c88dc986b113c61a514b88aa03428a4c2f705f239ac1db89f11165451e10084549c7b1a540948e3ca28b370c0f05143818602fc5bb51418e9207b42b2513f8482002c01d91311d453ea639a873d1f5244e411f513d835a025a45fc19d012122b645682f105f622fa462c027118944ee4c582f113a13a162be857b1d0944e600591309b5336a411251378f561fdc6ff495b92b6187c22c49898d961672456c8ad05e62622896d1370c5e44b289bcc570c62314289ac5670e2544ce211803f07b144c6030819d013144be25f83d4a25b18ac627512b8c3e256a894c2fb118d30d6100857d0af6392c61a512786f601ac7a3512586f60a324acc9590c41448e2fd89eaa24306c408d48a183d2228288ec06305c1445e2308b18a2273b9c2b2510d87420c7a884c3c121b707d404b50cf835a046a7ccc73d035a3cae6dd811693e327c474ac1db01953a167128c3581a202b43104bb99d2a01325dbc5350e252dfe265845c96f707fc1e04a1d8dbe3a124adc9d105e623024accbf71b5e018c1cf8098918b06b408b8015012106560f28194913f06cc04b462d81da12221ccc399113e18b41dd48a1a1ce1592316c62d0b2e166c61a82af13d218b42cd8597186a0abc46288a106c20d7c1df8d9103fe025c5bd89591cca19fc08d8bc3030a254a4accc350e6a1c5c4ad8c54928f107c6de48a18c5a23142cb859b186a0abc4ac867f1ca60efc6c881fb012e046c5bd8bc3030a251c17d88a093e315f42bd911101963a8c0558620918b165c2cd8c350dea1bfc62a88c506c239924ecc49f09b9245e3b487a6918b166c2cb8c350dea0abc1df8d91039a07fc04b8b7b186a1cd405f88ad118a092c1c688bd17f918b65db82af14021cd438a89d9176e245c15783470c5e18b41b08e5d077e36441a981e303fe2dfc50e8a1913e22ee42b24b7f855e1bec04b910f16fd327e34a86b6980331042008c3a977320e434a90ce922f) (ReplayFast.packedGroup 6 0x3428d2c0fd0efd1df60f6854b0d2a04a41d987470a3a3bc441c88350efa1f647f98845029643647da86d301f200741898031009a1d8c3e851a3804e045a8cfc5ed15e5275e0f28ef1107220dc3be878513ae052a8cec8271095466e7e981e0a3330f6483b51958b4e175a8bbc35316f5376e30d8ddaa2cf15947b08838a2173e9420d50998e8219ac3594fe38e7a36ec08c4fa984063f1a7bbc47521752ede7f18bb69ec321d425586651f4d3b9e23a866299631994331495992b2327a611ce6901a530263308586965f0d4c7c18a3f845237424facc351eee327a255c697025a1cd439c88210fb212aa4f0c25d0d6d26c60f680fd1dce3ac240ec81d20dd233623884dc895b3ea48939098878b07b48b2883910421df4349812b095a052c1e2801d00991c768858912895712ac7c384610612198a35cc8cd1c051ad635c871d0d69255638886849267096c61548a199623022431c74510c50ca60b981b6840b277c102861523360ca4439c88b1341218e28c855c9017218c64f45158e922282194c95510161454194893b12aa1cd4405867f0e2a1c4c29d852f0a060e4410289e10652184c4998929121607a44d8480b92aa081443986130c2a15fc2bd873513ea114c10086470b2e173c2e88715101613624fac20510e62784194861512320ba44878fc909b9278619489129363157c41b807f0f0a2cba391c06705150ca643982050e46114c8ca820510e61c8c2298fe503fe394c30986150afe15ec19485350c8e13642e8880b9dd245da194c20510e60ca48b3872308a6191c2e891988e47081439191950e4608144398e5303fe184c30a857f0af6255432385d11dd245dc26d4723a2ce21cc5bd82051ca60ca430987350c0a10dc39189b11f920d5c33e91991cb20e84389852f10161cd48cc87130a06308c4f049b193ea459c2bd857f040a185430988731ca610dc39189551cb20e8439a867f0e2614bc5bd81ff0c0a26c4405c3b51506295c5338a9312e61544052812902c60f8440549f5a2ce081430988731ca610dc39189551cb20e8439a867f0e2614bc0f685030abe20dc3c28835104a27d41c88a79147e259c4b58f3d12e128fe03f8d21162229924fac503147e28244fa8a13100b3cf44028f60947f140c4f0c1ed0abe20d440189e09363136c24a89b093c327847b089e493630d4c09f8a3f20ed25561948a7a929b14040ea84bc8e4721cc21b9167076a2dec1a38e53072207fc39a919d1cb20e8426e8fc906ae19e438985030e460ba44c48e6b019602744d5854b03da157c41a88370f0a25340948759133e058c4a5494d9362253403f8d208e47442c4f381ed228e157c0e18129106e1c8c4aa519d90e6459c19484dd1f92466650282e9138d45de0ff8b7b0e720e841b2813f147e45dc25e4cb1855632c25afc0fd12b922260f68129228d1c8e3c28b5e8e131c8c384419191120642391c2ab0e450ca610289df0c2a0ca42e8919c996332c41498c508e131d0438486b8865321cc1028329232f114c32350dd876a29b45268a7312d215440528129232d3dd607e877a926710e44994329840a0ca44ef91672332308e17489a0981f3dd47f6472398460a645798c0e865324842c482050c2a184c43989df086e394c8cf8fc916f60d4c5bd8347144629d41c8860503da180478c87230da61b5428c81ed0e8a159441c88370fb221a47f68a7914da29340528129186a0ca440391130b4a43728d0c4950a01461626d918509b9467e10286151faf46744ef4a3f8e7a1ce48b783d9068a004c01c8fd6938b27141748a3ea33b26848cdc2e9144546662e88646a32f0f840b2880b83ca202a8cac5cf0c8d464e57991918516019c065518fa262032a8c6c6d52317088c82f5189a26609aa8c3c40b07fa35247108baea30b11bc83b4bfd84ba092c1298bfc9c73166c6b14d8d8e8219ac71c4b7d9b1a2df28b4c2cf1949145633f8bb6872b07b428a866b0e460e52439d16911b91c2643987088eff1dfc359518386ea0a22091c1630db2048a8c0c6951fe545fe3098456a2fb115c323516993be0bac8b3c2050c2a288a8b2c7490ac9458603d89568173005400980b8a2af0d1c1dd51479dce157a8a1c13f068944ee28084950a8d44de1298bc2a25744ac17a82e911a544ae45882eb132d44a609684aa9e8f44747a3512192ea03f4545510b92a603f44f150dd81b6417a4acc95922253b067608562a1b70d5c3674e299c523bc2808d13f22753f5e8ac81e09f4b44dc45d482394e229347e088231f69294e3498a529f3329bc07e8a5d149a058c094877a9f0307cc751489183862242784c253188532d612e8cb49d0b04a486c4751809a1d743a84e2b86124362690c1e907263c2265ac253189d32b63a48c3490e721a44394c3583da1f723bdc1e50ef6052a5dcce2b0ce11e6629584fe8c67222c49042f9a24e0782109cfd70091081610982f9017630d412182050c660b3418287c30f32090c2c4801f041527c601988fd977223f2319d17513bd081661a8d2106c234844ef821305260aac17c80bb186a18cc10289f08c6336ec0a04205848608142bd826b0c620b6c8998cb5195a380600f8033009a1d743cc8e0093e3084c10282f913e230d2319c1ff06a60d1c2dd86331d0921760138f988c6710dc3028a790e8e18cc42e8875193e2932767c88714e5)) (q (ReplayFast.packedGroup 6 0x12ac7588305062a1b4c30786130c22228c23a89df05d245dc4d791771ca60e4430981ed133e268c36c84391e3111d62558eb10da6183c30986111146394c1c88b7b068e277c17482050e6a18146c9895912ee0d9c3a481ed0a960ed41ca896d12d6259405286950252161c32484751de220e441a87d910ea21143ac8fb51d0a327c35986d501be088c2c6905e88eb140c283897102fa11d427e49599b2645dc4a548a393be0bac10287350c0a228c4ac834722560d4c475874903da152c17583b5114a236c46c88df0db21a54094915d014a161c42488e103963ddc0b488e492b30f041dd81f5075d228e1758d9311491b4e4ef82e9076a258c4ba8d93135a45dc54e874903da152c3028a6914b21b6434a8845106a1464778431583021d244ef830505d20ed475884ab040a1cd445181ff16f60efc1a383af13621b4c3078613062a3ad44ac8a8d150e296c052812911262a5c0be84750a0238846de83f515fa2df2449c50902ca224a4acc74903020ebc4ef839103da14747788839106a20dc3ec88030f0a21a44ac89d702ba3e34038911093af1cd48c9838f0612275c7428a4e93af0c247028e8514aa14041ef84391ebd256628e874916220ac43c343158c220d1c3a481ed0e6a1ce41a989af134a147475a8ef1062a20e4759882110ea269c5968cb11f811b4e0c081ff077e0ebc1b3839116f60d1c3a481ed0a960ed43028a9d135a14748bb8ef113ae296441c883501f21a5409487d910ea21143598fb521b21b4c36a86692315228e0c089df05d63ac42558205229225641a388b5077644ac1d788a31d692566309874903da152c4ef82eb040a1814475912b11be147475a80a51de2192441c883510ea1f847aa88db1146236434a918d193d228e39c8353062a0f040e78340860b12ac51683051cb212ac4ae83051d6212ac4518959144b0d3450f49599452184c2558eb1060a228c51580bb16f60d941218a25143e10e44ac4a2b8c22184c3078749040a18147ba824311a6289450f84412376161c0518c35107220d47b0910a945312ac7588a2e91471d240f689df1146394c1c883a1145e184c5128a2102c610e47a448d78a363c12456cbbd05322f12451ca2f0c22184c3078749040a1ce47ba83531e420f041dd81cf07420d0460488d3144a288422080a30762058c8cc8e7714510c162558a2d09563ac44518305145e277c10284dd146207b430886130c1e07fc1df83910e6a28944ae85871eee28ac21c917a860b228c0ff83bf16f63ac42558a2f115a06041c8834701763ac42558205075e0d9412183050f821f2c516836703ca1d245188a1f0a3a3ad40948ef113ae192441c80f90626235a456c1ff077e2dec1a39177115a28b24f0cee9068922b651881e513be26c451387490c22060410287390a3a265c77888ad1d6a20e443a8eb314521a4c4f048a39d6212ac4518347069a0eec1e081f5039e277c1029149143e1ce47c148ada3620eba451ceb10956277c45188ad229228b451888d30e92152c309860512ba364c50f8695144a28848dd8ff3106922b645189df040a22b48a44fa58a3a38a47c648ad945a44ac12188d314621d2430981e50c0a147450f8a251de23ad422080a310723d8461a8fa5100d228e8b588ad13be228c0fa83c1229b0d4c89548a393be081439c914d114545ae4b1818113be081439c912b229b0d4c1e083bb039e3e0e1d791b10681258e8a489de9147228c17a8948915b258c45681f51f053dd689589de93631d244d84eb18956277c1768a22976f17b414449b183da145c76180fd1d6226c4156818f906e070c3c2818e909703f429081948957248453c8615095629da423ca5912ea2a7454587038e8246ca35cc2ab05522da2255d16b13be08148a681ff16f60efc1a38391176e39646c986b9165e1d1c30f860514ea293453d8a5d14da0ecc34a85fd0db23a242a8884b108e21a46c6870314de199425f84ab14e11ae630e86b8976f45340ff83bf07222dec1a3916b13be47248e583a114ea29344b48a5d0252058c5db807f1eea29ba8e5d1c9229a07fc1df839116f60d1c10283af23961d1c30f8a4d14f625a45368e89236629bc44391cd14e546ce0f280fd0cd646ca8e6c52908ea3f528e5d16b14e947268a6917713be0bdc4d051c781fa26928e2c52f08ea0cf433148cd919a12f2715c1291c5545ae8b58e250ab618548a851c3805237228b5c61522d522f630a88bca29b45344ef4fb19c4214024acc1ed22ca20e443a8749025225643ee4ca199422e0a6e8c2db1ba13ebe7d88faea3830b6c1c74fa785560a4c5e74ec39362070c7614f778a623dda58cc1ed22ca20e443a87350e722c646588fa69d8703f476149f5869a27d2885c8032215439e8b2869321cd46fe39c8f211bce04fc81c8c09097946f633a8586a26716bc89951358e6a44d28ddc1ef088215928dcc687236f160c2c28620a31b1acc2c6918ca33b154479e86df2339463634a8129076a1d040f287d50eb221147da90d902be46328dac4530bba191a8d9c1290d2a1dfa8d8c3151d690cfe1a0833f027608f287dc315071243ec1c551af83b60342759c13f08e20d148b7907693eb07b48b28eb313e932c62308cb093eb1d244fa51ad848209a28d5c13509a546a64458912a34f080405691a69b671cf40658089033a020c6d951a7889e) (ReplayFast.packedGroup 6 0x29ec1d987412339287650e84da8ef31844229863d04d64624255803b0ef128a60e791ae943b1ce44668eb493af1d2458c49c5832a034c31e8453111627140df477989ba136c39c8778938b137426d86110c261ce40ed80390ef323343bc8eb504221672423c6211346211a4dec735136714bc38b49b1858e0e2c14749a38e6a1cf4875919512c715f4310495994623ce454344ab8e6a1cf425548e58bd60fd245ec7350e2a127c38b44ad80c2017c0f043159f8a025a0cac315032a22f425642f98e7a0b6c16e82f89147396404b47878e7a2edc3918dec895b065418a8f7486ef03bc1bb8318807300e41ec4475840a085a0cac19508ea07e418a873d0f0e187405584ad01951e1e18a89df22e60c541028611236912b62568b7a88eb1e1c311819508ea0c5480844ad877e0d5425648498bda0a2a3ddc24b17fe0a645f847878f0e065423a89df062a28f23c3c205062a18442ee8615032a277c4e28787026a185472982050c1e07e44ef87392326212425e88a30c8e08141c882170c2a07e44ef8b7d00e2031c651819d0f763ad4588847914e52126308861303f20f6400580110152463c38447878c2a2dec1aa8e53040a085c30781f913be464c3c388491146191c1a3861503f2277c102873d086e2df4063815103c2067475a88930f75228e4e082e91475224e3a481e922cd21264d982e914651eee4a782e912bd1e1e4de82e9146d1b4e03581e089573a6c12044758156454476b438f8b4e16c4137431591160652182c197013106560ca892084eb07347b942238bd638820cac38f13be09d41748eb1135a065472c8222832b0c540ca8223071e0c1425582050e6a14d48ca8713092e081439a871713be45dc1d08bb708ea0874734800d222213f48168e81052e0ac44308cae88eb277c39a873d04d63a6c23a4195832a0c561c786d314f106562558223060a08041df83a1176e2dec1a39177040a0e3c75889df0e6a0654227856723721c4a0cac39104024484611856f16fa140c0388a59025206544ba4223871e277c13a82e91d6226b41c78305095607fc1df91770446364c5db87bb062a0c1425589df040a1cd439e87870a6e46544248b7d04d6031c0ce8e9b1af20902424c21d1cd221223ddc7bb062b0c5453c47bb8956088c6c98bb7060a07fc1df820513be1e1c18289df040a13642b387bb16fa0874424cf5d222236823ddc0c71b651e1e61187870add088e53c830503fe0efc1d78b7b068e45dc102838f0956277c39a82230f76465442485810b0a17b423a8261112521268bb81ff077e081439a873d1092113c31085830b62224c145837b0022005403381e1097e0502449c26b043a39a40079111142921261028c23234e1884423c5b104d51eee1c78eb1108d1e1e0d98b7c8ef33eac26d447596fa09ac7d08240871f29e41c78e5908e91c6e00a811888eb184418282050446114c32385dd060a088c1c78475040a277c2558e5307422edc5bd845318462df40388391068e45dc7cc89688e13184c39e87391d6a367c23e919a8dbb127c24a90a2871f1b741c7830504463f9429b89688dbb0e3c30789df060a12ac10281ff0446114c7ca87090dba25da384cfe508a6394c0d98c2316f91b765bd8e531fca41ac281860f08a60e441a389df040a308c36e86470b761c2236ec66b12d90e3e3078611060a12ac4ef8205062a08042298fe51f2a140c1c791b50a52191c5bd8e5304ce0e445be807114f607944ef874114e61804616438f83020c1411184530c1e08147298fe503fe12ac7ca86110c26277c39a8545075e266c611838f16fa30247d844758a6a3f921cac517228d0dc646e836d85d6288a182c9df04ea0bac46e42758956288a111c9df0c0a0c141da82e9062a1bd472c86d30c260db45bd8e53068e0e441d0839512e62a0c4d58a6703ca1544052917704ea058c52b812920461d643f2877906e2052c38d80fd04450e5618a836d1ca60e845bd83470da639644ef830505d2081436e917712d218143098a5d04ea1d240f6854b0dea0ed439a87391362058c3c38a4d0d2a11d43dd8a811d6a14bc19e83948f7704a43a481ed0a96088a3c3ca510f0e29f236ec74903da267c4a5807f0a3638a4690436d93be0c1417588e70da6184c18a8e590dea277c18282eb095618142a581ed0e920db436e83a1114a22d44d887ba8dbb39644ef82eb114a0eec1a3836d0e9207b42a586130dea277c175860513621b743ddc8df11b6236413a81630f0f04a411146dd877e0734309860f076a1cd41c68e9711be2364145806f1c0a02940948501112623921b6c6131cb2277c17582050c0a1ce436e914d07820eec0e7839106820d0c46f88a511b60c2410f80a504ea058c16b87bb06d91b763078735074243ec75a46d3862a277c1828eb1095608144b18a991ca60e845bd83471cb21bd417483b50e6a181439c854b03da1d244ba89ad14d226c48bb827502c62a2c52c86950252088c5428ddb0cee11d48e28a9488eb152c50e8e9c84471a541da80a520461ef443c884905ae327c35986db0dba088c2c68bb8872b19dc773431594ea0c541828eb109561b4c30786130c22228c5bd8e53068e0e4423a83af12b229ec308860f03da277c10287350c0a0e5453787490a96161c7bb85191de220d441b88690f0e29948c08a548f0f1d24300878692b3)))) (q (q (q (ReplayFast.packedGroup 6 0x6541c78441071215946588dcd0dbb381c72e83530582208a2b2c195071e0e244738e5d0582381c1a984411db50e266f68445032a110458581951de20af439a82c1077e07341c6838f0ab60e247e584410c8e1b74307910704220d4c1a38ded1116184c3088a79017a1592449cf2f14bd159603890570632161c0f787490aca20d4412854b0c0a224c78283b51e42275c797891e93af1d242b288350e6a275c5504f2192ca46044b34aa18ab6152c28e818f028a1d644b181631e66298a449c55b0e6a25dc52d8aa111263ccc5484ef186a606547e58441071e3b6a6f6c389088237b421b86469bdb06542208b0b032a3f2c1c48a790ab611041c787351bda0b0415e8647077e1b740f181cd071a01c47e588a511b623ac1cb8ef09bdb0d4c4458a7908820e3c44c8ded11b13c164ae8f5914410e26445838888271cd41608714871311040ca8b0b08260d1c1a983891e313b6e6588822871306547e58a7908821cd422281ef22ca20e43ec88350a9624245178a5912ea0ed405081291bda3a143ac82c1057a0c240b1838914d124260f79165107221d43ec88350e92152c179895d143e0ecc0948c351d0a327c88980bd008601146f980db0eb224243d54413832a0e3c53c88990826200622188e888270d4c1a38fcb00e2104a3bec77d0cca360c475441383da459441b8801107221d43a488a511b223a464f851b0c56104a6f6c7491e9630d236ec60f220e1cd4160820f04221c5438b80931d6a018436e4a378e7a28dc76d824096170eec542c2c104e11b764e286550a0214fa0c7c1ed0abe063c8a34441911624840ca844107760b047e585a7071e37b454284411c0e1b745854a859e0a11047038dcd1e0a11041e081e3032a0eec1d5839d07223f2c0388a7910171d244058a9d14d22a144ba480b85e611244ae8a21101628c278cc91905e624b2782c4411c0e0e3c473838f00e206547e5844107760eac1e081e314f20e741c88ef18e92229446d8a8511d53b9e3a490e69d67415c8d14eb181e6121a74ec52b0e2537b665891ac93d314947f3480b8a3a3d12381c03513d11b762d385d10c1e184c8df4441871e06541a38ded0ba218f41a9835f1f9623742208fcf1cba0e741d586dd097e29e45268a6f12d224843818a7a8dbb136482b83190db911060ca8fcb0c2616ec26e8e9d14f229344b48a6d14ea29ec3a484410a3a202a74ec3ab11793a563a288069c530eac38b43d3839a15ba020c3d30081383e1798a229bdb36cc6d04dcd94ee0bcc51d4db394460bcc53b4da1871e23726c1c7351c1d35e61678afa95030b0c1df8063039a2a02690c3c1039e0d0a658c00b203932be82b831e9847062c455494d8e6a1ce44a64bf18e7a1ce41a281e117e24562607c4a709b92ffe28e8c0e97e31cf40758dcc977325cc5168a9b1506295c5dc8a66819f0804056844f019d2ef60358a2a977307941da81630db21a542a89066963304fc26d4afd8e6a1c544de868695432a5c5438a6b0a1e3cf254fca9f0a012076349881d1f812a7e27f84770a8d2a560548040950b058c7d24a818e6a0afc1c58a2a94ff16847d94a7d803e37f251ec01f1bf6081a51bc03b095528ae2f6828e943b3a8c22a496382ca058c53248cd8b2e4652443c015063d21762d783d4908f073c74a413b815204ec02047098af6258a218c011001608bc6ce8040871f1c240ca843104020e3c514827501a23a8c05489a31ca645dc7988823895609aa1c7c43104021c2444581950e7a113c4d1885d071e211c13582710bda087c16282c3018e03b479a803b045e07840ae8391011a01c41a3846114f2221c25f88231241221e4908969110e1dec0948a4c910f03f4537438f8862065410888cd08620654107885d0e12113c4d18567086e080444587350c0a1ce488880cb03b602a40538fd311ca03cc07484ff036e0e3c13083451ca60e447178a2b125e248c4968929110e242a1c7c739071e225413749b1894e136242eca1d0e1210c422791b70ace080444581951362211c2be85ed058a0b0c0458085018e217451b84d9094e38bc34149b1943a10c4100888b032a1ce44d884d9097a076c09c813d1e6a032a4d8c431032a083c384844f236e159c100888b0e6a18144d882c122223f2c8bb84fd086e2484515d0dd144526c639a873d0e2e39c425389b1011a031c79549b18e6a444406582c71b06029c2f690bd136128763848431089e268c10085af007218848c480cb0afa23367398e5c8863222c0ca873909b613744668085143a185c0568a2b147a28a421884bd08de0fda51ece53119a03245158a1d032a0214045808d1116137426d839d146e12cc239846f02fe3a8a51bc7391467367c25e4a2b943a02b42118e10943b28740ca88cd0116222c26e84db0e121ce44d1845504d628a451584bd08e63f4c7084a2b807e40e250ec195119a08447398e52938b1cd433b8714919b1c240ca88cd058a17b442380ad037d23360ca80d31116136c384821108aa034c39c80ad0846032c0e788cd1bb51de6095812915411c260ca89c50c26021404586111116394c0ff8b7b22ee38bc1ce82c1068e1de43238e110ba2075c01c8a29143a3f9432385bb0e12136429484d90a06184c30286dd0612248453c8a2b150e1d0453f854f0d261adc43887d51fe63a1454f4a2b94e21a4c5268a7314ba) (ReplayFast.packedGroup 6 0x391a51ecd991d79081e6fc8206943f094c51e49e98b1e164c6af49d78b6208f24e2cc150b2a337a404c24710111d5666e8cd319be322c3aa8bd292eb25d47628bf292eb09641238c6692d7337c2488cd692c7003c83849598c9619c2484cce7053e323a46fc51b11af07a47a148d3a0ee136a449ca2904ea0344751803890c300c47ec485b89ba134c09a84bc909714d42b748238d961372404c0311005201e16d88489007007c6fd820a8fcf00cc0188c7c8fcb00cc0188c5e8fbb198475847db8b26082a3e3c033006231ea3e0c1e907111ee65bb82ab17620aa45bb441b98360adc5c8429b8536106a3aac29f15f51cc660f8c93053e33ca383cb7d13bd1b561fe8cd28d27322c14f8c1488e7305c14f8c8c853735cc64a829b1841110664482a519990a861508d751929106e6448ccd053e304a20cc1e91e890f868d5815a87131d2c1c443c58e7a0e3e07684828713110c2ff885a86df12f426d43278d2a0c9a184c12910950b5e0f28f6a819b073c0ed80cc8397137423984da832309ec1d282c2831f064438341839eae1f9c3c6416b82ee2a7a0b0c7491a6a2cb2095c5eb083e0fc2021c88b0085048e39e85ed051e2ef403381e081e314bc38940df83de04aa021c1951f96010a02dce8101e221842068d468087060c021819507120eac16381231cba1cd471486130c22183c6de805b01be14fc4e2858680b70eac72e805a825701ec46b405b8c22183c39a83a502461c5402d858681bf06541c4873502461c541638afd177a1954280405b8e6a1c5c4e286571ee214fa021c05b0306010c06f8f9f1cba0e440ca839d1232242c30983b5125e29e430287411246247448f85510a4a1a5436c81630e623f9a091c2110595016e02d80df92d2060c0ca80431b4229e453d8e5d073a3e7c3098a23076a028453685510e8207ac3028a5d02c61b6471e8a4c8087010c49580430306184c06f8123087a2a0a091c04312e6060c02180df0c26110454d8a7903d60654302873902460d1c1a683bb07822a0c5168a5707220e740e78551076a04aa091c1830086037c54d8613088229e40f58195150615443a086050e7228b41da812306a60eec1e08391073a073c095ca670682058c36c83091b6a0dbc3f288090396106c09583c320ee2a3a091ca2d076a154439a860514ae04a45dc839d077e07341c583091c0a3a143ed8809039610640b283df0a022a4a06fc043071e239a021c183032a010c02d892f088a184c4858f5710721f6428e874503de1cd4302873912463cbc0518807123e0f0c1ce83bb077e0d1c1a981cd039e24741c583091c0a3e1c25e892680b70e3c44c4043824629e40c78445032a060c309804303da459441a88030e92152c302895d12d60ed40508f8f08360f0c06f8965069a016a06fc6050e720d4c1dd83c1073a073c4b383411fe636d4349907712dd016e0f69165107221d43ec88350e92152c4b28f210d2a04a461a8e85193e0d9c42286b30eb2168c32680df0dae1b54334805b02d61e4a021c1ed22ca20d440187e10e9206540c186130e6a181439c8043068e0d341dd83c1073a07340e78f05076a02844498f8f08360f7c1e18161078a0d020b0cf2f1495010e0f69165106a200c3f08749032a060c39a86050e720b5c0518f8f08360f7c1e1804302c20d4c1dd83c1073a07340e78f0506820ed41e2c3091b6a3f4483b850114c6258c73b41618c0a1d247c783df0e6a3cbc1f08a4b14aa0e740be8f50808707b48b2883910ea1f6441a87490a960ecc34a81291d0a3fcc35987590086011432680df062605843aa42d790721f6430987351e5e297c1ce83bb077e0d4c0e68a4f1c560e2a0c7c123088a25dc53c8123032a060c0f69165106a200c3a486130c0a1ce44ac8a8714620f0c05183b5031e0d1c1a683bb0782296c1ce81cf14d60d040b18db51cee41dc548418f8c0a1d243098a871f1e0f7c05181ed22ca20d42a5873500f6146c1f0818f152e05143ac815d1e66140488b8a9082470e3c53c88eb114a060c3118243032a0a4418387c70ec61f043a787ad03da152c309838f0e721ee441a82d7068e22d41dd88d311be0e441ce80a50246236a16bc61311a6237c21c80a503da1d243dc8835100638b428e854b0522090c30287391d2a10641e28dff0fba0b5c46c8e7506a60e5c091480b9b6a41da113c035044d060e0ca8fcb0305200625084dc83070e3c0ca873903060d4c1dd83c11c0e0e741d581e3039e0d04184880b100225741798974900329e44008a9d153229a479787b890030bcc5188dcd10022882405c8a514f2236c47588e710033f443f387b88c77148c31d47b98e82382a3bec7e10f71060e1c7819503060e441ce83ab11ba29e478c877d14b20bcc50f477d9c1e25d45178a69153a058c3be878313d11f562fd8fec8efb1f543f08fb5059e1e320c1ce5d22ae1df46e6877d1e321df453c8445032a07bc8b2883910ea1f6441a83bf039a1d242a58735121229644ba8a2f07661a540948e8501421acc88980bf06121d64332838b0306360c405477d871e239c1c78801071e065445a8a790486226447483bf03c6459441c88750e92181446c88a50d2a1df435946dd8a5a3c021c4c1951f960e22220c0a3014229021c4c441071e065465886dd071e0e24309844122f91596292850f0a422b8a1c4c1951f96)) (q (ReplayFast.packedGroup 6 0x191c575480d8a9e152c4068e1715d520362a785690a5a3bfc31f8b0d09222b723f9c5510a9e152c2c085eb0fe60fb41ee8acf0a5a32c23f9c54d0a9e18fc5744667895e125427390f30b0a1202225c629017615442a586671026203422546678c9615342a7846508da122c24880d5200e2c321e3cb571ed62cf45ab862907fa2d6c2c685510a9616841e387f50fe61d3c3a988590f9e203c426844b0b86102c05d866716922d0458080651ec1199e2c6849516822c0427390191ea2178c33388428bd303f40c7405d8aa2153402e85e907d5385e2a8854f0a96385c56747778aa2152c0618f390a8104c62be8b5b0aa2152c7af8b5708160ff45808b4100ca40647108e15169213b4098881b102620443bb87a1101a21947a28b510b322c6c7a18f3d08953dce7288b389e8b2d6c7af8b5708162c042be83fd168240645a480651c4238542768131102221947a28813101a15442a585bb0c521674225802920853d867a28465012612447b04f43817615f42c4806520322d247a28093012e00647a18291008e08227b8c0e721193dae2038b4c9ec3009c5864f5f969a3d562038b569dff009c2a4809320ae017c0308eff02313d462a68aae88cb15342a7864b08c93d262058b569e8b06bc0d98b0d17fa2ce27a1c019004e2c3424890488263192c2a6854f08da119406a80dd09162c3401381af002e024c08c813102aa3a8a79ec62f164d0f1e2a8854f078d0f262a8854f0791119e2a6854f01ba119a1e4c03307913ce6225880f0f3537f600f809901260a4405d8dfc9e631d2c2b14f218df616443014f198a563f3a782c6730cf2376a76dc69f0e7d3b1603790a49c5700fc7154eb18b9e17242c34e81801e41b26bdcd7b048102be0578ed880fb01f4460807f114901f603e91609c5b248402388dc9c5716dc1ec4e1986fa3e426fcc6151b9e3ac41714b6b8b0215f42ee481d8cb60c6a3c5ca7b14e229ba3c4c94f008e24323aac1630f121e32057cdf91c0e386472e86150406154c7e78fe5089a1e2c2be85990ba220741d68fcb1b261d5414680af16d637b68a28dce8eab39741d6857d1c5a15ec70382cd05c60b94059823f06aa016c0d68755135e23ac023892e8eab30044ef860119520a4c3aa4ce5802202bc11f8dce903b18547e7844d0f1615f471685d11c0e3f9436685bb1cba37b4672881c94e319ac53c481d8dea18547e7844d0afa38b42bd8fe51c3238ac703855305c60b940eb80b3047e0d5419b805b0e7e025c7918e6109f611844908a790e8219ac1a3881d14de12fc5384e2d9b7a3b141fa4ded80b637b453d4da3857e025a3c5cfcf089a3a147038fe50d9a386430a8e5d0aa637ec7168dcf1b7a076c0578e810b0617744458ef109b219642538da30f16016a672cedb012e016a5caccef19ca10145ca46598cba196439f4ef18d421cfc32e84bc9d03154c72e8e191f9e18547038e2d0d9a37ec6e780af1d2a11346de8fe51c560b34778873f21d6177412183530d5612fc2588e811e03337466c8ef98802334a740ce811dea06b402d4e818c463a0402d8c01057e165404b80950302364c00c831b19320aac5f48ebb982e171a740cebb1d020aac5f48d5b091e3552778ce5d1f9e18547038e2d0d9a37ec6e780af089a36f41be85f1051a3b6e15f805a9d0316547404e199cba381c30a85531c163b6436485971c313b1605782e49c5738ac76c4eb1815e0a32715ce2b1ac53a5615d8e769c5738ac16686231d2a3ac42c982ab1d013ac67038e77188d3a5672e8e070c2a3a5462382911c560b3431185931d03007c7404e95857616647164e859d2616ac01c803f1b9d3a061298c989cef099c0904e478b5a08fa716c2e305ca00dc13285ad1bf60d5c11f4e2b9db238ac2cb8cde9c573b6472e8e070c2a154c66f86c91c16386634186870e1a1cfc87584bf0bba0d4c3554e0f8d9a3be2705c6530ca21cfa6fdc2651d6d37e62b38df69bdb39741d58da1012d37a62cd86889b47043408a8ecc9b43114c6fb46998d361a642c3405384020f02028c44d1c2d0006029800100a121761ea885d1b1f16cc39f4d75a1d6175a3dfc1571c0d183677e82e70c3e217216ac551076a18343df82d49ae704cc0ad4d698ca2402264ac5830bad324e2c1803895432a8466c4c8f8bde0fc229dc53b0e31323639a864099131cd4154864098fb40d416143e78b9e172471342a98b961744713420787ce2d4a083c0dd2005040605f82a9040e0122001c1070006040263dc253177123f6019862b0b16097447e4c35878207446e746398e9607a431c4c1781ba036c67f4bd18b4e41120c5c18703162f42601c01d1f852ff62c88de885a70bb4169429d96fa0a724e7c5ed139d1e663728798977b0d347424a1b8bda286a23ec6a108f92ee62c9905097631aa46b44ba58b6e45ba5c8c5eb220d2dde1d38da2965b156485a4637876a18da092c129024917162d885c49617108c81c43ff9c320ffc20583fd17492bf668a8d0f08162e6a57dc3fd1a19293e100856e87f70fec669429d9806293c6c7829d17310ffe5d683ff1a8d2b8e4e18443138125ae4b58bd295432f4c2498cde953f12847f14a9d8c7a034a543c0ab0195297e2d8823a92eb2ff44ba4a1d81a644444238a1c939f16c44e74a598b4e16642ed4a4f98060a7c6c7439583d203f41ca4a41806a) (ReplayFast.packedGroup 6 0x31ee00d840b19fa1034680840519f617742cc9075184a33e465c8033017e094c63d85670f3e410426e4dc7880a33ec2068d01081633f400d8e170486098c6128cb9177202fc3cf87631b8e41d42e98cf90066159c84780489b8f01c42028cfb081633f41318c25056e251c2d68e17081a34047368dc71c4e203c83d4dc79666371a4a3c9df128e0b12736c24304c630945dc879b0f8a32e405f82b70c460c1a616cd030b5a385c2028cfb166601c42bb85730c92192c6168d070b0e3aa477785eb0bde0a746128dd70bba175c34082430c461bd468d8bb88dd3176c31e86e90bde17cc76d8e1b847e1fec01b82e48dd318f42d686990b0e2b2c39f86e91c3a113429e4e17881a12846804da9883a0f6203ac0dd004242c485780750f2d316e2738486985b340c58ac5971a0d2be61af8fdc8c73110c31c477d8a4a2b743c1877d05852b760b1839703252b562888c2c9017202c6f34ad383d214247988f6909c52b2e31e8aca95a30b3c87b4acf859e37ca103c2071c152afe2ab8f62957b160c2bf85dc957312c43554ab187560efa556c65b06411c0632580dd201919a61d981290f01158e33485f90e0113962b18f6909c929ce22b864481bf111406f497f87560eea3eac7430fa925ee7358e0292ab297c3fd86448da70a1c03386d29287095c62d48fd8e6a1cf48758e1a91e713a424048858b02161418f833e904f1f7483b44098812101c5d646318c6207822ecc5810afa176240fc5810afa175a406c69f06811dfe75a86408e570ffc2b3805a822f005400681168e4f1b1c785418b83162d940c48b8c8e43015c3a6471b817e23f2352c5570ab21522333c59515f2256231fc0dd092218ee325846a8c3b115c05784588ad305dc07a45399b5209da295cba5016e38aa225c51d03d23bca216c17303ee14b40dc442987423a5a0fec827103d072633e91bc838f187439f41c183d23c3a098c4370a9e1c840e481c1038e15342a887270e5604c433281fd085a14ac5668429098e13144a18ad30a7225fc8d283471f9e112c72f871115a914e62a8852b03fa1534216854f159a131425f8131086e14e22a4c5ab07a914e629c86848a573d7c21681fd0aa2153c29584c5154d14ae216852b0a522c520bdc17b15a110b60fe880c885707fc1dc43c78b2e175a0fec54b078e07f40988f5f093e2ac21e9cfe9004a036c73643c782621c6c24f854f03fa2ab438d8131093e1c6c0988569098a25541df41fd878e10dc21583d30d5a122c216856f03fa1362216c42d07a610ac2a6854f0a562ae225dc88510ea4262225c0fd0c761dfc1c883471cbd10b61e386ad1c2d05f60be86f107150f4e215844a878f10ac225842b086e10b47cd81310cca1c9c0e381c10e42153c55e897b09a21b2c49b80fd09760f4c55f852b078d12ee31d83911cbd10b6333842b94e62b740e8848b026210dc21584c50ade14ac342442b885a10dc56e842b097610bc1f686a50a9204c470580ad0262152c21b85870b2e18fc47b8447158512ee39984bb159d10ae0ed8549086e1cfc77f842b11e53bfe25e84f1085d10b656e842d11e52b7678c8a73026223cc79b86bd0d8e3bfc2a5861315b93cde0988f190a963cdc30988cd15bb2b745614f3794e623cc21b8433096a3bfe7aa8efe9e33131424581311e321a1231dc5231efe18ea78cca73086e3c6277fc5490e7e13ac5a64e1789162c56342813094e715345394b058b2e1a0256ecb570c522d4256bd083156d2b460bb8016959f075c215850095970f9c39f4ac583b612f2554c1d70a011e660be8f3687a710dc1e9854f157d0f4e29583d30f3104c609888f2953f203c28048f396820ff45ab480f8dd21bb42c341319eaa04c23f9c595091a1bf44ac413182622d3238dc4371f9d0f1e2a6854f086e15bc52781f7157223cc4bd83ef00f614845828f29162904c61e3854d0a9e112c0988ab88897153c2a58aba82630f1c2a8854f154e0f1c27385290262112c5ad84eb0a5614b42b4854f0e36184c216919509a22ab45ab840b16922c042488b0d004e2a7a38dc5490a9e1cfc3608aad157e19ac55e46678a9a153c55c43c78cce0f1c70a880e885315442a6854b15a212fc56543c789d6139c33383c702622d6c2a487f309162d445a48491161a10a426384c50a5a35d438d83f50c26210c39f471b801a1c6a214caa9158a2d6c09883c709ce1fcc5a48491161a2d4427586670a920fbc56788431b3e12f4214873e959f009c4074ac58aa2152c21d8ad695531fcc24584ed09d6139c33383c702622d6c5a88b4909222c3455485490c2642742648155194610ac560c84310b51fce33387f315533884407cf4916011fce3f9880f0a5e152c5628aa9158617ec5ab4aa98262199c1e384eb16a2210c2a486130e7d210e2d486a10b0d203e2a58ab08fe713ac33383c7026215242628b511aea10dc5ab840b1602374c71046678bd6199c1f683c7026210dc3f9880d8aa2152c55447f38b0213148238b508eef12fc56046678a9a152c560844b0bd616040988437098a411a225cb51078f2d6c2a484370b762d5c31483c71ebe0ff42058b41160201943338b4908961fcc25a87770bde17ac39f4777896e01942a48e211c2a10ac27681e10352025c049829100522c6c3bb8b268fe72d0403286671692153c2a587f31c423854214880d0a52))) (q (q (ReplayFast.packedGroup 6 0xef688683bc942b28541d74f95815a10d27c8c2cb058a0e741474f8f80f603127c6c1d90e7d11b62a7854d08d90d461d983509f0f098c11f42278b4a089a7c1c6cf07131ccc38a42ed8c160bb41c448058a0a20127bfc28f058d0ee61ba83b89eef135484884bc9ed702341c94f69866e08fa7b1c1f51f8d3d860388adc9ebf06042a14f55875639727a8c7490ab93d260fa83ad07793d160e88ee09e87185430e86429e7b01ec56e4f39872e3fb279bc0b71b6d372e86a8db501de372a78cc35707753c3e1ab869f0682073c70f4f0b8af6160c2e4877e9dff36547c44ef3992e0efa777c1f11f393b0688d8c449d4314ac1724e6d83f638761aa83c0865307c41944e179f1240e41734dc78e7e13c46b44db989de05fa6d6c1ff1c3d235617888d49ad31964243499b93360dfc731439387520b2a0e0c4510c8d01fe0b1851b072601fc0e04cff83d214247604cfd8be20df41474cfb89e2129a52cca59077d33e6890892c99ef0ff461d4c8f9f1223946474c9b8afa40ea64bce190e7d323e6de82e298f709fc16149e993d231142c58c4298d719cc33c858698b70ea47464c2d9f1236f25ecc69d165b1aa41b24b15835a468a569c3ab1da52b2e0b5854294b307441734989815a029c1fa4947a1820262447c615008520ce165806305851f0e15e8af28f5f0da483282788e3702ac17342b382ca2b4a150c3911706223c15042a787220acc15390fe856720cc61082b3173115a64c68431918e011c48a433b8d52450a126c4e70fb909260fd8d7280eb03b42738495071e316c259858500e904ae3d787c3060100e61248c6b0072102c67e840519f632e4018812b049a33e480d8c96849b093456882cf0f5e36b47fb42498072101467d840b19fa10c467c812b197109161fb86e9214d04ae00d871a80eb37640f04039880a33ec2058cfd007231ac2188cf9081a3404681812b048a16b45ec807119720ac41248075002201bc11e82e50c7a29644a340759a0604ac5ec803918d6101467d840b19fa10c467c8cb9049210346808245166601c419d8075019615ac4c485691b8a205e2f784eb07ed15a65b585df08a20fd219dcd0302562f6401c8c6b080a33ec2058cfd086233e465c8249081a340412285ad166601c411e823f0dd2139c27584ed067641dc40b8dc30ad2078400b856b005a26242cc8e491d6d205e06588471d7a15ac40684da84930084121826304ca309467b8033049110c620e8e2a80eb32e401c8c6b02562f640108d03005e01d4121826304ca309467b82498292040203ac431007231ac017840519f61034680840b19fa340c09582450b5a2f64599823b0dd2139c275824919fe107c1f6856708be1cfc40b85dd0b322c54612849100e9205e2e786988dd33b1477d83f2886300e4635803f0076101467d840d1a02102c67e8d03025609142d6843106760fcc1fb857d0bde2dac596880c8677101467d840d1a02102c67e8d03025600e463582450b5a2f640108b3309be139c2758c1719fe092420f873f066e3b6c67b85dd0b322c5461284910c9618ec40b9078849313b427585ad1b7a239422b82e50ad635ec39f833b03c1091603881d703b600dc03484210746139c07a80171fd600dc2d680ab047a098c016403982562f64010840b19fa1034680840519f60914034842107460fd46de84e70b02325c60b803900ae33e401a80090f6a2b2a122c21f0492091464b840519f6103468085f300de3b142758dd91b7240bc145839d0715091602b840b19fa101467d8249083e10541228cf9006a16940958bd900422ccc2068d0119722b443da87f700120f3c06a8c170952139c32c84888493102c67e824519f2092422c8071193509262028cfb1b7a325c02b803502562f640108d03081633f4599840d1a0218f465c8ad1059e1ed43d780091b5a305c45d84e7048609241f88c8f19ee39245b542459a06102c67e8b33081a34042028cfb20ea10742d58e931c3a004401e83f311ca13b40f0856b1b8a0912095cd030dd204aa1d1c06908420fca095c3a302552b2e5688cb88747102c67e840d0ace3402095cc6b081633f4599840d1a02101467d812b09d626246e2840d1a02101467d8c6b025613ac70b819b081633f459990eb048a105420e842107da0fbc67c85a5006a2b2c1e787f90f6e1e841d185df1aea090c2cc8bb918490e8e635840d1a02101467d8dcf19722b4464b902f05160e2c1d183a50a8d2b2e25484d2848b102c67e840519f636f422a8457192e188c05d82a519720b3c56887af0f860c0412182450bba166461249898c7a107c22a46bb8b0615fc2eb412b8d76101467d840d1a02385c29f81b10a7a102c67e812b16662624565873f191e107442d4acb9c2e1ccc6b487148d7710346808e170a7e06c429e8acb0e661aec38a4acb880a33ec2068d011666385c2058cfd025614f44c48cff1d8a325c2f38057054a14fc0c0873f0e16323c683841d0b22192c67c8acb0b4a117c3ca80bb0eca006c04049898cb23a82374ce17081633f4599840d1a02101467d86e919fe139c750812b0cb11ba66818c2d0dd1066e276819b0a7d1ba62028cfb081a3404599840b19fa16b470b8dc718f61ba4356840b19fa2ccc2068d01080a33ec2c48599162a173c612856713121b048508cf7083e095c39f8bb909d61e7429e88592125) (ReplayFast.packedGroup 6 0x1b5466e4b8988a2374a195c22106960caa5aec1d11e7d2d660fc80ab03c12aa61f686ed155210d25a9c4c30cf92d3e1ba8db496970fa40048b0a968f00ec01b81e08cc303cc330908496870af48664b3f8d960d9259dc5c51d422e9259bc11f032e0782599cbe517c612345f54b298c2a07fc5bd80ab16521cfc3204b299e1a2dec729861506f601ac50f828d1db21b0c5b54b25866e0cd450f8b2180d60782564c69f21b52806564912314012b262ff8ac8963b0fd41f985ef09f92c3e16d8a2a8ca73c3c32d85591b1d19463408b0f0ca2194c31e83e8961f32543404009801240a22d7c0090b5d2c1e0048db08d7b002435e481d80122072581c0091e552ab60048dc6948f00246b44a4380123bba50fc009192d285e0048ef28c63002431849b9801237124dbc00921351b4e00486d290bb00245564075801201d20e3c009038d0e3e004838e907f0024778479580123c6a3c9c0091ae91cfe0048dec895b002425646598012196239ec0091c151a96004885c8cdb00246bd465b80123b6a08fc009023d191600490ea8c5b002484e45598012196a076c00901d90b7e00482de8aaf002441f455580123a6a2a9c009171113860048e4889af002472644a58012375a24ec0091c1910e60048dba87d3002439f41e1801207820efc0090cb218b20eec9b9133227044db8439137d0766004902907b1074e7af85c6836b160c2bf85da809f16943ca40098aaa154c8468b4f03b214f437a81d3001206d412b801f0aae2d74599859504161e7c3ce876310b219b435686af09ae2d4c0a186a5009e2cfa0ecc1d3001242345a784a1161e2d740a48009036a16547ed84a5160d074e0e980f709c23ae40ec41d380120d1c0ee41b583be2c72004c1df163a002459b81b503a6076624e8b0283a71b3450b8b0e836b00240ef908d169e154c2aa81b50916127c24a8b0316b22d747208b4b1bde2ccc06e879d215e216487241b581ee42345a7855303a607642aa853d0a7e0eb40da40098c8a2d1c0ef8b370e7a287c5a9908f21ea154c2ab855909c2429c5218b1d0b1e40ac3cb879f0f42204426a908d169e122c24f849516ba2d2c59980dd08d61e4c1f4800889c342342708b4e8ab32d4c8478b3703be154c2ac814302ae429c58e825920561e7c3b180490176115a50fcb1d0d9a285c8468b4f0aa6155c587909909a62ca40a1848b093e12541298e41020e2d2a50bd08d21c22d3a39ed0ed1685191621b873d0aa6156450b8a1f0c8a35fa50fc1df0d4a2c7459f80331652030c50f82ab16b1285e21b8a168d17059467f44a5803e091c52341df83be431a0eec1d303ba056c2a98557217a13520efc4a51652077c39e826105ce099c5908b530d1619048518a2f059e2c9439bc2bd15e615f4734468b894a099c34544a5a1ba1294345cb0316a61cf40ef81d301962ca432090a3017e23a2252d0dd0d162d4c252873700523bdc7fa90a716b22cec38a8b5d0b161bec8468b4f0aa615542a1853d030212547688b4aa1c7160c34350dd8b32086c01486cd03a6077c065908d169e1cf42ac85df1fd6190a86cc6cd1bf542f6846849f169d42ce13290b29f0b002c7c250b583624172858c00b04793ae68468b4f093e3ae2283d0710a3a141c4b850a7803a2c3a7c3c5ad1f0d42962d685da894b0a5c25250a396b218ac59450998aa6155c36684daa12716548714eb98d8e3ae2847c031160f00cc5835059a0e22a6a71dc00b20b12cce325864d169638ec599508da11a2d642008b42a11b15542ac8e3116b2103458150838e723fba67dc4eb19f541ee75a8642a0f31a5c89442978b320a5a3d7c64d0b221bec2f3867110ca1eb43e587ae962b039c58a473b8b2e1b2439d50758a32143454950718a4a25ca836c40d19b9419e3668974a0cb117c2194f3d83ce149479e4f8f8a363e3a82fc3f50e5540a601e9028a0a33d4c0db504980de17cc1455047816a005a74bc083011236624adc7110caa256c74b429784ce390a095c297025643da821c4b51f1941063728714860b0184182503b9c421e62816c7390d9d36c62c3883f0bad363e2f885868b5f16bc6c744638b4a00d416783cf1b6222ea0fec1fd08c5407609086408e0f0b6c16287069fb31b345bd4bff83d22ffa078c6e501e12f462cb8bd085f30be43c348f388e2407232ec65d11e509261aa8248968b018c7ec413182622d1271ec3b31c792ffe3a28bfe8c6f0bc431b47878bda1e1a761c7491d8540762c191989c0309647004a378b6228da45ccefb11712fce4a18bf3049e3042484c909183540460e78344970b1d145c2500f86c20eea0ddc1f5037521be0e883c083fb07f44374b7396e60a5c602500d86c61a1276bc0d31dae02a479a453783ee14dc0db5007895e3bf27fbc38b070e17c45794eb1815a403a35ec6bd0e7d2f560328f2887f733541fd8cd88ddf1bac3778eb094831694520418b83162f527f3c50109f61b942a3467d827e1aa41cc46758cea19f47f04fe386c225fa7ecc2bf1c31118e34b84629f87134422f4943848e250a7e0c69f06853ece1cf8e8c9b1b1b9c1d28714897712ec6c64fb19ac635242028bae9f57348c6954fa589721aaa402c0991c5e024a231c463225110e621c88049f3b184c3204ee5911e19022b0cee50ac101e603c8b10869f0d3c53c4f9988a6190a764c3971d91)) (q (ReplayFast.packedGroup 6 0x50418a85fd032a11e22fece1f06ae374432d447f876e2c9218ac14104320a4405581ff1b5a06541738b2516f505061038141062a0b7423cc64122bd0c566df82910282018c18a414184320a446df91271f12018c0388207072202ac0ff8ecb12f60b9c7e28f4703c225d4102861907423a244e18911138e253c3a185fd03ca2b544df903b08f211fc7d081409b7f081c16d864122be0b6410c8b45040e0a440ff8dbf21333e848274dbf873e06746d781e10b0236fa64ec19d0112327270bcd951c2d2b1e10a821700162b1a847c963234518767c4861ca11b0b641a2504f8aaa08fa722c33707d129ce0578a72855731042498c4685330aac14c8c069817302c2498d630556311a605cc0b1c8a35c2814c6eb0b0d3f6e55f90aa9f83296c1a6892e9e2f16141464e79a122129c25884da840f3b64103494794f229446568a8890df29e44978fb514b50abe44d82af03da23da318c56d0ace12fc31844178cb2129a103c291040e251c437916301563c4c20b910090df251c103821905223c5c137822d10de3f1c0e681d105ca08148168e891f8239e41d7486f8522065443782e49f83065430c8fa798d640b24a3c291040e251c10c839f1d36380c8b149479f4e09bc103916305b60a444a3411f823607ec08f49479c0600a44a34fa785220d840ca820704c21c6c8b14f698b020a127afc02922293a6e74d8e729e7f03b42424f2b8cb21aaa78dcd130926345a78bc26106c2065417146a78b5e0f62351c6a70d46161a779c70d07d1081e10391629de312c425c81e106f60ebc0bf8e8f0a5e13e2456cfa711590c862c283209ddf17bc1f44ecf839603d235ccabf1d51081e135822b045208b410c82911f92380c0ca90c11e26287c10381ff01560e7c0938daf050b1614355420784d608ac70180ab03fe0a447e481951e2608648608e1904e2287c1af8e25045208b410f86b912c60a1410386ab097e3b426dbc96914f629dc7678a6c850b167414283af0ace3ab235cc26b1c0602ac0ff82911f920654789821904e2430450f8e2500e20d7c114822d043e1ae41038db70d553b46342868707423a6e2be8dae9b6f08641c8829109ba276425884b903c20dec1d78e8f0cfe375c5b1d14f14f11ae610c8291032a430470c859d09b612d455f8ea91b6e1152142c28506f6161c0f08abf02810ac635c8b6305622f1235fc6bf07d139a67008d3a9c8b124c6ad4dc981da198a650c015028118c60f084d90c62050462bc0ed094d23d625c84da88eb0dec0f042ad8972050214ac6c507d1086614882ad052a315c23a8599043238cc0068ca110920a2c2f88e9a88eb0ab4148829511ea11d432048f598ae23d23e1c7c30afa38ca62bc2ad05220a540908ed9052a0ab4148897b22bd23d614a9172855f23ec47b8f1711e90a5614a82ae9897379c26d429585220ab4734857d18ae2bcc14a8c4a98af0a441568e69040a00a48608c57012932766cc8b5898af0ab41488e69040a1c6c130842a98a30aa438b436f83960dba618c14f02aa07825cfd11121f90abe6188b9f056234aa14ac295055e32a2625cc9d053234aa624cdbd07fd30c61579118980b40b47f74ac78af608fa561c5b51ed126462a18547101e468247ccfe70a7d105e1028e68855b0a446028eb9180a3bbc4c882ad11f230c46fb8417055926464c88c33055e314247cc2ad1bee30c447c915f154709941dd48f998622644896821f055a457c47c822904e239741b08af915462b0c563893d018632b261bc1d703a206e2618ce25055930360d4819f03c130164c890fe882f3e2420b4b7383e2328a18bc3170b0d22be34c84d6882f39746bf42ad85220eec4c884171ca60efc6c881cd21fe0ab48cf8af300c60a1c6e4849d1fee003c1998d74855b394c6c889910522025c1564417882e26441dd829121fe2dcc14a82af115e30325b9c99121fe105c1dd8291186e0a6460288afa33e2bcc2c0857d0be213842eb442f8e7a161a20bc99107760a4487f8c31052a0abc6068c57233e2bcc031828704ba160420b842f019219045b98ed0885f0a448cf8641115d105e4c890ff052230c414a82af181a2bcc2c08c5704ba018c14383bb0c8e44b420b82751fee270c217826a986326446174b7384d60d4c120866d02e23e82457c29115e616040318287115e09ac1a982410016364c6e4442f865e19b412081f31c89105e4c8912d0c8e0eec14888af04d60d841a98195203e2dcc14a82af181a314462490490186312c217841696e726441488c3718660a6460283fd18612db625b83d6855b2dcc14a82ad16d930c68248c309ddf03241df4ed1a27e270a4c8ce531da2264276dd01f04d53b461488eb99b22025a750c0310b46413a74dc9b916d539362aa82409c9312b404a4e0d9d1a025a705c0e7002d37b637c86ff199d339e470889901fa229257fc80f07f1289653c8a2512311ee657f8fe888371ee420d8ce69baf203c27c4dc78e72190a6e2c17f03c132467e083430b52175a605c2ab0532302a239c47319c50a7e60e8c91053e33ba6ddc4c1097a1ccc39c86430f2536c62ca90f89b1f3f548174d7b81d60782195c6950655242685b85de914322844844d758ab20c721fcc5ef07f113d627a8f8c9ad3203c27f4cff8dca05fa64bc6450bb9325637783e8887710ec53b417982f205d400b46d599aa) (q (ReplayFast.packedGroup 6 0x37dc21b8b2f111605042ea836d12410abe72b8878855b1cf420b429991160a6414881410baa065410c82af08de2df484c82eb03ee3e7c1cf83e9050e1b4c008801505590bae10c829116fa42640ca839f03ea0fa447a86d2855f0abc148829908de2df4824872a855f05042ea84db05220a642378b7d2092086484c819500fe0e4445683e911ea12c415783b70da60e843cc8a7b11ba1d1417580bf14723edc4af42af84320a4414c8b7d213205042ea81951f5e3c5415748ad80fe23da237c14104c60a4473b85d51c0e136c5d881950c8610dc2374489896a40a41f48c89075d11be0a085d512360db653c8a7513ea2932157c07f116a0bac5124299852205042ea81950ba2172c03f8219111642f414c8f9f118a025c44f8e81033a39641cf8147200a22b460582af06da28d4470436d897e129c32c8488855f203c27e83e913622ae214cd0bd02820a442ea81950c8610dc445807f04320e4443c81b3035a39641cf8147200a136c26e84a708de0a641b682ae923701fc44d82eb123523de47b82eb1475285e0ab826892c3436c1344879852201fc04b42e99c3226e203fc2e91c060ba403f814104320a440ff8b7b019639dc36180a716fa212450f407f828221e403f85de90f321e403f8291165121e643c814105d201fc10c829101a618f45bd901d09c242645be487985220654174807f02822dac0ff901d23222df2174c14100fe285c85b82e90bbd1eee6cc82f685d301fc1488b2916f6285c14890b7032a086432180c7136e06741488a17216e065403f814110f22dec7cc8b6b15e60d543fd87bb05d226aa3ddc2530f750ba610c807f16f6285c0fc8291216e06547cc8643086e050406382e90742258c0388391136e05740ea8b250dca19147c687271d5a140c1bfc8d712950ba61aa90b702822af41488963063a21e45b58af30ff608641d78e1d06fe26ac2a182e912c22fea1bfc355216e050455e829112c60c7410c83af1c3a150c0ca814710f201c44c38bfb136e44c401388ad18160dfa5fdc25304962fea1bfd0b702822af4148819506aa08641c889b702ba0dfc3228f8d0d56235c2618950942f285c5bd8291028201fc10c86cd032a4304055819506ca0b9c7898337143d285e5bd81410d9a285a719c063233e287a50bc07f142e177c0a04c71a2d231c2541ceb71f99285e5bd81410d9a285c5bd807f04322a0c041819d01120bdc6ce83649507285c03f8141157a114c14884db018e03245bd82191f423c441b2813f067634640f04a1796f60a440a086430d9a065243cc5991c6501fe4458141052221e470181ff04322dec133884700fe0e7c369829c80ff285c43c807f1f92380c0ff9022942f2dec0ff88790282032c053911101a60d4c10c826705223f240ca8e030b96114c541829d0b0a17cc50b9099050e1aac1d0839f1e66150c02d502382820a4440f90e116fa0a2c391800d160521e643c821900fe06b4148908e92331d1c35b407f80fe24641af8f40923301fc7e481411232408c703881f1505408e48c807f16bf07fc50e4a8382820a4470181ff04ce464414e491980fe0a447e4819503fe050410c85cb0ba22dec8bb82671c06034c42391110196114c0538b7d142e4264824828b0da616141d0839f218e1a0c79985431cf101fe03f887986be2dea03fc14100fe3f245bd8291032a099438d91748f27289c5af89188d6b165c3868792828f165c39e868280ff0a447e48195043201fc0d98fe501120674041864309b605166cf82f680ff0a447e481951f3205047e484dd04322dec148819521460ebc132871b200a07fc7588267068e190c456843712c60aa41f488f505ee2c940ae80f10cca24840a085bb028e051453c807f0d6a21e441e902322822a0a851c14116f607fc75882911f92065410c84db09ba3bc62e885cb06a607fc32180c712c635d477890291c3a1ccc85150e580ca10d2870c5991eb943768658e7304d1436e2d6866ca17b05042e890bca18f161c355855720520eba182c2f7004e0c1285ece73043142be40f8af2a1572bcc45050a785b609a2814c3e9093b12748144ef1968a018c77883e8a14738c484dc5f510853f163998fc488eb11d436941278106049a84cc5f121313f162fa86a29c3b1bc48b84205895a02620a0ce1d02820a447e2909b0c8208148518361042d428e75a902d0cae085c10e826f00163c3c255509d95e615f47394fc59f8a050484d912b06c209c284dce1d052206543204ca1802232824d8c659157e26c251ac2eb146901fe53c8a2d0e9201fa84cc37d051140ee32c84849faf10940f04fc59f8a3f5a3c3c1ff0f0d3f5e14881411fad3f1670e82910c823f240ca495d850e0a24006857d043901fe5168a2100fe2572524ce0708a925864c389610a4a29227a3c00907b538760a091749ba32d1c11c4dbf83962c9617b84ad02fd2b560f981b694e7155433649c7963a016a4dfc70f07d1081e0e8820685ef032406381e0840f1c8c2c0866c8283050477d82070c2a3c345394207840e268417b8a7685eb226417a890e92f71a8c1f449118e660de41a04479806e08fa0a0c14103f6387423c8291028242dc0ca8641040e457c10c8b4500c60a440a090b7032a081c0558c9d21320b9a2fecf89016e11fa0a0c14108f3380c1038ed922bd0c5600483d68283081c10c8291168a) (ReplayFast.packedGroup 6 0x25248068abe97e32a5442d80ed1e692ae62ad8b9503f23ac479680a71572151c32088e500b52e561b284178d9a105a5c6c8f7058a06fc0538cfc882f2ae42ad8641191a183c20b82a1222206fc4c48b8380b62df689d854296db23dc423812305892d8e0768a46965b094c62a4b2999fa0b1255fcc7112d52ae67e588f694770aa41f445578baa3f7c7858c050aae31aa4fac91513ea27fa501cf271d2527d650189f513d928e67ed83e8946b0f9c2704a2584ea2d1a50ac6cd06c927c61cb8bfe9287250c608824b17e926c630a8a5e9287094c4a1495f87ce26e248dc379063524265a3823c85ab020c044801684430de43ca40a58d2a1d0405282210db20b5247bc00113bd13a6274853c91e71cf480448b58dca0fa2456c7350e2d213e399909a819b056c74b80cc8f87155411d47bb8b5e3d1a3c3c17b09f51a9e6ce801703c203bc1a246a18a36144c4a8425f84be30aa340c73d0d011a4e350902889ff13fc2808495090919f64018c148427007c10941458b1e051230ec67d09b5051600f81448bfb094475045c3842e08542bd90b0828b09644f84001828a0004456444180fe1a4a1ecc3f507fd0cfe2c386a30ab20cfa157c5f107d105160698001800236b40a28291055e39ac1ec84179db2190452f840392ea26821eccfd900010eb6749913903b10abe00086ad08a2051403f82910c4602ec2018417042e08542bd85890016006411f83d91d963db46f887e5055e170c4278763075a013220bc14505220484201c29d08060a4415388471db21e1c3204403828a00047858291054e100c70c8ce52131100e31e89b885d700245b681e0809741042a34001828a0a440258e6b00010a8677b8e5280030bac78682a1191a3f7c0a2845308a201fc31180bb2222211c6f8864103fe2d2c3078611019602a44c4823d055e00040a1839900b5000630e8001075b094462e42eb8542012c0a2829105d63b643e142eb854205141488847165219043c38e5285430bac0254299854201fc2208b828097114c228814500fe0a4431184030192031c0258c8d075a0a6c786864116f60a641aa84db09ba04fc17b91310016275c4798bf0853301fc14d8731018e032414880bb05320d944ba87bb136e3e8489886a7003211cc4f489f0875b012c7ef8403028a0a445948e331ca5012e2018453028a01fc1488abd116a0a6c7868b7b00960d5426d813f0d520bdc68c9131068a002c788404b828a114420188b516f601fc14d829106ca1eec7d08e93080622d431e8291028a01fc14d845316f60d943dd89631aea012c1d08e1d0a8617f2025c403028a01fc45a829b16f60d943dd8291075e100c45a81451e1a1fec03f87e508e6114c31e8b7b06ca050c14d829101760eb44b188f700c244c40bf8019082e03c402584d30eb612a43a78dff18b923de06389b6916b05145b5829116522bca349c69319b91eee0418089033a1eea2fec219053d11be2d486aa8807051414e84030bda2dac3204403853a05141488b2903fe46420a2c1451ca50a9e03f82a718262e3415b8ccc828b3f2444581448533393489c8a72828b17f4323814505220a6420185fd08a600a489882f7116a32345bd8e730afe0d4c8aa846e916b100c0a28029052217f48988fdf08a6114486f80710722155c3208e210e6a2d840d98b631b8214022fec403028a00a414885d1043905162fe86470bfa09ac201845304e20a64786829109b605147d0864106a612aa0a2c083033a02240a245fd8bfa100c456c07f171221e6321860f1c421b522fecb7b0b961744201829905221144229863d09b6137443c8147115a06cc0d685fc915b3bc41d7487989ba136c03f8e591c4e2afc2c385f51c6214bc14f879992d2146c53a469380fe1a4a2fec19d094e12cc17b446f92c62852201c2990176188c121807f053a034c228845308de3f7c6f8840302863cb405485fd04c20abc30e8001a09a000230ec58b19b917f679680a9014e09bc7a08e2b0056042c7a78da510b5100e2378fdf01a6114c888884700fe07fc32080cb0e6a183c5a589890732100a237c299053a0bae1488e7716f50abe2cf85a30b420f6462f429985323b2c30a8b7b04ca190214cc29116f60d4c14c919f15e638cc80286430b0216141bd8fa505ed0a660ff82910532190442382f885332dec1a981ff0522412484c807f0ba2172c54e88472222032c7cc86d30e460e7c1d08585218e3ccc2a18b950433261c82c41c78d460d020a0c5a90b5a071c5a28de080ff050414c82af00fe24220cac1db1b860b9a03fc21905d60abc85b814105320a440ca864316d607ec1e0846f015e01fc7a6446f936e0ac477044178e4e051c17ac70d0c890ac60359124855f0a6403f915f05620bac15782990282086414886150b9e17240908b7d0ca6339417442b1853205042ef82af082e2df4148819505d60a6403f82191bee02bc15883650bfa115a158c2af082e0bac057814109b60a6455e807f16fa08647d7846f0562052417a446f878207446e781f51f0a391c7b88de6882f0a4414c812102810dc67318dc109790abe1b881410d9a0aba1b8c1410532177c175837100fe3bec7a1437184320abc148819505d6430414c807f143e457c057836d965a136a175c07f06e10a6614c807f22c50a6614c80af0532050403f8df705d6099430e42eb8532)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5de0bb84fa96c713d45b14c119b1203be0778d7a981729e44d085c114ed2ae655c89ac980b17ac1fb4bff876e0e746e24b8f971e41b466c4b95972a334a5f3cce705f633e25b6cb6d17cd1a2632b868897f741241ce902e945f46dc39e45eb8bd63bba1fcc3f920c6196a4cbc9af13e2252a474c8d5135a22c4179899691ab235417782fb145d235646a88e8957f1a7c55f46b78d6e0c7a35fc5f10bda1afa5facc8f10ad2e565ca8cdc97e33bfc7cb4b95880a2e3a565c27f15952e3677d8e8f1e6d1c6e1f4871b19f927de4fb902e90af3b140be902e8fd31fa442b49f782fa435a4e9c07f13a627dc4c64b899bb610ca5c1ce8905cd2db66b084931ab12b2e11a858691732e942db88b8957f0d5c690429f80fe0a7a239c07f08e5040612981008e6301fc3984ab98bfe448a554c07f20a52a76160909c9507020c64e495b857e3a6a103c2d9040d126e24d895a8f8301fc3e0429b80fe0a6a17ec07f05f90c1e03f8306860701fc181430180fe0c0217fc07f05fd246e32f891a94070af48e149e1857a3d7a4aac1e91c25185e30b8aa8910f0dd42bf82bb0afa221c14649518b6a0fa247bc7471f711c062488700912b01fc64c4101803e0402149c2931af1158e3a385628c73146c31c4755872e1d523d1c2510f45114e24b9014854301fc4ef4281982a337415b8b8e82eb01fc5df8bd7056e2d9209dc175050103ce1508d12800300042298647000203cc3668e0681e70004100845301a23e6430789891b4203cc02186d481e700047cc820108a6034430789890b4e368477485dd0b321b5409d89a0800325440008e6d01e6394a23ec63d1f1903ce47b8895057e3c3404680f308fa00041ce89e112aa191a4f0c1ff11ee0e740008895057e3c34042808b011a03cc23e8d9d130e15ec4aa80f308fa00046e389e092ab032426d813f06762e940e5918516492256423911112aa03cc0008fdf191a0d1450181ff1c0615545a388949407255447b82cb03fe380c320839d16d925560008e6d000211f40798847130e16644aa4987950617724aac00111ee0b14079847d1c062a7416584db0d520cec1f48f11002233f24a8cdad0001218616286b7051d03ce0008dad000239b407946a5891e355a09dc6a502761a9e1258c768d4b092c63740f3971203ca2c4cb8f19aa102c66e437f84a630a2150cd0f080e3452079c0f316f504ee1298cf681e703cc00088f70b1202140458d9d08fa0a8409d82f6854323dc729839d1b6a03cc717873b03fe1624046808b2172021482a80d10c863f4c4728acb181d04ee55e8d191ca503ce2c48001065e0ccc47b80850116191c06380c90d4e04ec6ce82f701de057421b8c8d011a01c423e8e53054219043528391073a25d45c880f302fe13e4281837f135516262c48b7a8d6f0b141ba82ca8b1311f400088f706660cbc7658e53073a034c2c4863d07d21e540078ebf1719162647b800103fe394c1ce8db50c82184488881d911a503ce25780f302763cd223ed1770001072e26d81cb20ed11c62388dba871b0044749400180022dea140c281071905ae685825d1979000647b8e2f02d6080422988f708fa021400091970d9a3ac47cc88e5111e1b52000c16b08a600047cc86470c221b3443e400182d6114c6d089551fca000405d8e5320d63e643238b890c1e18443668365028613342ee85890f161adc643886118b11ade8c38c53101231fa23ec16b08a6034a0b5c16b14e9114618c847d0635105e4c884171f190c5e38c90410a7d05ae47b8e2f02d6394a140c281062e0e2a20bc4ef0a850fee2c285f1038311bc1f4416b82d6156c47b8451011a021404582bf05823c3420b888b03fe0e745c484dd09b607042e5826507f6031c31e8b03028e1adc4a882f7152a25224a8c55b22a50fee47b888b171207fc0428a291b8e190c5018399008623941fd494982f6005c2a18c568d6f3a4c25781d9096a004c2538db91f19070626d88f701160214046864703823f7c13580c91c56367c25e8dc11b7d11460b5835f02d61adc069845111ee099c1628dbd153a44441328ecb0baa16ec2ad834709b60ea45c683e91e661a344c38a7921d2248235bc16b082e0d7c0b5855b09b607fc701864101a6114488888f7019628dc135820f04223f4c23e877e882f0d840b5c8f71c5e05aa0eec3e70d921c520b5ce5303ba2e540fc88f707223ac435b8071011a021404582bf1dee366478687fb02d610dc17b815d0ab6252420b86a106fd105e4c384171f4525262a38543082f130c0bd8549152905ae0ee88f70d6e0afc78687fb082e2e5477b81f91d622dac710808d0ab63b5c82a8acb02d6261c35089508d6f2e540ee841716d616ec1a388f701a63cb421b89891f96252426186b70a06016a35bca790e923d4441c8875193e294c35b49498ab6151c02d46a197f631941238c1c83bb25241508b950d4223dc4a48085011636640fc84c31d62394c47b808b0ab60afc3238f0d191a0bdc1ce86410d4a297c54a897502f607724a8c39d03b9252647b8b9522223cb40538fcb03f23ac42ad8c8d0c8223945c146a195720a8435048d79aba3b1c59946a195721a8472988f7057e3c3452f86408d43191c5ca815115720bdc0ae855b11ee02342a380c7086e3f7c20b84d303f23b2c4ba86a117e212bc729807102ae0e4415f88d712a2) (ReplayFast.packedGroup 6 0x18c21d6c5ab07593b4615f8ed0964b0324592484f8e72213a1fdc5ed07f52cde0138b368ca3165c32842218e6a088278ac0bf175514262848a969e1b04540868016985b30b482442dd85ba1c8a6b9c3591ae50c6674482e481df03bc18c4ecb95a60d926f8c5050a3625c2255c2db1e210d6e1ad826b05b612aa48dcd951e6e37c21bbc91b06ee29ca6dcc2d9047136ce84285832111234e24c88d2988736cc46e4b638996117a2c6cdb9188e16346214ab5896612c45b14433816210ca529cab30b822ad21ebc3d7203d227634a8a528c1b0b9c0e88ab087af3bec44e40b38c1a02cc05b83d699273a2c7928eca913b324c715857b11393bfe25f8f8a9b43068c6d04ef186c60d7c2ef49f191ce23ac45289f111b53bbe0058ebe9dbb30b48174edb817e2eba76bc3530cda09aa766c965121632b44b94ecb9d9a0b824bcca75124229e46568a4c8abb292c48f8cad14cd0c9e1938973072e2a6a193ca790aba25e441c883506d21f643f0832710de3f444b24947928e2492557cc93174925f61a98eda92f315746298835195a1f8452d89650f1a292a359c7490d65142e2858aaf0a1e25e2285c50b0a4225f2763c5670d493ac61008a869d4329ec29289689d373bec7628f369d3333642478cd6915f08b416d88ae9c93305412c8cda9c670cbc81b49498192252417b4e31a3463acc07180e505ed2b5656a80ad2141324e77d8e2b1d16324c1704e1b84820d6c11e4ced983a09646764e139fa63cb26ffc94b00f622c26f8cba50472297c01b8434816302c48234dc5803e16541068ff9212536fe49088dd008e268249fcdd9127d36ee53b844711b936e62ca858f1ac124d6009908891e324d44dd804711e118d62e086349b5b41d454d4d858b8223da6bec7330e7228e2632cc651af935ee2f78e209af33d3c74c41a18342151a69ac1a31c9133fe11d85550dce08ec11c8dd10aaa00440098cfe99fb3ecc2054cf789620fa2351c3ed0d4501a60f0903b00d22c72667c00d041e2dac1fb4ccd8e9234d43a486b099933e247424c6d80ce30c20ecc42503b130d622683d497eb2bcc14d4bcb9c4e1c5203cce3f00f12e6e00481e103b202c400b4b2180ce2c825bec98b14f20d2c4ed44758e4611d257ec4ad1ef92bee073879493eb0f541eb858120e525561548712928712c4556489b8ace2e3a03cce0700f10d2624f8d7a849f00041cc4079849e226c7e583bb073a0eac1a4826f00f2096c4aa407980f23c2c1a48fdf0d9e190430781c90c2609bc1e081cd11363f2c1dd83ab1286437c2cd821b1bd2003432a8c5f138d250e1a486470c8232341e081d11b9e073444d8fcb07760eac57e8b9116f9226e1a4824f078207446e7826f00023dd2127c0790692190444d894304de0eec1ce8fcb197e093c4aac00108ad250e1a480791fbe1b3c0008f0b0c82183c0e4889b078207d42a38097171d24fe21081e092731c3435e489b8c1e18447d34489870635e21a4c079157e0d22238cc950f29115e23888b0869301e42ea834908ad11c64d7899f135633dc4a5445780f2175463689a086e3333c66686f9199104f62f58e14808304f402042a5883a016a03cc07907760eac1ce8fcb0002237453a896914f6255441b87851e7a297205ac05f21c901e61b8807904de0d3a03cc0b50b96250c238863d13be432c1348371000201fc26d83bb186a0f0472b83911eba073c0e889f5091220fc2c38457086a0fb403c8149054a2f5a03cc89b127e24ec49c807912190a965e582a516c927d65fd909907d212d467e4471816a432c13484dd09b6087400583c10c86374c0e78eb5207211c24a1c001221102d61a7837080df01bc5fa4041816a0102421cf1b17b50abe1578dae86e300041b883998c8e45fc3204371878207446e781f5039e0eec0008afb0c7a27d41d5894309b6115c1b890cb1b0a2e6c20e854307320fb4421437189b60e741d583c1039e2dac1b88afd858a2fec6c243718b32177451c88430b560dc24a1c3bb13ea0b0486e8943134127d657d843709b62ec457e89f51a1b00042b44afd80fe32fa57dc6431ba6183c57d8afc96fb2df46864afb9c422bea686cd0d1a29368608681970012005a349d02f0d263aa26cec6770cfe161a686cd13080234326ccc4ad01252e6e68a8d13081a2e6a6c4c659090135ee39e8b0485070a0c0494c5d935626bc4a58183133d093e12d824f18b90a0e03282830be9346e0148ebe98db32fc1258c6c9a1f346c1044afb9a2a2bec6874d798be21bca6acc555121116ce71585b29a4303bc18e4d0b8002115a67ec43508ad33e67238bf28c430fa4322862099ef3cbc4aa4b6396c60782660cc1b04ae33025f9cbf304b6250a65ec6450b0d16ce5d883d5211616cc1a14c9d8b5a386a64cc01102fe2d1a644cb471e212216788801311090d3e4d0834f124131fe4c5834f122531c60558722869329344908349134131be077831e98cb111c22188e698bf127c2a3487b8942293a205cc5f07b5102643d84091ab6102c5d54c5f9cc616ba0d0c1ab03420782280c17b0a0131660d3819d03c1315e39c8fc4966715ec76e40958126316c04a48d7863e46dc3ca443988720472352c8d71666124c3524c558f8a0bf24cbc99f132e26aa629c92f1216060c48f4c2b94f629740c18968985306f44a94c1387560b2a1f8c5eb07e1)) (q (ReplayFast.packedGroup 6 0x424305435da16e014c182808d06be05b40fc80011c46274c6058cda860b034c0b6c305018e014c08581f906ba05b418280530e37020c0448a3c82db05b4029810b05ab1b2c555416d8e360c14063805302a226dc16a8c5900a6020c0638151148602340b68089007e43c41af8e6b12ea0a6c4c5471b860a014c06380830112042c0fc8a3d06bb3a5c59b42d582a20c1402980c7136e05b416a8a9502e630340ab800106be1c6c268835d0d8a115409e891a8e37014c182808d02161c6c1af80011cb2237a38dc2611cd50c1638d814f0609240e53d85fb14ed209e39a87148e37014c000910122222b52305ce971fa62cda066c05303f20332182c0530212043c30583051c25182e029808d1c25100e053828b05ba16042c286ab0e350f862d783da8703094c7604245814e2ca20adc59d1795047e6538e4880d3098415e82e080a742dc029811f00d200040ad85df048a097c1608fdc80a70914029800102b609140348e2f08560e74482411f81a642dc1228053048a01a408581f9000211541f08a1d015a022c08f406d886a01b44818f8c848b0d8c12242a38d8a10d414a806d070109160348245021638bc806424580d20a8c12282c11ca50916122815103f22d64000815b0bbe100a151c1f9143a131c06583550e5627044c4424580d2091488882c11cba09d403481d7048a444415e82c1021600040ad85df02ae07e426984551df60d5471788c31daa425c2bf80411a423cd407686a50c160a8a122c10b048a09d4227800102b6177c0ab80691c5e425c46f424583ae00040ad85df02ae01a40858245104e392c2b38e2f11bf237c6058b6c91bf177c30589a515162a342fd8fba904f00040eb8245098e042c0ab81f904ea159c41381d711bd09160fc80012295056e0fc8fc7129e02b405580a9014e076c0eb8069021607e4000835f02b6014c2698245005608447058da51bce25841378e93103e2b024b0c2411c5616d442d424584e2091440f8de701ce35dc430494f80d23cb4045808506be28f4085811e904f1a94537460b94a626ea290c8271bcd09164b0827080d342dc5bd806903f205441228029040909160fc824504ea388c445852108070d546e884028a43222c00085de848b222c0348e6b0002222c2ef8069018e05440fc8355095a1484122844f1cba3e844c5897515863c9c771452180d2054417b83550002222c2ef80c7021601fc122844f0ace3e84290897515863b8c4e783848a4326ec4a7852119b10916034815105ee07e425683550002222c0858fa10bbe11543058d9512362b0c12284f310b5182e4ba8f890c151c2653c89e713ca2c444a9406983f201a42688a1c80d338247038e09098e034c2b380011116177c0ab81f9019602b405588472222042c000898d042a085c007870900d2016a4c6c1f9019602ac4fe8975131a412402d498d853a26324fec1f9019602ac88882491ba10e161c28f8c93f71c2c7c64385870a0aba4f9d07f1bbd237e07688de807f00fc00b4997986634c47008d2e920713dc1fb45ff93f217fc55948df9e7e46dc81d44cf8af6438a1c0c4f7180901ae03583811e2e31ba0fec9f313f227b44fd81fd13f90d666be84bc822302cc74d410b82163a3c0418089022228f40858d9100020d7c0a88e8f0216133404681f9033a2a0c17b8ea30876274c66a4133939e0fa2085c0010216133c2ef8e8f0266237c085800106aa38bc029842b1dee0e744cb422f8e6643447b2413391be04cc74781f91206092446f410b91be04cc0fc8e8f095a00041ac8ebd021608bc13790cb1921237e46f8ed2932f097c482c9ad135e17ec4cb46f7920a1bda46fc8df16f5240e089820491bf07e47478d61058200041af88df1c4609d46e88ef10805237e7178e8f00e20b0415f8001018e10dc1ce835f099a26dc778845502ba3bec46f897512361f0c27b89029ac335840fc8e8f03ae1334055800106be3bc477b8dd112ea182a6b0ce8f1ac201844db4d6183f2130c4db8151099e358415882f90b0216143558a1e9ac30d7c7478ef70002133c2ef8f0900163b8c4ba8d609e13026474749c384d63e2485749c18b02161435585ea8c1726644a789c31382182c4c64e8f899a38260fc8a1d80022872190c3750642460a6f8ca7d1be2164c6b84df18b2a29f2596c25d16591bde4bb851b15351bb66f886f689f33f54747828d0dda13e26c3d1111c06374246fc3911356237c4a5460b8c161f026b0cc0b0e62262a549c9fd0a1a281237bc9730a1e2a4a312c6250ded05be0b78d871ed23012694c1ad1d6505f6704833302f9230e014821a912f230c4678695112e232c87488ce9a0732a402b8bac85470a8c6944ca784ba3c22151cd611a06329c1518d5e9e67163c66d4f2f84523e22793c9cf143d34d604b80271a693c9660a8bd3204a32e26d6cb1d09f5330653c891313ce32b44ed4a5f9dc211e417145058a0a36b2455ccc106ff096c1bf48a99152146445549518c2a275a08ec027023904ee00a813b051d0cb6094832c8a0b41d42828a96920708ec52f8e6312a11ebe3d789030a1a241a482c51920e104360868552864f29e4766855d064e0e5c3a48a9a8f5f146428289048a27144c544851f1535144e289851915190a0603f828085470a8c3d74db9806e36e278dc3a1210d081e0eb820685bb17b416e46318996) (ReplayFast.packedGroup 6 0x7840538ea3143a000440f905e805f07fc041802f143903362f8828a805f397401780ef019a00ac10e857d0106211c88881ff03c226240298ba700b503be1358083108e444406681ff06a608c40f040cd9ca600bc02980cd0752046a066c0cd0002020c5af40cd810600bc06680532222211c10081e1014e02a47868e7f01d22e9c05380cf2222271a066c0832222211c10081e101523ac4067800104d60b1412289cf01130fa419b8e4c8107394c017824300a606b408d91a3211e045c71880e901ca038c16081ff073a38bc751887b010609940d68053211e0b0414891a301ca03a47c28117000202ec21d8e93174e36b410c8176810707fc7518e2506a6014c135832714e6398c5d38dac805f00bc7294041a1860b3c62a87a6805f033401781ff1f92032c50e8001103e2624395402f805e03341328267068e00047e48353103e010472c83a11b5e2fdc0418001103e36bc1c8807100a6137407884410e11020e00086bb103e39644b181ff00e20e4402991a71c42268c041884b0daa01fc4ab89f9122a0c244f640838ace3ab445a80ee808300047e4881f0d7607fc041804104ea28a47088e251d461c8c21d88a113bd010600080c708aa34844e180710722014c26d8041024e0ebc70e854304320a7c384408380023f2440f8391234e020c7088a4f1c961c8c0d989a3075e258c6ba8e1d1b6d020e8d380011f92207c71086bb048607fc06391a7075a390405d81c10112020c4ef807f06ed07062b383af12c61c7c077ceff090e3b1c537402f857e0234042808b019a0994133824300a6000436686bb06a638bc1ce831b005e137426d8d9f01de09d47088ecf1fa503be00080ef08a900be00086bb063638bc5fb808d0116469c4d1802f04ea28a47088fcf1fa603d424a8205038100be8d38bf7005d0dde2a48376805f031c00089a31c5e07fc046807100a600bc26c8ab51d8e24945468a8b12da29842fd87431f7d00be2b380c71c82023414880bb094e03b479a802f1d4229f462043778fca19f2102c47b0a89070632c865d038105de62687c71be103be0638204819b03bc06981771cb205dc077911f019a02344be850a82ef394c7e48176864f09d40ff8e251dad05de1a980ef145209d4066826b08ee0c9c0ff83a11c4a3b5c3698a730b6a1c3c372837704ea28a4751826b043e014c000843b02ed11de717832686ef09d41008a4f1c9628dc4df43279ca60c9c07780cd04d60cbc0ff8e2506ed0dbe2f784f11c290c9e1a980cd08ee03bc1b78fc904d6087c5148275068e014c00080bb03fe39747128ea30dee25f47fb843b064e265a1b7c0cd08ee03bc7e4827504d607fc72e8e25168e25f41b7447786a60e4407780cd08ee0ebc0ff8e2504d609d453986f101a202b40008db688ef03bc0668fc904d628a413a8f3b00a607fc1ce8e251c223b5c5a38e4d1fa6398c07a847708f6136229bc0dd041d142e00080bb1402142a035c33100d60782077c1ff077e03bc066826b03fe25f454384ff0b6e456c059913320860bda118c20704570a744ef417799821bb414f40ef81de033405d89df00fe17fa077c35303fe033413580ef2222380c06582cb168e091472640ef83fe0efc063835303fe3f1c066826b043e0e74077859d045605dc21b860a82ef113c2c681ff018e0214045808d1c5e3f1c13582430ace05dc0178013168e08c464c86a30a6e010c29c46a39d8e129c537422b857e08ac27f8f131fc23cd439c8dc88c17014c4bc45ff99b630547008cd08a7337f460a453789ea12c479584f482ef3cd41208e4d01da398c6bd817686df022c042805309b6367c79a82410b6a0dba285cd5f1cd2311227fc735168a3c4a041c083024e367c54a42ed8ace2a82066c0cd1ca508166cf80411291077e72e84dc819b077c06682c100020a845008cdc83bf0334160802905da3ab45b084ff094e081406380c901da39641d088b5164a12cc0ef44ff819a0b0401484ff040b28a40ff8e59040913fe06680c9018e0bb4739857f0afa0b0401480010a6e113c8988e2105ee3c0c27f86a51cb227e403f850b0bfe33ba29bc0c900a63f1c26e44ff89663cfa176c0cd058200a40d9870f09fe14d404c805f1c22033401482c10132098488e913100a60bdc1a98ca109720fa430289df12d2000429b81e514ee288c1768a748a6f014c000893d0f8224ea27fc4ff145203341608029036607fc10244ff8e1e033401482c103663c1c739857f0192081489889630ace14fc7f384b309fd122606d820e88071bf46f68cf487e733bc37d8cf083f3156424483e8819b03340ff8e5d143907ce0c28bac819b033488881f90a6e07ca107c0330ea100d616780350a7107e6888884703fe3a8c0658e0306a63f1c06682610c1607e42538e05143a12fc10780a7075e100c70e83f2841f029c1078b6f07e70fcc39541f983fe444442381f88c1707fc06580a72222211c75180f107e61cac50e435d8ef224dc0968930860b0b3c65441f383e628720fccea301a60004850416d8bd62622085c6a318ad03367e480d32222014c26c84dd089e080406580a70ace1cac4e383a311ca11ec4a1404b809614fa029c053021607e40b680890c16014c0b6871b019a0004778416d8002033444585df0d9a014c8808847014e02a46bc40cd82da014c08581f9060a02241ae80cd0c17))) (q (q (ReplayFast.packedGroup 6 0x29605286410c263b4c4458e6d136221cc4ba8ef70c8e00047f58b8f03f605045588e3f014a1904309864703be1334830888b1cda26c443990b7025a19720a0ce6d1116029432089b110e625d41508f6f0c26337c32390b703be04b626691350f15048e6c9839d012d02961938fcb1cda42dc3748ed3073a048c03680a5098e222c15f81410ff6346c00086f70986151c3508456814b39b4769888b1c7e42dc3748327073a3f2c091806d057e05040388a790b760e441a38001025a0bc4052412d94f2000421e832b0e5a1cbc3028643086e04b453188e312de3d64547412d94f21d244d588e714ae25cc516812d03ce0bbc050876f02c6299a3a4cee703d207bc452432b94f222743a4854f0655050630a814114bd1d26531896f151e0ec436c816317090cae53c8741065629e43a0889d1fe641ba195c99f14960cac510443d800225dc54d89af14b623ac54881e70e923b9c19584371bee28c2091c88b068901b60368123064e3b4c1ce86e9216e29e44458e6d000202bc22680a5934229ec5268a6d14ba288c10d80a480db048c4458e6d0002077c036891b1f122e5410dc9a114460bbc46e406d8246077c31e8327216e222c20e806d0b32086c72185dd199e191467d843c80db048c7698327073a39b431e8fcb111642dc71f81fb058a01b476e47c7985629d221ec5990436177400785a9155a216a091c88b0c8618446fb8ed3064e0e7485b8e3f03f617742cc82c502a2048a193d0b7111638fc0008e7713be2dac3e38df71ba60c9c46e843d14d91f1e76990b7111638fc73b89df0dd22af47768b6b00fe39b40fd80010c7a239444f8681154224541d7831b0512060464e87c6922b00044728d93012d239631e8e3f1da639dc85b888b157a277c5b58e6d03f60a74158828906fa0fa42378135194611d405b80af03bd1ba656989df1c7e3b4c5698e770742396444590b703f600045b586e91cee0e8472c80010c7a18dc144c289051a065459046e98c8637dc5db8637812e0a7228ac027035a3662279cc3509a513a627483e8890f0004477406d96d62af42dd81df068e10dc6e185ad0ff618dc6dc891b1b2a2c8437484f31bb201b434686ab02ae130c3528a7912da145454443a39afa2392076d01909ce16141d18487217e03b2484c41d04e91d462cc8750920b303465848f5929a425421a8733158900ee658803700763032472c69909b5237e25c88f51ae611ba46bcf4f1e1a13721c6c38d15fd2316363814685ab128c0ab82d502350d060ed834108f11de678880788807100c3408eb8880744f470643f39dc23b8c3bc824086e30dc420183f280c30184450c1ad03460efa030c061012d22361a983ba90f7373447347eb886a077a030c06105820eea030c15705823644759405f9e52017c0308c31022d046625081188db740c4147430f82d21faa0b3c6db061e059a425ca990002239a3f2c49520251f1e4e2888d1e49019e03382dd019a1382059c0b31f2d0e7e0b8839f03711f066aa8d6309222fa22f4cb7104a62e2a0f9c1f317d105e60bc8e908a47471c4a544d78db207940b185230bd1071e2f8915b09ae203c0fc81c68b6b16642da42018e661554100416b84b605aa3bcc5cb04e1055612f85ad17e5053e0298155029e36623a8c26321491c8e2cb90448b6b16d42ef45958b2a007c12b820a8e371e6c3e283068e1f1b341dd470984c63bbc78846f184ce3afa369c4e71d891a8e2cc82671c1d07661678998834f069c0ec8c588d0323140d68153029a2bf233ec6ff1ab9197612e8c848ca336d483b84508c6f2d1c72346218b2e1b1c24f85ff1609182e5d88ba5101517362e685d3179517fe385873d197917be82a87148b6f00cc1e7410984ce0422267c597099e17722daceb700f116762c98d0e8b1b003c0098e8120a1158638c8717099e166c713455797d22f942008be08a8b2a8479240e381c60bda29cc6cb0e49142e029802f160513c672b83ae897715fc2bd8935210911562cb83e905521a0219ece051faa0cf21c0c0531f850d1655e8eec85e311346e941df9a1611520bbc3610aad052e27f8d86822b04a40f685610295027624c8ffa805f00bc0298027222207fc4238ea302364174013800d0932271a017ce59022a02747e48685005d0276000802b004e077c04e81770bbe25d20bbd11103fe032c70189090b0226241c08b94813b077c013802b072602740ff80cb001e002c6c881b102ee2b0c0b6805a82ef000472c8ab900a60d9488881ff108e3a8c701834707220e7c0bb88d7053a0d144c989950d1a12ea0efc02700560e4c0ff83571b26361c0bb829d20ce262a04ec027022a000401583932202027406984371c0639640ff81df06ae364c0bb829d13de2754507898f141a1d0c2fd863683bf014c0ef802b1c0607fc0298001174e0e7c1d48177053a27544c78a0d05e22e3a23bcdd509462aaa20dc5eb0c4109e62f3827885a70b4c54643ad8d3a28ca1bbc5ab17110c9e855841a806b169401a43099a9e34fc2008d4c853f00048bf410f8b5636a2084c26300f1005e0878109002e3d4c63642758ace342c85042458d8e1942118c7f31a81081648685251281080619b823a8383365448d8943097905de42380cb01561b4a099c3370265049e7c4861f1c8903be6398ad11949020e7e4802f810600bc888884703fe) (ReplayFast.packedGroup 6 0x127c2b38909095e09d421184b5009223e42128b72809327ec84b4041895e412a010cff5001e435200dc01b00da357c66e825d1341006e0368d5f0486098463b80310b46006c00e804900420b3457a82248043010465480490036007407b806d1abe098463b85a30062337403f8243004234ac39b8bad03e601343ad87610ebe369c3b987691f26020419180591a8e30b40378ec50422381419e8d55215a358c24f8538808301240368d5f04c231dc2d1803119ba090c020404980da357c1308c770b4600c466e8243017602fc0618bad1a9e012463b82cd044a1e9c3d8809113c232a2048c2cd19ba01fc139882905c62e446a34049817e2eb439b8ca9059e288a00dcbe905aa2fa466e80211a56358c0418061175a02fc00d905d1ab61c6438b401b97d2020c0308bad0036337405f809100420b1c015826118ee00c403f8243030203fc38c853b1c9e351c02c80810eca1d9c3a6875d01aa40fc02440ff99ba2fa40418061175a02fc0108d631a560d1c47586fd111a0d7c8078e5d11b2226453c811511cd024666e807f218a020c030910f1759008601082bb05423372010c091175a006c6818021030201b46af80ff18ee098466e825d017e061476a8ba5065e34ec682820f01b603845f48d55005636920c2c06d1abe03fc63b8cdd04ba09840488bad017e0b340de8cdd017e006c0c2804c837b31543af40ff81222eb40368cdd1abe09442d18031195202fc02040918042060477b82c121be00a413080830122337463b8a03223a01fc65482cf13a10086010826118ee00c466e807f048601b46af81bd1ac6437c3658bad017e03fc15d8953170e00340ec87ab1be60b344ae828b074e326a0ecc01b0ec601320dec02119ba01fc1308c7700da357c3328083037a2eb4160806100522fa40ec8ca9059e2b3c3d387b1105245e46a341d99ce62a744ad8887059a0d9c6828df30f4a44120dec0210cca020c66e807f04c231dc0368d5f017e03fc15d88c081ff006c05f807100fe32a46818acf122e0202010c06d1abe3bdc5d6802117d2440c0158e4305220aec66e8e391952340c05f801b01021d946d38811159e31dc25d8d0502ae2e9c04e8d5b1aaa123481e8ffd006612a445c8d3a804303fc68280db1dee2eb4010806d1abe06f415d8217042a15f42bf8e39001a003c1468367220a1f443ba87f71bca04146aa848b10b612120dec0ff1a0a036c77b8bad004201b46818cdd00fe02fc04087651abe33746548da7159e31dc0108721030b00cc59d8d3a81ff3bdc5d6806d030a085c4438ca91a06337403f80fe830b3bdc5d6806d05220aec66e8ca91a0603fe0108d5f04ba02fc04087651b4e2b3c63b86611c6e355429b8d3a80db099c3788d1b0242002c0078019052201b45d681bd1d2a33746548d03017e02043b28da701fe34146d98c7710fa227207fc26703b2358c68d8bad02420a440de8cdd017e1bc400c806d1d2a340c040876b0ee61d943e5818501b62cac07f8323028628520ecc267024216640de86c907562af434141bd84ce346c5d6806d052e16640ec81bd04421b2466e80bf1296229435380011d5d08866ad8d2b1ac61c6437e897683b3099c68d806d0442076400086c9175a337405f88a51cb23992110c2671a362eb40c2806d02420a44378801900160a5c6b18cdd017e088463b8f8721660c8c6828b2b0ede1f443e0876d110a0202110c0bf0496252c5cf88b083b3166413386c911c501b60368185852e0762036c26702421bc400c800f1a36166435186cd044201b474a81851cce229c75b8d1b09122e645c0824b134112260c38d65196632046778d0900ae092c05f8488830b2eec6b38cb719ea02fc0198eb7190e092c57a887c80db099c68d81850d9a16642ef8abd16d63ad4321862100d9088636682670b323adc33282670242346c11082bb030a01b436682670bbe4154472406d8d9a1a8c1338d1b0bbe159c47e891500da136a48ac4c316a60d9247ec6cd00da1372110c2671a36048416386650d9a1a8c378800f052e177c55e8b6b11ca0884052839d07560d94379833b230a136467d872a91cb1b34322872c91c73b7c47e85d90bfd22ce31e8146914f43541d2873a913b1a8c69d48859a0601643698d4690fb00cc2d2824b218521ce3158cf0830b21cc0c48185176921ce5d181871a65216e25484af079a34ea3c4c0dd13e51dbe3268eea8e933704607472f8f12229a38bc6fd18450766366859904ce177c75b8bc90002099c5eb824b116602fc5b48717179e37840ec472d84ce21f238bc2671c69070e0e188370f0a0b5a21fc43f22811bde2d68e8a8dd3381c26e41198ace06cc08c46d79c4e1c5a0d7c593103620443d08865035e0832345c3cf0aea220a04cc06303660afc04c467b84ae400a109c0931066025a0d7c60112b1001680180050425053e06d864d219104663888c5e81cb03942a3853f212226fc82040e5893e317c385862c81c7009c0d7814f023203940719056829f06bc013814e8cbb16443258491210218fa317ce231dd10c3e36f830e86b70d6c13842838506025a302c8850ff5115e1d48bfe888b25f4138443d804e36821a4c9432075063e363834882cb14743a581650dae1a2c317818e865719ec38943278dca3a72177cf57030620dc13987851ec20b120a0c44508862374096c00114ed)) (q (ReplayFast.packedGroup 6 0x2163f68b1a80eb04c401c856716b62d5c2c885470dea01d4029809701260a44032806316822c8c3f8805d0fde214c07240758262159c29f85470dca1bd401c8b5b16ae16442a8854d00ea2d042f280b900aa00441f585010fde214c04280970522039684f8602810b153c2a580c910ee021459384b300fe284205cc1310ace151c402803880eb04c401c8567030900e65808023826201d401c8b5b16ae16442a6854f0a962d0401180b91692192c232881b10261f3c3db87530266077c20e8b3d050a2c7c0728ec515ce2c8c83b85e721ee15e4166859f0b4208ec1318b5081cb01d45a0813316b62d5c05c81df083a107c2108039081a2d34011854b09da185c09c852f1b2e260403d88ff00a6039209cc40d169a153c2a581390a6205bc57689850bf601ec5758001120105be59e8b4908ca204c3a9854f20ee05c40e783590b3205ba0b8c285163e153c5a38f8702df0f345a84139969211944098753167a0a1458f87cf0c9616442a7854b0a8e2b6c57290770df617dc3008b390af2282c15d81ab0b3e0b94336413396ae10342b38b4c81732d5c05c840d169902e603a8b41007215342a584e70ace125456f402380ea2d0401c8b5716b62c6c2068b4d00462d2427380b902662cc205ccb5b16362d5c01c80751682008c5a4840d169a37bc3ce885909ce0adc038854d0a9e152c84985fb01722bbc57084bf15d102e627386d3058a05c2011c023035e119203ac40516ad00e62458b5b16ae02e4124856703be00e45a48491161a2d5c2b381df0072152c12589090842107c0cd8c31202e200484880e5097a04e403a8e4f153501d60d88b39057241dc12580710a9a152c591807515e228641f782c900560eb203ac54d0a9614cc7b3885d02de2a9201cc5670a9a152c12584e7049a1b4c210853d0a7e00e45bb8b2300ea2a940d5836916710b4e03f8b26850b15442a78702849309245a640b984922d342b386f50916153c2a582750a7a0a14273841f09d60fb454786f50ace151c29e8275017218b2142cb57049710145a04249881a2d5a0fec6590b0d067e591805d168105c62a8854d0a96281c2268a12827712bc09d40918b56175c360915b192215442a5841d021e17ac1ea838d0016161c25784c50836198c504809108a105be1b4803882a3380c76a412f8a5e092a05cc17303e204d4651893f084a23d2004cfcb025e067c226805303e2133426381510172159c21b80090f7e134472c86851d8e05bc124839f13c604f479b8170827b38542c0813c82df1efc09781f1098e05442688567036e016c736816e827b3854142813c833f04bc02980a508b102e61c78d89084e116430a80b882a304bc2b387bf098e13340f8805302e610b4194819f03fa05444db84ad05a640ec1d4858c85a713ec2108dac83fb07c41e0419f8e6a2e4436e4171944e29841698a8a825f3e6c097807f0f7e131c2668e591f962a4c6c9824903f904be26884cd1cb204bc82d86d51c2a1622097c4c7099a04bc2418481002a16141fb86d4825f02943df84d1099a39643c58cf512d62b5a05cc3c50172120a004c1f1098e05c40978e590a5a00246c9840a82e304bc263852d0f7e13440b8824902dd05c6097819f0e5504be26381f11f9e04bc0eb8425062904be2638fcf0276133472c81f102e207841758009136e04bc211903b09f633f20b8cfcf098e39640b88173081604ec02d805309773f2c71d449d89c22daa244c88f0c85121e3a18fbc890b2d1c827443980a610e401380ca888b000404185de8877090c2ef80fe87fb3d942dc86d687bb08d47e643c792f635d21dccb211c310e9e3728644870322ac1a2cebf00161de219ec6cd00f10b760238924853f35ac6278bed1cde35ba14bc07f183e0ad4679428d97ea0a9a145c73309390a1e243843a84cf1b241a24251814a3bc2125ce9b03bd089659983c684433bec0ef420f898214820f9c6151c3e194c7a241d98c2a257a0b5c25f057605aa0deca3b0c81062e153818b185106165c880e4827710744fa4133892a1f7208ac0a506c903fe73d825d049631d2066c1d708422a7a056c587051e1bac09d40a98b321a8c2d582630ea2171477e852b1d6e36545d284b51dc2071c4dc40a78f920c1a048c27b19250206325849101ba41f2036cbc5177e18ac5e140678d922332018c2910156029c000844105ba31c4066803100da02041348067103d020600080ab0522110416e8c71014e0334018806d03b6081c1328081101a207a040c00101560a4422082dd18e2029c066803100da099414381d1077100c614884410156412403f80c70062020460d403180fe3ccc148844118e2160403f80ab018e074405480ad012200cc0188ce318d211143174091812202a2056c29100fe031c05d80ff015a202463140ff803e02ec31485fd01560a44824807f015a0ff463040ad98e2160405580a7019a02b40e880010c5e081c09982708153029c05580a90522110408a8c710b020334143807f015a000467982b519960dd407f80330062338463383dd040e04cc6f34115848642a44ba40ff8176200a048c0bb04b2200a040cc2107fa3062036c9b90bb1016614f845e809b1a5435940498ace127c13a84230092134c26a86c70c820e02024c275084624242b3849f095e12dc25a804911f201344ec86c71f021af4646845e809b) (q (ReplayFast.packedGroup 6 0x17940308c4100b6007c2c9825304121e5c3d686230b3a1bd431e800d00aa004400a806320023ffc3c38ca5096a09e413b83e906ce0b3c7308c731bf60f5c3ca8de6810b100402040618d4604242da40418046016c01185ab19a6018461d8253008101862dd8d4502121772020c0410046334c03f8d430b56456c31e80010c46164c00f82090b3a1e742bb85e30fe221640308fab00ea352444087f30916350425784f280eb165c21740619b4601760ce81a68083008c6a186f50df222cc6a4403f8df22812011c10f083a00442a484b50161002601f813100ea002401f80230b2e16ac36385d70002022c063863d0e7a161c0208dd7101e043c85d800b05050106004803f0046165c2d586c70bae1c9c31e854d0a9602e425a877708a900fe0718b3c8013038c59e8131011a0184011854f00ea2d4458d8b35169a09640048b49092e12bc02090071d5609b458f813716620c944da400996a2018458d82590b1e023459a809d161a00240738b31010a4084815400980462c34251808b004e2d440308b1b04b202342a5902b0f2e1fbc408805d010a00fc59880ed04da2c2400489aa813b052406e848f2005023603080230d9604c45a88b1b00ea0b545a68b0d018e2d2404e881b0f420232063c08b004615442a78497095e010455384d309b2003c00a844f0012024a030c0c716a2022c01190df167204c403080e3167a01d45a68189164e01fc08e82bd16462d5c2f3858b0c561bfc30187e9073504767468952818f022c0118b4300522c5c5a88b1f164e2c8c5ab862b059e162c3d1406180c22c32046c2d30a8100f601e8013004e065c0d18b9a80c3022c013802300c2431402980c9018e02345814119803e091c10440e381c62d2409883c916ae1d3c4268023092e19542a7854b164e29fc5a88597048a04645a08401169a159c13a870b1576376c67b411981160dbc011849702620f240458b910e9e21345ab8b2714fe2d4432a86bd2011038e0118119161a128c07141198232037423388130ea60a1458f811d0046165c3638dfb1d6e2d5c59a826302922c6c2c9867a823b15441e58b50823304c4011854b0916038c58680dd091e2d342b381331662195c09c811d0ff21fd400e87a10f9e11b42b9811916362c4c59a81491255046608c820c8273122c0718b0d0262123c5a681331662159c06e85510a9e04e458d81190276009410687970e9e204423685750b6d04ee2c98b568233008c098808b02322ce415a8b568273008c32b854f0a96166c34384c9151d04ce01181310116122c0718b0d091e2d3408c8b3901ba193c042881b10261f4c3d0875306260da45918b57023a014c4f08b1b004a164c6fa411d8262159c011854f079a2d4436389d881c704c423083c30116038c08e80851036204c40a87a10ea61ff402e8133011604c40718027004615442a78033079a0f3c5a8859f0e4e165c36382450bae137426c8c51000215b46cf85148267022c2a8854f00a6055c0308b35163600cc12b801f079e15c4105411d8116009c07b80230a9a153c2a58b311b16039c8778b0920ee03b47ea800915cd03b6045811d1619039615d8efa817315442a6854f0a962b9c2268acc816317ac1fa409d891e119a04cc597094a325a048c52d02e607dc0db408b8262022c2b3854b14e9022e1248b00810b193c070846c80eb01240114039812605340a984ac804704c40118b5b007201d4042848b16022d5c5a68493091a2c345a48061163602443cb85951ca22cd40458b3881231d3c048840116810246074802722f22f5409d8553167a0a1458f408b82ae433a042c0750072008c5ad854d0a962c045ab8b4d0df210045a0806501161e5c415852703022f540498097161a00a414880848117008c5808b5b16ae00e45a684011682019437c80750a9a152c048852703022f540498097161a022c014829110da2c6c3d087ec81232d6c5ab8039169a10045a08023160201d4418882f0f4221ac045806117aa06b404e408b96b620442328b490e9e04c45ab8039169a10045a08b0d011604ec59e408b8aa2153c019868a80eb01d4029803900462c045ab8b4d161a009c045809901222d2204ecf73163502665ad86f9026215342a58465102a20b429381811c610246029809c811701d4098802316022c3406380c9091610e203ac0750292014c0008b57164e022c5a8862b1259022e03a814901762d6c5ab859100722d342498131164e096c0028b1b00fe0d1c00087510b322c7c601875b0e9e0a142008b3d01222d0203ac00100722d6c5ab8b4d166a124c0418b2700ea2d44043c6cd088901d62a7854b0c5609744e689c9097e272a02ec06500c6067a01ccb5b16ae00e402e81b316721bec09880e3161a159c2a8854d0a9e152c593807f00ea021c0478e5915b22bc457685311b3e2b946068491016211ec5a440758a9a152c509853314310176098803901c62c342b38b5b16ae16442a68075001600a458d80990a8e1bd405c87970f361fbc40888550c7e2d240768b410bca01745918b2700fe180c311862b16a2400413a845f1e6e3e54045919e81732d6c6d88253164d0266098803901c62c345ad802916362d5c2a684950cba2d2203ac1310072038c5868b5716b6153403a8495169218fc40d881510221e843fe886517fa2ce404c8b2300ba2d0478382910582) (ReplayFast.packedGroup 6 0x8243ce885911022f743cb8da717a6159c31181df0c7a17442e5805d113e0afc0d98bdf179a3bec65885e710fa16745e386f50482150c407810b07d100ce121810902de122c24a849f033e029c2b3800100660a4403f8281113e337466f81751ca2331a019c0a7004a067c2b38623048604240b7848b092a127c0ef863d1c8217442e580c91ac6355c06e80331f62352402e85e5086a167406686f503a500ce0b78495093e03246ab80dd1ac6090c245819f0ace029c31185d5021212840128e41041205d43cb88110f361f140ef863d0ba2172c48484211a7a00cc3a68055102e0fa408081a909be0fb40de846a8203188c76d83068193090c0b7848b092a127c0cf8567014e16ec31185d502120094720820902ea1e5c408879b0f8a1e7c3ba863d0a0617442e58001019207dc4848d37006604f45d480bf02020c040a18149059a136c30e8693058a225a09ec19f0ace188c12185d5021205bc24584a1092a127c05381df004a3904104879f0eea1e5c40880c903ee10846aa863d0ba2172c032881707d206a41f6813d0b0e34442ac819883ef05bc24a8d55093e067c2b380a70486042472082090f36215431181df0c7a17442e58d410bca10142ce8f2117521bd4692805d036610d40eb899082eb1e7c3ba87971022009466f80c919ad04e6148807f02ea227c09c41bd8c92161a0d4c06504860fdc2f185850b3a1bd42a18c0d0352237a09ec4ed07da26dc1d1405d833e159c0ef84250b9618f42e8800100ba06f2064c64b1bba199c6f284df21a5029e0848c15033e18f4084816f0ba217542e581f700fe127c24a84a10916090c0008bc1187e311c06e80c916ea02fc09e80a7103504f631d84df1d8a0b1446340a78c46029a064c4a11782125461f801d1212127c623856703be10841ef84370916140c121807100ca103c40b87ff07d2209410584db02861e2400e83df09be3c7c09e877101923092105c065102e0fa461c841509522d4c35c84b9180e3bec6068463196239345fc41f780fe067c2b3863d021205bc24f8e41092a128424585d10baa172c00086231d822f0461f8c47188a30ec32580dd0bca07dc2548469102a21543018f210dea30bc44f82bf0366213c20b41f797820374325801d1876159c0ef84db037a30e421a8b5d04ca2fe42d28a410f220f9440c863e837b159c0fb81de80bb12d41f481bd00b907de8ad8425120a3ffa0cfc5d5091205bc36a8dd31b8e00040cf88ef19a9067e29483f0833b0bc4897416f82de159c2ea848905e206720b7c5d502de077c244819d833a16220b7c1f70baa134c2e885cb0c26374c0cf83e9147212d40b786171cb214f20fbc5d10b96203c154853c835f00940d741cb869240ec5238d69096213d2048c2c5053a234428c85250a1a232c4a98091119106960008dbd1d8a0bc440781a4836f1c6c5ce41b1835e06c405f840d19d506c66d8879d10b22e4c5d986f9110615dc03f859c835f36c43cf87750f2e2044333863f0a2237920d6cb79017e30720d5c0a5122624ac16582c51f960e741398c52834f000431182cb058a3f2c1ce8273114a236c4758183109506963d790bb1152146c2928906833f134c2588659160e13a20cec48910f1066e2e885d51bf6054c24441998292305c33d418d8a4a167208bc63d094604362ea88f2802f222c13185d50ba237ec000818d13be005c70384dd09b604341dd83c1162a21440e88f851bce0fca00bc5d50ba237ec0c689df04c6172c37484a10946255470382c50596005c162827305960e7408b8b0f0c8610dc3e3418d85220004201807f0baa17446fd86e9030b12845c7416f83be185c29f4017833206940b78b47164209f400b8b19048105be0cc81a5168e235a0a9ce0703bd04ee2e58597171e016c447873d1d5104de2ea868481a300c406840eb80d63042064c333067209a204dcbe517d210345b3401582a605bc32b8d19002a026c17b80c901d60cc41de409b8e1a1c440b7815300a6293c04d865b026d026e3888153149e014c000816f0e1a195c09d8ddb1d12061419586cb09aa16cc4058bb1041e155404d871e830b014c26d84dd1d3e16bc44983b70b6504ee33c867f09b90056388805b08120e840a9805302de195c68c87111b6a0c7c6e58015163a04ec8d3841d039505c63888b8e82a7054c0b787110cae0e848868dcb002a05c41998c0500b505c60c2817102de381c0c68bb1157e136a0c6c16f0672016477941859cda05ba0b8c71102a610220b7c3a12015054e72c8153074a025a0a9c6571cb232ba0a6c555047904ee386865b1e0a0fe209ccbbf17ae0ad45ee413789b61aa4779400980121892099c0090cd104c60048e3c823b00247f9410f80120632076c0090f1d039e004875881c700243c040c78012211205ccc15004a2f4a058c2df1ab10236224863481173a645e940859d4e13f2040c74b11220e52030cf63012d0176407915b181a150a020c0010b56008c0308085188233642c9807f00b6007c12982090f3e1dd404580411ffe15242798cb1089a122c21e818109b62f940a18002808318f4257808b004601040428cd900fe17940308c4100b6007c2c9825304121e6c42a879d10b21e7c3ba87971022188c2ce86f50b56051c6a9859322b600043118d5d1e42349c02e8f2917ca129c040408b804601040428cd900fe))))) (q (q (q (ReplayFast.packedGroup 6 0x62407380ed012e19c469587ff0fc60afc20881671cea32a2012c017007e001c0198015021239046ad8d630926311412181af1aaa008c5ce87971b4e00940a48d1504ca31dc0a18d63021231142ea888f01ee00cc2e885cb055a161c01a8e7907d217ac2f88d47052632a201ac5d50b96090c25f819d1a7621f41138ca906460fea012c033021231142ea888f0ba2172c12180250286052426c8d15096212bc25982651a7620fc1f48c7710fa161c2f88ca8804b400c06a81ca802b001c0848c450baa00fc4478023002e090c00a8d15029223cc24584970f7203746aa4015802e04240038c45004a00cc6ad803f0baa223c0118243021a005424584971a0a305c6aa8fe90f2e1e7c408877520d2143c08240078486172c0118007006a005c01285d5007e223c086804101ee00cc2e885d5055a1a0a020c6230dea36742f1859c802b00cc39d801518a100d6003805504ca00fc2ea888f006604242e582430c4631046008bf9080e30f40208075187217cc603887d0f4e1f14554400780aa099401f85d5111e008c00b80f7006604242e885cb12aa39040038c41055630046238bf9080e1be461e8041187200d41568ab6806b188c2c38ea90bc6301c3018deb10f9001e019803f0baa223c00b80f70ba2172c00386a5091600040e58e811f96415a003c017048604247208023173a1e6c42a87971b4e009402a8265007e00cc000862300ba17dc053800718e63574693803510fa22ec113804f194a0b34191864d057e34047408320806b00cc2ea8d3900821222003c5f7021239041328023002e00cc2ea8243080e1be406485251aa231e42e38041000e037406d8d3d006a355c6838b4f1955017600b8243021239040118b9d0f3a2164012805504ca00fc2ea888f0ba2172c311859d0aee178c2f285e70ce235246558065191e385461682bf015a203c1e3885680ab008c00b80f700660424121862300aa390402e8d13184e345c42186f9004a2e742ce879d0aee1d5a02ec03300aa255400b810900ba021462082ab188e1be4546408580aa00fc2ea888f0046005c07b8033004a021404d851f14e2357204dc0330d4a17442e582430c4616742f181fc810b005c31182430066008c02a81091c822e740a4879f0eea01744aa803f00e203dc2e885cb01362bdc00180dd1aa6355c37c8565128a203c042405d821201547208079007e175444780710046005c07b80330ba2172c12186230916129c02e809b973a1e6c42a879d0fbe21643cf8775004a052457b83d3000a0d4400180d702be030405e80e70f06022c2fb8525014e064a045c59d0aee178c3388c091a0d017601980f7094e122c0848e410ba217542e58c411802311c00e81490df2053c61282ad181217ac258833908dd0156019800100aa0aa472c8e29012d015601f85d50066042409b848b00aa164c6208407116630f202ac5d5116617442ea8453002e00cc084824301e601542038c411aa605240834055806604246a68c3d002e090c0118b9d0f3e1dd401285d10baa114c44785cb0c46101c02a8d4b1a2209140a480750916000c2f1818c80ab005c2ea803300aa22cc07940558486027201fc023002e03dc01981090ba21754121862319b2305466e80b90b2608243cb881100aa0174229803f19ae027465f405d802e03dc08480b919ba305401180330486000431186f51cb231442ce8da30bce322a01fccd901ee114c01f873b0116335c65c850f20d1015660a859301ee02e4104879d10b2337c37c88830aee167201fcc1501ee114c39d808b1d75008e00b80f7006604242e885d504860004148807f0502110404b8cd9182a33740c08e590b26008c6fd8cbf029243e404e879f19ae1dd42298aa10005008e66c8c2d1df1005e08480010046005c148807f050211045e980272229008e019810918822f04622840d01362dd200bc033021217442ea85cb04860004311805505e2008c00b8a1700f20b544aa8e41007e33746ad8d6318ee223c08c879d0f3621643e2805d1a5234ac3f98d55093203a40e5405d975a016c05f8dbd060a0c0201fce410486017400f82090f2e1eb401f8dbd00b500fe16280cd081a00fc5d740cd99b203bc5d540c98df21bfc696405d8486000431180271a52017466c8371003e10042ce902719a5017672082430002188c447805d1a46007c104879d0f36216442a80a70bc617942c38d431a92196411840a78b3a3c8433e405d9b7a0b0c8bc402380aa0bc401985d504862f4c5f48489003e164c2ab8023041236f45ef8797179a369c43e819b178d015602a809b17d2015404d801f00662f9402e85d5111e17442e582430c46029c2c38075055a255428940a78bc6167437a86f9118a2faa04dc1090002005c50b84031a5220cc7e58f2880bb00cc08485d5048633645e98cdd002e285c2c9801f00f2136c26e820905aa12a424584990f2e1e7466f8cd7102221647fe87f319722c54663405580662e3c00f8033021217442ea85cb0486223c02d84090136077c0118017142e045c20a8f8909b6255472084a90d2608241628797140a1d3c69c85b70b4a31cc63b86f918f100ce08482430002188c0b784a1093e3904053803317a604e400f82090f361f1402a8b67017e0c1a02ac03302de1284053849f17d62fa424a8be30c96122c00f824302123904000819f0272) (ReplayFast.packedGroup 6 0x414d809901060d4c1b0809b0e62007600e86b5028d026e2dd826b07ae11cc03f809b017638048b6409b8176051460a4099800202542ef8c0b0e610256148835700262682048c35706a600042ef8c0b00fe0a5c665408b9b7a17cc49f40558b2e0152043c71d02362f6a042c1e503ce2262040c7cd0b7a15e203ac5810afa0152036c64500a9018616582a1031501760a680fe80ab177400185d6809f16ac020c72300061c9a01ec0a50ad100d607e85170101008e03a80990b5a1b9c6fc4013802603fc366824301fe04845f94013848600d400983b700462b1c01e81d503ae0104827829500160b6c02788bf0455008e0118e5919fd013e6c38c591f4101060eb81d50e6a0ee4172403d848600d400983b71ba242dc242814b1c5900e602389208027090c5638d95006a0f0412f81cd03a2391c3fd8013007a00e41ba831d1dc206d201ec25f1c0e395c5bd83af171a07646bf8a49115500e63fd80390e6a0df464e4039a38226e201ac70f01fe0efc0ff8d91216e090c5638097054e10c2011c23b1ba2266c3e1401185420044121802315920d5c7878f1912660e740104023802203fc01c8243123601042aa804f07560e7473184f7007a05541db8b471ba2052c0118034807b039476a402380462d8c85b804102aa3f2c01180110079013e01c80410c36004407f82431b2a008c72e83bf1ca6074483240418046090c00880ff007208ec5f88ba10486004401c80ff04763bec020861f047e11e46ca83b705462d1a020c3bb072205aa011c0111f3a00e2008cfd90072013c0e881f50406015422f80590b9e1724003801106ae1b0c1db8a3509c23254407881d0a8608641528243086a3a6c42b87fb058e0484350401180aa3f64027820308be17242e780590072090c02e804100f21fec11e869f0022008a020c3bb0b92173c01c824303e6010477d405d8b92173c121805d17e636540f98ba480bb02a403c4055809e080c0e88fd90072090c3668dd3036a31941bf859906ee176a027c6cd078100f677a803c804b0f041dd81d1004900e612180391e16013c07f82a10c82191c76c823b047a183c0038ac91e1e0044430859b18d60724344404f8072090c366804f068a1b341dd80391c0e013c150839d0b9e0004785824317e61fec34f80330c7a23bc1c0404f8d9a0f040e883bb0072173c785824303e61854770804199ca0ba41e081d11dc237dc003843703b20eec703807f0576069c02381aa80730104027805505423f2c85b80610072017401ecbe704ba44da01cc06101fe0154020835705423f2c12190b71ca607fc6c38085144a077c2658a6f007201b453b4039807200f4486406da26e09540364085a09e13fc11c406181fe01041ab82a11f9642dc1218f85023608e402e81ff0156142a02ec05516fe32d42658d7e80ab090c020805501fe017402fca7705f6237202ec3571ca63bdc0a840558082013e1218c8280830a8412190b716f6381c1e083bb149235fc0e781d106fe0aec02081b50b321d4474588d4808335fc1bf80ff1c5623541728739205a16c430c859b0392161c26a8655097900fe38583e8807b03f4490403981fa25a201bc59720f500d65f88238804b0aec170401d80022f440438b7a800f000400e8061000d00760038003004900561ad82c2800f005476c80010c82001c03c89d70016004404a4007802a3b647858001003a32c470d80ff000e19043098223073209d426584d10aae148c487401d9f96007200ac6cd002a054a00ec0011c76007436586cd054200d426584030c82184430a823d05da03fc4dd4035803a00043668398803b000471d807912a219040008e810b92173c31e89b90d8201e4377803508e200cc1a08ee0802b007431e80b50b9e3c2c4dc86c1101e005474d843503ae07446448078806b1ccc14582ae806708ec302833e804b0d84542900e804700dc11b8015086900760008023003a00940d1819716961cd401980791dfa38ac25b8fd680671b3432040258046000402f401d8d36007401e8cb08047008c00084cb0982016477e833d0c81008e00080230026415c5858fef002600741f4800f1ea63c2c72c864122b6173c3669001101e01e407a81f9155d008e0118b0b003a0fa401280030b92173c74986cd1ffe456c03c81c1038e2aba012c02316161902011c001097632c200ec7330d3a0f8200bc00304dd00561f4880f1809001e01380391d65001603f8b8e800700cc0018b8f000e005c001801d004603dc01981090ba217542e582430c46223c02d801512aa3904012840d000a2dd45d78b9d092606c437c879d1b8a216404540258212005472080330006008c00b82430c46310478a81b6802b000c019805b0baa223c0038017003a008c08485cb0486000431185bb0cca04ec03a82c50bc617ac346801518822eac78a8ca50b3a2ee4467812b0f2e1d0435882d10f5a21c408e8e86802b172c2ea888f000600cc20480750bc6001c00b801d004604241218623081a2dd42ce86f51165001e0018023002e03dc01981090ba217542e58cdd1ab62eb4447805b017e061c0028e5912aa254c09d82c4800b00040488ea90cb20692001c023002e00cc0848243000201c401f8007188a356c5aa80151c82358c5ce84930f2e1e7c3ce87ad0eea21640129003000a000c06b80d90186030405e81810a4a)) (q (ReplayFast.packedGroup 6 0xc011828d0079008e3668ba100062af431e80011cee01d4045859705aa008c0c790d91706018461b809681172e8431e81950d9a000c55e82a1000201d404582e31df63b8464e81d703a20cdc19780b1070e077c2b38719171e1bcc69a842d012d00f6000803c81172e8431e819501522e8400182a11cee0a9c5c78001011605642b440a980023ae2029c0532091029e4e285448013189c004409d8b2e17fa048cdff116226bc4a589ad133e079c048409b8a2e0e540e1855e812b006c5bd40918bf6121a029c2bf10ad00be0998840801f1174007402b81162e3a007cd7f19a9002e0178027001600ac16590b5171d002e015800b001e014c04a802f1c0e020e632845f19a9003e62d811b005e009c0c2400b804e00ac162800f0016268412f8bf30956391c703808307822af40fd8090813317b42f884e0811716240458b94812b000c138408583b64232035c2e7066a0782018c6cd1db100be03582a10056009c16582c5005e2fec053402f80d6009c150802b012a0b2c1db8031005e0214007800d08b2049c05b8f89066a02640f0409580d600c41aa835706a60214150802b004e003c0068fcb02360b2c162839d012a18f45b58f91015e026c66488d281370e7404a8195076e0cdc16c83e90e7e026622b84f709de016a04ac6411db228aa042c02700d60a8401582cb216a1022035c02b010a24cc03589a0810b381c0358031054200ac013800f00160f040e781fb010a020c55e80918d6e312a042c7390e6a0d0c383814c80d700ac138803104d208a41508027001a01ac03a8f9080d70a84013802b058a09c413485ad0062174c03585ed0ca501ae01580310542009c1348229013500c60188e070062024404a82a11f96046c23b8e5d073a0e440358f55005e0d1c04c82430056009c00c800b01ee0b1400e8e4104e6128425f805b205e0b344b4835d010a027422c84210c62057405488fb11da14943aa40a9835a01ec3bd8204813b01fc104879b0f8a0bf40878a5c812b02647d480308123222c04c40318132025404880311dc902460158091005e0a8401382cb216a117c2044031804e0244150802b0132000c162802f04ca02747c48030813b024401382a100560b2c162809d0be6029e85a805a813b0a84013802b013700347c8409581320d84048c0990056009c005826904e216b41208e03013200ac138800308be009c015809904e2024413485ad08120274005824105420b1416c82cb00ea025404d80b2813b00ac15080271825026e4008113026a068204ac00d07b1024604c802b04e2002c13485ad04820a84791802b0542009c78e802b0542009c16282a1013200ac138800b04d216b41208027059600ac13885d3054209fc34c82690122429c00180950b5a009c07b83911f8e42dc0f1811b07d21284407805b07be026c04e90590a0e142204ec09d14d60c3c54b409d8eaa29a4533816514c9026e4bb896712e2141c1874099854200ac013800b0136316c703809912fe0b2c162839d04e602745718c5c813b01e472382390e0e190204dc02f054200ac01382cb07260b1404d809d06c6046c82e84cb00b610245fd8ed908bd02760ab83648137094450a409999f224ca04ac2a10056009c1c9409184fe22ba041cf191e1e196c1bc8afa80d7080c5d3856e80c701441cc403188b6312200fc6bf18d500760018ee4803707fc00e801b148a07fc50e80d31136007400d81ff143a034c2278e03003e268400e801b03fe2874069844f0002380c0df801f002210ec100816d0e55006e00e801b1cd64334041401b803a00040188a01003500c600e81ff143a397470180d31cee0a8401891031ede085410b85c305da0c9c007857f01fe26ec29a8efe806305c4041401f9c5e00041b08083145e39c200ec031003a397453a401d8122007453c801f073a0e44096806b0e86018c7b580311c5e00044b48a5d14ea079404a8353149a1a5475089030faa331443f8071023a033c3048a6c812b000460589a112063eea048c12d00d61d0c031801d1ed600c471780011ca60e441ce896914ba29d448184d7099629ba035c01d1c5e29ea031c053124100c600e80630ab638bc0298001068e00c453c890314f629dc0a088631b0a26841a98f4b12f1019e43185fb11ed018e00e8fcb1ca60e447e48e2f0002268453d8a7712d200442f0403180021aec2228eed0d6a394a00ec01d13bd007e00084450d6a019c0a3401d80a6007404a801f01220d9200fc0950132007c0318031003a0a44029836500d643c450d847e80d70264148801f006207fc0298095003a0d940358b450002177c03f80bb06f610a40f08335027e03fc55c87bb13d230843f38802812b007404a401f803a026414881ff00020a9c4238e0307720be423a849d1f5a0a54605401d803a034c00e81ff01a10076148801d0b7609ac04c81ff06a6081c0658063100e020c1b08053003e136c72e8b45143e1cf42aa86aa803f07fc148809906c200741a985bb04d6081c04180cb00c6201c029801f13b213740ef849709f23b1421a84b7096a0e14751401f9cba12fc39e8ed0803b0d840418e53003e00747d6401f9ca6020c04c81ff052200c4075806306c20d4c121807f168a00741358cf3183e32ec4038555003e287c39e87db0d563b443cb84a9091620447fe84b119d10076000801c8133) (ReplayFast.packedGroup 6 0x47e583ab077e3d540e68c8d0c82304c1638e290c26184430788bd0b36007c2c387250caa27dc47c40018002000c00d82a11db200ac32080370b360874006884902e20a6201bc29d054e0e845db40018006006c15080a50056000472c86410c22183c6ce811b0e3a01f45b24003800619043098c8d0e2609d43234003814a000c0008dbe805700ac02883ab12fe397401b4055991a0172028c647049e0154028827480ab015438c88ad0036190202ac0011cb200e61d5809680630294020802f8006191c32086130c1e002c13a8098805b025422f4023850e077c00840178c0e3a92008ccd50017025400b821b005e005c15080a51f963c8c057802300223b646fb803907560edc110803100720d9415f800b016e3a1405584db0ca20212005c615006208cc6e7873f00163adc19b847d005a05ec7304011805e005c1508023014a0eec1e081d11dc20afc4d08011069e237405f85e88047008c1dd83c105763d12011ced900622af4011872d0b320aec37b401980360062017c01700be268200ec97f07560efc16381d105860b940148b170825005e017801d1f8e073c1b08fa9000605dc445806300aa38ac00b40558006420c3678f0b1fde183c13881c900aa37a200ec01d005f01bc017806100d6015a037c02f165e0d4c703887a80c301fc0308e5d073a277a030c07f10f63c8c4ff4057805e29d4319805700fe29b44ef88dd14ee297453c8fcb149a028c7aa81eb0c121d1c4b48a7b02c61b64098402f854200bc02b888b1886248479181ed00c20ecc0948a6d11ba29dc52e8a79014610fc304874b0d2a20e441a87d9018e039c1b58bbc80c32cbc526402f80fe277c445892106c20eec7e381e31ec6015c2ad8d7f18863f8c1ce8a6d11ba29744b48b2f14f6028c0b18a4d005e3d5a02bc07f13be018402b806b9f5229d202bc06118863bec1398f89043e3dec797888b1f9629d4526892114ba29e44b48f551f6a29ec02b87d680c3310c77d82731f12087c7bd8f2f1116156c63289791f963f8c61540578fc61e3202ac6551eed014e68e8cc30c56347a027cf5b07d1012e02b8f7921ed010604a8dbe8017002c581401b8082006c045842b0083022c72e86c70082117c0118052808301ac02085a70d8e01d42c186210b5a013c2cb805518ca0c24204809720ae012c7c4843300520b0c030806f092e1c9202ac05500a501ae02086c71cb22cca029c0410b5a01e2025cd7f1c420c2201dc45b00a500661d58aa300320eec2cc82cb0e320b0c72c857d1e3640d416c88330b5a00ec11f8e5320ae012c2b5803708bd012e413806b208205fa00cc5990596209c32188330e320e2472c86f51c5e2b4c72e88b501261c5402580190da2122c6328cd51aa230f4129872f135a26ac4d48667056500ee729803a81630f9c252401381662a2400988e1216e249480780b08027238400980b5073a278c545801311c20e4405a83a1073a02e40e28ab68173260c4a98fa31bc502d64b68a6115161d2c1c8816301bd004e7e581f5002602d40fa8fc7134902d685b82dc816742dc1018fc711e1004e7b18e1f002622da058c047134902b634a834d0d6502ae362836c81532cb4676409d8b9a3e0a04ccf011c422e3a036c59b1185014e6bf83088047000c08a80231cba014a011c003022a008c72e806c804701d4011883305863974199803700720264147863d02fa07e2029c06d00460b2c001803900da008c00083bf1b22073c0e88cb1130e3c442bd833b0586026454083db00a61faa04cc00300720004038821b19a901c66e9828680db1b3401c872d0b5201d4378800d0006346c384859900460b1c036828f070602941df901106c900e630a86cd007216646fd8a58807337dc21b80550d9a185416680370046000c00082cb10660b0c139827b014a0efc6c88a5903c637ec04c8365066e0fa473087490a8e1f94049848b00323fc4615897314ce0b2c0388cc70efa00e204cc023059620cc00088a11e5101560548037804607740018abd006e077c31e80751cb21bd4148800100aa363418b87192082122c2508495013a0b2c41982c30132390482b8cb1012640d43ca8019059a04bc08880b71c2e130c1918039182a08343cb87cb17a632e45958cde80733904311803904a6225201cc03910ce36ac4ac8c3e8073188c3e282ff00720c0a04ec6f10d46346c006812f1efd015601181dd00062af401b863d00ea165c02a809d074e02643788d1b199e016a04cc2cb01320b0a01bc0370bdd026603a806d1bf61b9c7c49034804739dc01180a500063432011c291054e0a6c04c8af31bee0a4401140998536026403a40a98006099a053c1f502e606ec45081b881171b1c02082f5166501866c78ec4800f001c323403d875207c41df402b8002228a011c9df0116018472c86cd004600ac01e84451cee18dc3668023005600f45b0844500ea117c2b6828906fa1c4a045c6cd004600ac01e84452066277c03f86cd004600ac01e84450bbe090c35d8e7706a60014340812306360ebc0c080a6800b00144ef406180561b34011803d088a40ca01ec6b5044900ae001803d00461b3403a806101160ac4054802300020a84030808b0c7a06546e781d10056227c6168f0081530b641db873e811739dc22040619cee110415086cd00ea41245798b94804739dc36680751742))) (q (q (ReplayFast.packedGroup 6 0x145c0008a79000a0b340088049007601f400f4011800a29d40188f8f002229d428b800114f207a4018804f1e6220dc3c281810916015c02e8ec9216e01ba008c00114f2000c008803b073a008a008ca75000a3e3c0184005800229e485b8a750a2e06042458031023600442a380050f2628c42fd8bee802300040254005800a06042458a7503d200c402785171e6220dc3c280030a8e01ec00889eb125e3c8c16b816314d500462fd8038800b000453c81810062000c01d80491e46015c2fd80928003000400d8a750d5a145c0c08005068e00c4001897f1c7e0f0401d807d13b631fc51f801e800b000400d8a7503d200c402785171e6220e443a81810916000c0148005002201f44c585c10302017c01a82a1172d004624583ab00220c5a002c6ad14ea07a4018804f1e6220e443a8181006600d400283ab1c52006418b85610dca3b14332805b0152058400a89a6800b017c00240358d5a06042dd84cf12320c5c39483ab054218e2019c09900a500a60c0848b0006222c014835312fe021a014c031009e29d448e805100f600d2000ca750d5a145c0c0848b0062151c014848b030229d401985470036145c018804f00ae296c7c7807b14620104597892f06aa0002019c347091606042a3801b14ea1ab428b8031000200a4121803114ea015c0308f8f165e28c2000c0330002296a019c6ad091600c4014c5fb0065006e53a86ad0062145c0c0848b00360134342854700521abc4398d708053122c0c0804d0a8e006c2dd803114ea07a402785171e6220e443a802922ba26bc02b807b008224bc1af8052809b29d40f48031009e145c798883910ea018c02686650302122c18b839107563b0c02c406394ea07a4018804f1e6220e443a8347069a25fc02cc0032352016200dc03114ea07a402785171e6220e443a80290d2a0c8c0c0848b0e96000c64f8ccd068e1994335806100363c6c1c883ab00c62772030c031009e000c53a89eb135e3f0402b807b15f20e441ce841914d500a634a834b0051016634a83230d5a00c40018b7d0052262a027c44700a9009e2fd8cdc800f009c2b380068033006416340079cba381c003800b171d009e005802719a900e601b8d6c80671a145388d7080373d2472f8316800701fc66e8003052200ca001c00300fe3964148805f171d000e0018e5900fe0a4402f85888023006c0018010806300c453b403380622802016c0310ea1009e018808a80371c4472e40138062004a007c3ab001d006601982c2801f00c401c8e5d011e00b4042800f093e006a007c033004e003c4bf8365009e1c5437088270c1a0b0c11a8acb0032056a027c7150dc63c6c0198c7c805b1b944d940278072023c72e8027093e08bc45688b50062021400dc02d0035009e01881430072009c72e800f00660a4438c84950bbe00b40428c0b053d00e672c809700670b040194037806200b2019c0311cba00da017c0310105008e807802e800700c400140019c0e0004011802d00b202941e083bb03a20e7403c80330072182c26d40399c0e008c01680590002029403c83c103a20eec1ce803305ca136c405800b007100ce32085ad0d3e196c78785cf0ca6197c18c80328047381c008c011086e01c4042400180c201e40308e070046184c00083c1014a0eec0e7804f06720fa448884f0809f379c02740618542381c041404f9e1e136a025c04f14f100ae28e8e55106e21a43c288350fc22104224874507623ce47e8816315ba1b640c180730e0a1934092802b01ce027c025404f809e01fc030406380fa1062030c0010105013e4ef80498756003e0078361005d003e017809d001e24e436583ba801f012433c86731bb61b2c0278e07001d013e0178fe30541012633986791d6a02c43bf40338b5a00ca021c44300cd01060f4809a807f0bec0464039a0360afc5ca402fa16e0102015c3b50142038a014c5c112310056003802f002a00a45a18e5900d605e200dc6ed1a99005601786e7003600ac0038e5900d6018c02f8191007e09ac01c80890dce0e2c0ea81910e7200544568043093612f4024808b19a900fe015802f1cb2017c0c880071cba01d404140378016020a017c069005e396403190d500d6006c01580071da63974027836106a601b4014873704c208440308065006e010c0414037806e1ccc2fa8d7c806f00ac01f83fd0dae0f4401b406d90660b0c36d826a809f01b45ec883305862a040274069800e3b4c0178f550122001c1df8b3f03a201a463d801b04d608b46ce8822812300bc72c806321aa0cec11a83551eaa3c3c00e827f1b3a1372017ce5900bd007e4f380c513a1001e00f800707520a8200fc031000e396404840078016001c017801f0123240c66e40399b0238ca003c05f0582025401c86cd000e0eac04840398132025402f82c1075600e4048c11f012100e603580388133177c0528040812b0e7402f4091812a0242041c0950105025e04a821280270254009400f812a003a02cc09500b1024e04a89f0811702546dd4085812a319203ec09500f901d604a88e880df0254673406b812a32c2031c09520ad018604a809280bf025404b405d812a236a02bc09511d5015604a88dc80a3025446c403b812a230201cced900aa268201bc0950075007e04a8038801b14c40534003812a40ca000c00112fe000c015801b1db2) (ReplayFast.packedGroup 5 0x446c1860d045a0984132815a802319fc33b8fe0801b0024001800d002200f44b24011801a000c53a80311caa0024008883710d21e1441a82cd03de1d2c0278f23216e2be45258a7907221b6400a8add1e72060c6cd8016801b29d40188e55001220dc4348785106a20943f082cd03de000c3a5804f123a004c53c8f2314961b642b1800d12ca005456e8f390306005e348868f1d4900360018f2314961b6453a8a7900022944018874b009e316c1d48347001a006452a827302d2139427183730c9e03841f1804301020c42009ca7500623954004801100263d8c4b2401394ea00c472a8009002220dc3c281ef00063c8c8078a4b07223b2407c801c80232674008804712390046018899d1076217c53a90b714f217ec01f400980060044004801300923b2c4bf40138062013c4d782fb0049002600180111f9600c400480131295002600880031e4629d401882cd0002013c004899f00270bec01340099caa20dc4348785106a1f840f7874b0db22b7479c8ec903063f441cb8d9b1cfa01dc06d90f7061a1ed43d9877510b2040c3378009195900460018f2314ea00c472a883710d21e1441c87d9106a07bc000804f003e0044445801714f23f8c7e58fc700260d840e886750982006c34686970d9e2a444b78a63005a0bba00dc0031e46222c53a81ef0062395441a88390fb220dc3c28869003e004400b8a791fc63f2c80783910002004c260801b065a008c548896f14c60c2c00e402394ea00c472a88390fb2007c0018f23111607bc41a88370f0a21a4008801714f23f8c7e5900f0722000400984c100360cb44109079004629ea012c03719a9008e4b480e114ea00c452e801d9caa20dc3c281ef005603ec764401b94ea00c472a883710d21e1441c882103de1d2c48f892f1216249c7f68add0db23b2483c85f900ee1c04225401780061a547e58031009e0004356894700063c8c2ae822d059a29d4766801510de0eac4bf801d04c2099413f8d9d02b500563f0874b15ba1b647e88f39023a0e5c0c185631cfa193400b4011803e000c53a80311caa20d400d80030022005453c4011876600c40278a750d2a32b4008401f8006087c00f801586c2005200fc003043e0ecc53a80311caa20d41668001009e29e434a80090022006e1af8015804a09a2008c0031f123c8c0008a7500621d2c48f89251246182408e80c7125e1b7c1d5860d137a24a2004c6950766395441b8869107221d43ec88350e960d345de8889015a3a0c32680db008a16fc6f987ab0f521dd442c87cd020a19c418980091e71000e00189de800b33742fd80308003000c4ef8fcb12d200c40018a750302)) (q (ReplayFast.packedGroup 2 0xc28187990752396405385048003002c0048001001a00c401389ae801300c417d802e8003003400180010012269456982dc8013000c006800f00123c8c1d58c1300320efc13f81cf002203c4762803707fd00466ce802107b900365978009800600040048a51001a296c02483ab15a625fc1df836503a2) (q (ReplayFast.packedGroup 1 0xc53a800907520eac7c78976801300240028a7a8013000c000803114ea2ac40fa801904e6396c3de883d0f323952002c031000a0bcc000ca230002) (ReplayFast.packedGroup 0 0xe01540008031000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30532 : (runProg 6 (evenMask 217) (s30532,get4 s30532 0) p30532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h4 h26 h34 h36 h38 h68 h88 h90 h96 h98 h100 h102 h108 h118 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4381 u26 26) u36 36) u90 90) u100 100)
  have u81 := (R (R (R (R Z4382 u26 26) u36 36) u90 90) u100 100)
  have u33 := (R (R (R (R Z4383 u26 26) u36 36) u90 90) u100 100)
  have u97 := (R (R (R (R Z4384 u26 26) u36 36) u90 90) u100 100)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s30532 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z793 79),(R (R Z5379 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1932 38),Z7187,(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u38 Z2773 38)⟩,⟨⟨Z268,Z3874,Z268,Z268⟩,⟨Z1058,(R (R Z5561 u26 26) u90 90),Z1058,Z1058⟩,⟨(R Z2130 u97 97),(R Z7393 u118 118),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3012⟩,⟨⟨(R Z482 u26 26),Z4890,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1205,(R (R Z6063 u34 34) u98 98),Z1205,Z1205⟩,⟨Z2347,(R (R Z7593 u34 34) u98 98),Z2347,Z2347⟩,Z3198⟩,⟨⟨Z671,Z5174,Z671,Z671⟩,⟨Z1490,(R Z6930 u118 118),Z1490,Z1490⟩,(R u113 Z2530 113),Z3449⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,(R (R Z5419 u26 26) u90 90),Z922,Z922⟩,⟨Z2007,(R (R Z7213 u88 88) u118 118),Z2007,Z2007⟩,Z2855⟩,⟨⟨(R u15 Z308 15),Z4752,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1084,(R (R Z5611 u36 36) u100 100),Z1084,Z1084⟩,⟨(R u108 Z2175 108),(R Z7442 u118 118),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u127 Z3056 127)⟩,⟨⟨(R Z511 u90 90),(R (R (R (R Z4969 u26 26) u36 36) u90 90) u100 100),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R Z1287 u81 81),(R (R Z6256 u34 34) u98 98),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u38 Z2366 38),(R Z7685 u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u63 Z3235 63)⟩,⟨⟨Z707,(R (R (R (R Z5225 u26 26) u36 36) u90 90) u100 100),Z707,Z707⟩,⟨(R u96 Z1530 96),Z6989,(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u49 Z2597 49),Z3496⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3764,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z969 u81 81),Z5484,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2039,(R (R Z7253 u34 34) u98 98),Z2039,Z2039⟩,(R (R (R Z2907 u88 88) u118 118) u128 128)⟩,⟨⟨(R u4 Z370 4),(R (R Z4785 u26 26) u90 90),(R u4 Z370 4),(R u4 Z370 4)⟩,⟨Z1119,(R (R Z5779 u36 36) u100 100),Z1119,Z1119⟩,⟨(R u108 Z2271 108),(R Z7505 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u108 Z3105 108)⟩,⟨⟨Z562,(R (R Z5020 u36 36) u100 100),Z562,Z562⟩,⟨(R Z1390 u95 95),(R (R Z6539 u34 34) u98 98),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2397,(R (R Z7742 u34 34) u98 98),Z2397,Z2397⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z730 15),(R (R Z5273 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R Z7043 u34 34) u98 98),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,Z2665,Z3545⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3830,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z998,(R (R Z5525 u26 26) u90 90),Z998,Z998⟩,⟨Z2083,(R Z7312 u88 88),Z2083,Z2083⟩,(R u113 Z2958 113)⟩,⟨⟨(R u1 Z426 1),(R (R Z4819 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5844,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2300,(R Z7536 u88 88),Z2300,Z2300⟩,(R u127 Z3151 127)⟩,⟨⟨(R u15 Z620 15),Z5098,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u96 Z1438 96),(R Z6668 u118 118),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2477 u44 44),(R (R Z7767 u34 34) u98 98),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3355⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z5332 u26 26) u90 90),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u38 Z1873 38),(R (R Z7129 u34 34) u98 98),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R Z2699 u100 100),Z3589⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3686,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z887 u17 17),Z5393,(R Z887 u17 17),(R Z887 u17 17)⟩,⟨(R u38 Z1939 38),Z7195,(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R u63 Z2814 63)⟩,⟨⟨Z284,Z3879,Z284,Z284⟩,⟨(R Z1071 u81 81),(R (R Z5568 u26 26) u90 90),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R Z2135 u97 97),(R Z7400 u88 88),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R Z3016 u90 90)⟩,⟨⟨Z486,Z4901,Z486,Z486⟩,⟨Z1235,(R Z6096 u118 118),Z1235,Z1235⟩,⟨Z2352,(R Z7628 u118 118),Z2352,Z2352⟩,Z3203⟩,⟨⟨Z690,Z5193,Z690,Z690⟩,⟨(R Z1495 u95 95),(R Z6944 u118 118),(R Z1495 u95 95),(R Z1495 u95 95)⟩,Z2541,Z3456⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z948,(R (R Z5425 u26 26) u90 90),Z948,Z948⟩,⟨Z2015,Z7231,Z2015,Z2015⟩,Z2871⟩,⟨⟨(R u79 Z331 79),Z4764,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1088,(R (R Z5764 u36 36) u100 100),Z1088,Z1088⟩,⟨Z2189,(R (R (R Z7451 u34 34) u98 98) u118 118),Z2189,Z2189⟩,(R u127 Z3063 127)⟩,⟨⟨(R u15 Z518 15),(R (R Z4974 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1364,(R (R (R Z6364 u34 34) u88 88) u98 98),Z1364,Z1364⟩,⟨Z2375,(R (R Z7694 u34 34) u98 98),Z2375,Z2375⟩,(R u63 Z3241 63)⟩,⟨⟨Z712,(R (R Z5230 u26 26) u90 90),Z712,Z712⟩,⟨(R u96 Z1540 96),(R (R Z6995 u34 34) u98 98),(R u96 Z1540 96),(R u96 Z1540 96)⟩,(R u113 Z2622 113),Z3503⟩⟩,⟨⟨⟨(R u4 Z162 4),Z3773,(R u4 Z162 4),(R u4 Z162 4)⟩,⟨Z975,Z5505,Z975,Z975⟩,⟨Z2050,(R Z7263 u118 118),Z2050,Z2050⟩,Z2912⟩,⟨⟨Z394,Z4794,Z394,Z394⟩,⟨(R Z1127 u118 118),(R (R Z5787 u36 36) u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 Z2278 108),(R Z7518 u88 88),(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3112⟩,⟨⟨(R u4 Z579 4),Z5058,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨Z1402,(R (R Z6547 u34 34) u98 98),Z1402,Z1402⟩,⟨Z2401,(R (R Z7747 u34 34) u98 98),Z2401,Z2401⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z737 15),Z5295,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z7066 u118 118),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,Z2678,Z3551⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3847,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R (R Z5529 u26 26) u90 90),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R Z2107 u33 33),(R (R Z7318 u88 88) u118 118),(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z2976⟩,⟨⟨(R u65 Z441 65),(R (R Z4823 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1183,Z5854,Z1183,Z1183⟩,⟨Z2327,(R Z7554 u88 88),Z2327,Z2327⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z5105 u26 26) u36 36) u90 90) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1452,(R Z6899 u118 118),Z1452,Z1452⟩,⟨(R u108 Z2493 108),Z7799,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3375⟩,⟨⟨(R u15 Z762 15),(R (R Z5337 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1891,(R (R (R Z7135 u34 34) u98 98) u118 118),Z1891,Z1891⟩,(R u49 Z2719 49),Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z903,Z5404,Z903,Z903⟩,⟨(R u38 (R Z1947 u34 34) 38),(R Z7203 u88 88),(R u38 (R Z1947 u34 34) 38),(R u38 (R Z1947 u34 34) 38)⟩,(R u127 Z2837 127)⟩,⟨⟨Z294,Z3883,Z294,Z294⟩,⟨Z1076,(R (R Z5576 u26 26) u90 90),Z1076,Z1076⟩,⟨Z2146,(R Z7407 u88 88),Z2146,Z2146⟩,(R u63 Z3023 63)⟩,⟨⟨Z498,(R (R Z4927 u36 36) u100 100),Z498,Z498⟩,⟨(R (R Z1259 u17 17) u26 26),Z6140,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2358,(R (R Z7646 u34 34) u98 98),Z2358,Z2358⟩,Z3222⟩,⟨⟨Z694,Z5205,Z694,Z694⟩,⟨Z1500,(R Z6952 u88 88),Z1500,Z1500⟩,(R u49 Z2546 49),Z3464⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3749,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z953,(R (R Z5430 u26 26) u90 90),Z953,Z953⟩,⟨Z2025,Z7240,Z2025,Z2025⟩,Z2878⟩,⟨⟨(R u79 Z341 79),(R (R Z4770 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1092,(R (R Z5770 u36 36) u100 100),Z1092,Z1092⟩,⟨(R u108 Z2218 108),(R Z7472 u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R Z3092 u44 44)⟩,⟨⟨(R u79 Z543 79),(R (R Z4981 u36 36) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1370,(R (R Z6411 u34 34) u98 98),Z1370,Z1370⟩,⟨Z2381,Z7715,Z2381,Z2381⟩,(R u63 Z3247 63)⟩,⟨⟨Z716,Z5235,Z716,Z716⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7020 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2633 113),Z3521⟩⟩,⟨⟨⟨(R (R u4 Z166 4) u36 36),Z3800,(R (R u4 Z166 4) u36 36),(R (R u4 Z166 4) u36 36)⟩,⟨(R u4 Z980 4),(R (R Z5514 u26 26) u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2066,(R Z7276 u118 118),Z2066,Z2066⟩,(R u113 Z2940 113)⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z4798,(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1133,Z5828,Z1133,Z1133⟩,⟨(R u108 Z2287 108),(R (R (R Z7522 u34 34) u88 88) u98 98),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3124⟩,⟨⟨(R u108 Z601 108),Z5066,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R Z6559 u34 34) u98 98),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7753 u34 34) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3319⟩,⟨⟨(R u79 Z744 79),(R (R Z5313 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1808,(R Z7084 u88 88),Z1808,Z1808⟩,Z2686,Z3560⟩⟩,⟨⟨⟨Z247,Z3858,Z247,Z247⟩,⟨(R (R Z1022 u68 68) u88 88),(R (R (R (R Z5545 u26 26) u36 36) u90 90) u100 100),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2112,(R (R Z7356 u34 34) u98 98),Z2112,Z2112⟩,(R Z2990 u26 26)⟩,⟨⟨(R u65 Z450 65),(R (R Z4861 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1189,Z5865,Z1189,Z1189⟩,⟨Z2338,(R Z7563 u88 88),Z2338,Z2338⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z5110 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1471,Z6905,Z1471,Z1471⟩,⟨(R u49 Z2509 49),(R Z7851 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3412⟩,⟨⟨(R u79 Z785 79),Z5351,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1918 u97 97) u102 102),Z7173,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R u113 Z2744 113),Z3644⟩⟩⟩,⟨⟨⟨⟨Z35,Z3704,Z35,Z35⟩,⟨(R Z913 u81 81),Z5414,(R Z913 u81 81),(R Z913 u81 81)⟩,⟨Z2001,(R Z7207 u88 88),Z2001,Z2001⟩,(R u127 Z2847 127)⟩,⟨⟨(R Z298 u102 102),(R (R Z4737 u26 26) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1080,(R (R Z5581 u26 26) u90 90),Z1080,Z1080⟩,⟨(R u108 Z2166 108),(R Z7421 u118 118),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u127 Z3045 127)⟩,⟨⟨Z507,(R (R Z4952 u26 26) u90 90),Z507,Z507⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z6164 u118 118),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u38 Z2362 38),Z7670,(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R (R Z3229 u118 118) u128 128)⟩,⟨⟨Z703,(R (R Z5212 u36 36) u100 100),Z703,Z703⟩,⟨Z1520,(R (R Z6957 u88 88) u118 118),Z1520,Z1520⟩,(R u113 Z2571 113),Z3489⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z964 u81 81),(R (R Z5468 u36 36) u100 100),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u38 Z2032 38),(R (R Z7248 u34 34) u98 98),(R u38 Z2032 38),(R u38 Z2032 38)⟩,Z2884⟩,⟨⟨Z349,Z4780,Z349,Z349⟩,⟨Z1096,(R (R Z5774 u36 36) u100 100),Z1096,Z1096⟩,⟨(R u108 Z2225 108),(R (R (R Z7491 u34 34) u88 88) u98 98),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R Z3097 u44 44)⟩,⟨⟨(R u79 Z551 79),(R (R Z5016 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1382,(R (R Z6495 u34 34) u98 98),Z1382,Z1382⟩,⟨Z2390,(R (R Z7737 u34 34) u98 98),Z2390,Z2390⟩,(R u127 Z3257 127)⟩,⟨⟨Z720,(R (R Z5269 u36 36) u100 100),Z720,Z720⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z7035,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,Z2645,Z3536⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3823,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u4 Z986 4),(R (R Z5518 u26 26) u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z7292 u118 118),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u113 Z2952 113)⟩,⟨⟨(R u1 Z411 1),(R (R Z4813 u26 26) u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1167,Z5834,Z1167,Z1167⟩,⟨(R u108 (R Z2292 u100 100) 108),(R (R (R Z7527 u34 34) u88 88) u98 98),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u108 Z610 108),Z5085,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1428,(R (R (R Z6564 u34 34) u98 98) u118 118),Z1428,Z1428⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7763 u34 34) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3325⟩,⟨⟨(R u79 Z750 79),Z5326,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R Z7097 u34 34) u98 98),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,Z2695,Z3575⟩⟩,⟨⟨⟨Z261,Z3863,Z261,Z261⟩,⟨(R Z1048 u17 17),(R (R (R (R Z5549 u26 26) u36 36) u90 90) u100 100),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2121,(R (R Z7361 u34 34) u98 98),Z2121,Z2121⟩,Z3002⟩,⟨⟨Z460,(R (R Z4865 u36 36) u100 100),Z460,Z460⟩,⟨Z1198,Z6040,Z1198,Z1198⟩,⟨Z2342,(R (R Z7588 u34 34) u98 98),Z2342,Z2342⟩,Z3194⟩,⟨⟨(R u79 Z658 79),(R (R Z5150 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1480,Z6913,Z1480,Z1480⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3432⟩,⟨⟨(R u79 Z789 79),(R (R Z5375 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1923 u97 97),(R (R Z7178 u34 34) u98 98),(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z2764,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z5380 u36 36) u100 100),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u38 Z1933 38),(R Z7188 u88 88),(R u38 Z1933 38),(R u38 Z1933 38)⟩,Z2775⟩,⟨⟨Z275,Z3875,Z275,Z275⟩,⟨Z1059,(R (R Z5562 u26 26) u90 90),Z1059,Z1059⟩,⟨(R Z2131 u97 97),(R Z7395 u118 118),(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R Z3013 u90 90)⟩,⟨⟨(R Z483 u26 26),Z4894,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1206 u32 32),(R (R Z6064 u34 34) u98 98),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2348,(R (R Z7594 u34 34) u98 98),Z2348,Z2348⟩,Z3199⟩,⟨⟨Z677,Z5177,Z677,Z677⟩,⟨Z1491,(R Z6932 u88 88),Z1491,Z1491⟩,(R u113 Z2531 113),Z3451⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z935,(R (R (R (R Z5421 u26 26) u36 36) u90 90) u100 100),Z935,Z935⟩,⟨Z2009,(R Z7214 u88 88),Z2009,Z2009⟩,Z2859⟩,⟨⟨(R u15 Z309 15),Z4753,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1085,(R (R Z5614 u36 36) u100 100),Z1085,Z1085⟩,⟨(R u108 Z2178 108),(R (R Z7445 u34 34) u98 98),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u127 Z3057 127)⟩,⟨⟨Z512,(R (R Z4971 u26 26) u90 90),Z512,Z512⟩,⟨Z1341,(R (R Z6311 u34 34) u98 98),Z1341,Z1341⟩,⟨Z2367,(R (R Z7689 u34 34) u98 98),Z2367,Z2367⟩,(R u63 Z3237 63)⟩,⟨⟨Z708,(R (R Z5227 u26 26) u90 90),Z708,Z708⟩,⟨Z1534,(R Z6990 u118 118),Z1534,Z1534⟩,(R u49 Z2598 49),Z3498⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3765,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z970,Z5500,Z970,Z970⟩,⟨(R u38 Z2044 38),(R (R Z7254 u34 34) u98 98),(R u38 Z2044 38),(R u38 Z2044 38)⟩,(R (R (R Z2909 u88 88) u118 118) u128 128)⟩,⟨⟨(R u4 Z372 4),Z4786,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5783 u36 36) u100 100),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u108 Z2272 108),(R Z7508 u88 88),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3106⟩,⟨⟨Z565,Z5031,Z565,Z565⟩,⟨(R Z1392 u95 95),(R (R Z6540 u34 34) u98 98),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2398 u102 102),(R (R Z7744 u34 34) u98 98),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z731 15),(R (R Z5274 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,Z7050,Z1765,Z1765⟩,(R Z2668 u36 36),Z3546⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3831,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1000,(R (R Z5526 u26 26) u90 90),Z1000,Z1000⟩,⟨Z2084,(R Z7313 u88 88),Z2084,Z2084⟩,Z2961⟩,⟨⟨(R u65 Z434 65),(R (R Z4820 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5846,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2318,(R (R Z7537 u88 88) u118 118),Z2318,Z2318⟩,(R u127 Z3152 127)⟩,⟨⟨(R u15 Z621 15),Z5099,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 Z1439 96),Z6884,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2478,(R (R (R Z7768 u34 34) u98 98) u118 118),Z2478,Z2478⟩,Z3357⟩,⟨⟨Z758,(R (R Z5333 u26 26) u90 90),Z758,Z758⟩,⟨(R u38 Z1879 38),(R (R Z7131 u34 34) u98 98),(R u38 Z1879 38),(R u38 Z1879 38)⟩,Z2700,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z888 u17 17) u26 26),Z5399,(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨(R u38 Z1940 38),Z7198,(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u63 Z2815 63)⟩,⟨⟨Z285,Z3880,Z285,Z285⟩,⟨(R Z1072 u81 81),(R (R Z5569 u26 26) u90 90),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2136,(R (R (R Z7401 u34 34) u88 88) u98 98),Z2136,Z2136⟩,(R Z3017 u90 90)⟩,⟨⟨Z489,(R (R Z4907 u26 26) u90 90),Z489,Z489⟩,⟨Z1247,Z6100,Z1247,Z1247⟩,⟨(R u38 Z2353 38),Z7640,(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3209⟩,⟨⟨Z691,(R (R Z5194 u26 26) u90 90),Z691,Z691⟩,⟨(R Z1496 u95 95),(R Z6947 u88 88),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u49 Z2542 49),Z3458⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3742,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z949,(R (R Z5426 u26 26) u90 90),Z949,Z949⟩,⟨Z2016,Z7235,Z2016,Z2016⟩,Z2872⟩,⟨⟨(R u79 Z334 79),Z4767,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1089,(R (R Z5765 u36 36) u100 100),Z1089,Z1089⟩,⟨(R Z2212 u44 44),(R (R Z7452 u34 34) u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3068⟩,⟨⟨(R u15 Z519 15),(R (R Z4975 u26 26) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1366,(R Z6372 u88 88),Z1366,Z1366⟩,⟨Z2377,(R (R (R Z7695 u34 34) u98 98) u118 118),Z2377,Z2377⟩,(R u63 Z3242 63)⟩,⟨⟨Z713,(R (R Z5231 u26 26) u90 90),Z713,Z713⟩,⟨(R u96 Z1541 96),(R (R Z6997 u34 34) u98 98),(R u96 Z1541 96),(R u96 Z1541 96)⟩,(R u113 Z2623 113),Z3505⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u36 36),Z3774,(R (R u4 Z163 4) u36 36),(R (R u4 Z163 4) u36 36)⟩,⟨(R u4 Z976 4),(R (R Z5509 u26 26) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2055 u36 36),(R Z7270 u118 118),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u49 Z2920 49)⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4795,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5818,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u108 Z2280 108),(R Z7519 u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u108 Z3113 108)⟩,⟨⟨(R Z588 u44 44),(R (R Z5059 u26 26) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1403,(R (R Z6548 u34 34) u98 98),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7748 u34 34) u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z741 15),Z5300,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z7068 u88 88),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,Z2680,Z3553⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3848,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1019 u68 68) u88 88),(R (R Z5531 u26 26) u90 90),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R Z2108 u33 33),(R (R Z7322 u34 34) u98 98),(R Z2108 u33 33),(R Z2108 u33 33)⟩,Z2977⟩,⟨⟨(R u65 Z446 65),(R (R Z4825 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1185,Z5857,Z1185,Z1185⟩,⟨Z2329,(R (R Z7555 u88 88) u118 118),Z2329,Z2329⟩,(R u127 Z3163 127)⟩,⟨⟨Z643,(R (R Z5107 u26 26) u90 90),Z643,Z643⟩,⟨Z1466,Z6901,Z1466,Z1466⟩,⟨Z2495,Z7820,Z2495,Z2495⟩,Z3376⟩,⟨⟨(R u15 Z763 15),(R (R Z5339 u26 26) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1897 u33 33),(R (R Z7136 u34 34) u98 98),(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R u113 Z2738 113),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3699,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z906,Z5408,Z906,Z906⟩,⟨(R u38 (R Z1950 u34 34) 38),(R Z7204 u88 88),(R u38 (R Z1950 u34 34) 38),(R u38 (R Z1950 u34 34) 38)⟩,(R u127 Z2840 127)⟩,⟨⟨(R Z295 u102 102),Z3885,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1077,(R (R Z5577 u26 26) u90 90),Z1077,Z1077⟩,⟨Z2155,(R Z7408 u88 88),Z2155,Z2155⟩,(R u63 Z3024 63)⟩,⟨⟨Z500,(R (R Z4938 u26 26) u90 90),Z500,Z500⟩,⟨(R (R Z1260 u17 17) u26 26),Z6144,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u38 Z2359 38),(R (R Z7648 u34 34) u98 98),(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R (R Z3224 u118 118) u128 128)⟩,⟨⟨Z695,Z5206,Z695,Z695⟩,⟨Z1508,(R Z6953 u88 88),Z1508,Z1508⟩,(R u49 Z2548 49),Z3465⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3756,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z960,(R (R Z5433 u36 36) u100 100),Z960,Z960⟩,⟨Z2028,Z7241,Z2028,Z2028⟩,Z2880⟩,⟨⟨(R u79 Z343 79),(R (R Z4774 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1093,(R (R Z5771 u36 36) u100 100),Z1093,Z1093⟩,⟨(R u108 Z2219 108),(R Z7484 u118 118),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R Z3094 u44 44)⟩,⟨⟨(R u79 Z544 79),(R (R Z5013 u36 36) u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1371,(R (R Z6412 u34 34) u98 98),Z1371,Z1371⟩,⟨Z2384,(R Z7728 u118 118),Z2384,Z2384⟩,(R u127 Z3253 127)⟩,⟨⟨Z717,(R (R Z5237 u36 36) u100 100),Z717,Z717⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7025 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2634 113),Z3522⟩⟩,⟨⟨⟨(R (R u4 Z167 4) u36 36),Z3810,(R (R u4 Z167 4) u36 36),(R (R u4 Z167 4) u36 36)⟩,⟨(R u4 Z982 4),(R (R Z5515 u26 26) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2076,Z7277,Z2076,Z2076⟩,(R u113 Z2943 113)⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R (R Z4799 u26 26) u90 90),(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1153,Z5830,Z1153,Z1153⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R (R Z7523 u34 34) u88 88) u98 98),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,(R u63 Z3125 63)⟩,⟨⟨Z603,(R (R Z5074 u26 26) u90 90),Z603,Z603⟩,⟨(R u96 Z1425 96),(R (R Z6560 u34 34) u98 98),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7755 u34 34) u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3320⟩,⟨⟨(R u79 Z746 79),(R (R Z5317 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1809,(R (R (R Z7085 u34 34) u88 88) u98 98),Z1809,Z1809⟩,Z2688,Z3561⟩⟩,⟨⟨⟨Z249,Z3859,Z249,Z249⟩,⟨Z1023,(R (R (R (R Z5546 u26 26) u36 36) u90 90) u100 100),Z1023,Z1023⟩,⟨Z2113,(R (R Z7358 u34 34) u98 98),Z2113,Z2113⟩,Z2992⟩,⟨⟨(R u65 Z452 65),(R (R Z4862 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1192,Z5867,Z1192,Z1192⟩,⟨Z2339,(R (R Z7564 u88 88) u118 118),Z2339,Z2339⟩,Z3175⟩,⟨⟨(R u79 Z648 79),(R (R Z5111 u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1473,Z6906,Z1473,Z1473⟩,(R u49 Z2511 49),Z3417⟩,⟨⟨(R u79 Z786 79),(R (R Z5353 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7174 u88 88),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u113 Z2745 113),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3706,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z914 u81 81) u90 90),Z5416,(R (R Z914 u81 81) u90 90),(R (R Z914 u81 81) u90 90)⟩,⟨Z2002,(R Z7208 u88 88),Z2002,Z2002⟩,(R u127 Z2849 127)⟩,⟨⟨(R Z299 u102 102),(R (R Z4741 u36 36) u100 100),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1081,(R (R Z5583 u26 26) u90 90),Z1081,Z1081⟩,⟨Z2168,(R Z7432 u118 118),Z2168,Z2168⟩,(R u127 Z3049 127)⟩,⟨⟨(R Z508 u90 90),(R (R Z4956 u36 36) u100 100),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z6195 u34 34) u98 98),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u38 Z2363 38),(R Z7671 u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u63 Z3232 63)⟩,⟨⟨Z704,Z5219,Z704,Z704⟩,⟨(R (R Z1526 u26 26) u32 32),(R (R Z6972 u34 34) u98 98),(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,(R u113 Z2576 113),Z3491⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z965 u81 81),(R (R Z5469 u36 36) u100 100),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u38 Z2033 38),(R (R Z7249 u34 34) u98 98),(R u38 Z2033 38),(R u38 Z2033 38)⟩,Z2885⟩,⟨⟨Z353,Z4781,Z353,Z353⟩,⟨Z1107,(R (R Z5775 u36 36) u100 100),Z1107,Z1107⟩,⟨Z2229,(R Z7498 u88 88),Z2229,Z2229⟩,Z3099⟩,⟨⟨(R u79 Z555 79),(R (R Z5017 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1387,(R (R Z6496 u34 34) u98 98),Z1387,Z1387⟩,⟨Z2393,(R (R (R Z7739 u34 34) u98 98) u118 118),Z2393,Z2393⟩,(R u127 Z3258 127)⟩,⟨⟨Z721,(R (R Z5270 u36 36) u100 100),Z721,Z721⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R Z7036 u118 118),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,Z2647,Z3538⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3826,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u4 Z987 4),(R (R Z5520 u26 26) u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2080 u102 102),(R Z7308 u88 88),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u113 Z2953 113)⟩,⟨⟨(R u1 Z414 1),(R (R Z4814 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1168,Z5839,Z1168,Z1168⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R (R Z7528 u34 34) u88 88) u98 98),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,(R u63 Z3137 63)⟩,⟨⟨(R Z612 u68 68),Z5087,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1429,(R (R Z6567 u34 34) u98 98),Z1429,Z1429⟩,⟨Z2454,(R (R (R Z7764 u34 34) u98 98) u118 118),Z2454,Z2454⟩,Z3351⟩,⟨⟨(R u79 Z751 79),(R (R Z5327 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z7108 u34 34) u98 98),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R Z2696 u100 100),Z3578⟩⟩,⟨⟨⟨(R u38 Z262 38),Z3866,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1051,(R (R (R (R Z5550 u26 26) u36 36) u90 90) u100 100),Z1051,Z1051⟩,⟨Z2122,Z7363,Z2122,Z2122⟩,Z3003⟩,⟨⟨Z470,(R (R Z4867 u36 36) u100 100),Z470,Z470⟩,⟨Z1201,Z6044,Z1201,Z1201⟩,⟨Z2343,(R (R Z7589 u34 34) u98 98),Z2343,Z2343⟩,Z3195⟩,⟨⟨(R u79 Z659 79),(R (R Z5151 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1481,Z6914,Z1481,Z1481⟩,(R u113 Z2525 113),Z3433⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z5376 u36 36) u100 100),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u38 Z1926 38),Z7184,(R u38 Z1926 38),(R u38 Z1926 38)⟩,(R u38 Z2767 38),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3682,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z864,(R (R Z5381 u36 36) u100 100),Z864,Z864⟩,⟨(R u38 Z1934 38),Z7191,(R u38 Z1934 38),(R u38 Z1934 38)⟩,Z2806⟩,⟨⟨Z276,Z3876,Z276,Z276⟩,⟨Z1064,(R (R Z5563 u26 26) u90 90),Z1064,Z1064⟩,⟨(R Z2133 u97 97),Z7396,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R Z3014 u90 90)⟩,⟨⟨(R Z484 u26 26),Z4897,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1207 u32 32),Z6087,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u38 Z2350 38),(R (R (R Z7595 u34 34) u98 98) u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3200⟩,⟨⟨Z688,Z5179,Z688,Z688⟩,⟨Z1493,Z6934,Z1493,Z1493⟩,(R u113 Z2534 113),Z3452⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z940 u17 17),(R (R Z5423 u26 26) u90 90),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2010,(R (R Z7217 u34 34) u98 98),Z2010,Z2010⟩,Z2860⟩,⟨⟨(R u15 Z320 15),(R (R Z4754 u26 26) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1086,Z5698,Z1086,Z1086⟩,⟨Z2181,(R (R Z7449 u34 34) u98 98),Z2181,Z2181⟩,(R u127 Z3061 127)⟩,⟨⟨(R u15 Z513 15),(R (R Z4972 u26 26) u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1343,(R (R Z6312 u34 34) u98 98),Z1343,Z1343⟩,⟨(R u38 Z2368 38),(R (R Z7691 u34 34) u98 98),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u63 Z3238 63)⟩,⟨⟨Z709,(R (R Z5228 u26 26) u90 90),Z709,Z709⟩,⟨Z1535,(R (R Z6993 u34 34) u98 98),Z1535,Z1535⟩,(R u49 Z2610 49),Z3500⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3767,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z971,Z5502,Z971,Z971⟩,⟨(R u38 Z2045 38),(R (R (R Z7255 u34 34) u98 98) u118 118),(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R (R Z2910 u88 88) u128 128)⟩,⟨⟨Z377,Z4787,Z377,Z377⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5785 u36 36) u100 100),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u108 Z2274 108),(R Z7509 u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u4 Z567 4),Z5041,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R Z1393 u95 95),(R (R Z6543 u34 34) u98 98),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2399 u102 102),(R (R Z7745 u34 34) u98 98),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z732 15),(R (R Z5275 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1783,(R Z7051 u118 118),Z1783,Z1783⟩,(R Z2670 u36 36),Z3547⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3842,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1005,(R (R Z5527 u26 26) u90 90),Z1005,Z1005⟩,⟨(R Z2104 u33 33),(R Z7316 u88 88),(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z2965⟩,⟨⟨(R u65 Z437 65),(R (R Z4821 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5849,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2319,(R Z7542 u88 88),Z2319,Z2319⟩,(R u127 Z3153 127)⟩,⟨⟨(R u15 Z622 15),(R (R Z5102 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1444 u90 90),(R Z6887 u88 88),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R Z2479 u44 44),(R Z7792 u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3372⟩,⟨⟨(R u15 Z759 15),(R (R Z5335 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1880 38),(R (R Z7133 u34 34) u98 98),(R u38 Z1880 38),(R u38 Z1880 38)⟩,(R u49 Z2706 49),Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z889 u17 17) u26 26),Z5400,(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨(R u38 Z1944 38),(R Z7200 u118 118),(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u63 Z2826 63)⟩,⟨⟨Z287,Z3881,Z287,Z287⟩,⟨(R Z1074 u81 81),(R (R Z5571 u26 26) u90 90),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2142,(R Z7402 u88 88),Z2142,Z2142⟩,Z3018⟩,⟨⟨Z492,(R (R Z4911 u36 36) u100 100),Z492,Z492⟩,⟨Z1248,(R (R Z6131 u34 34) u98 98),Z1248,Z1248⟩,⟨(R u38 Z2356 38),(R (R Z7644 u34 34) u98 98),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3210⟩,⟨⟨Z692,(R (R Z5198 u36 36) u100 100),Z692,Z692⟩,⟨(R Z1497 u95 95),(R Z6948 u88 88),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u49 Z2543 49),Z3460⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3745,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z950,(R (R Z5427 u26 26) u90 90),Z950,Z950⟩,⟨Z2019,(R Z7236 u118 118),Z2019,Z2019⟩,Z2874⟩,⟨⟨(R u79 Z335 79),Z4768,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1090,(R (R Z5768 u36 36) u100 100),Z1090,Z1090⟩,⟨(R Z2214 u44 44),(R Z7459 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3071⟩,⟨⟨(R u15 Z531 15),(R (R Z4976 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1367,(R Z6388 u88 88),Z1367,Z1367⟩,⟨Z2378,(R (R Z7696 u34 34) u98 98),Z2378,Z2378⟩,(R u63 Z3244 63)⟩,⟨⟨Z714,(R (R Z5232 u26 26) u90 90),Z714,Z714⟩,⟨(R u96 Z1542 96),(R (R (R Z6999 u34 34) u98 98) u118 118),(R u96 Z1542 96),(R u96 Z1542 96)⟩,(R u113 Z2624 113),Z3517⟩⟩,⟨⟨⟨(R (R u4 Z164 4) u36 36),Z3793,(R (R u4 Z164 4) u36 36),(R (R u4 Z164 4) u36 36)⟩,⟨Z977,(R (R (R (R Z5511 u26 26) u36 36) u90 90) u100 100),Z977,Z977⟩,⟨Z2064,Z7274,Z2064,Z2064⟩,(R u49 Z2921 49)⟩,⟨⟨(R Z401 u68 68),Z4796,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1129,Z5823,Z1129,Z1129⟩,⟨(R u108 Z2281 108),(R (R Z7520 u88 88) u118 118),(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R u108 Z3117 108)⟩,⟨⟨Z594,Z5060,Z594,Z594⟩,⟨Z1404,(R (R Z6555 u34 34) u98 98),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7750 u34 34) u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3317⟩,⟨⟨(R u79 Z742 79),Z5307,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z7072 u34 34) u98 98),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,Z2682,Z3555⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3849,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1020 u68 68),(R (R (R (R Z5543 u26 26) u36 36) u90 90) u100 100),(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨(R Z2109 u33 33),(R (R Z7333 u34 34) u98 98),(R Z2109 u33 33),(R Z2109 u33 33)⟩,(R Z2987 u26 26)⟩,⟨⟨(R u65 Z447 65),(R (R Z4839 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1186,Z5859,Z1186,Z1186⟩,⟨Z2330,(R Z7561 u88 88),Z2330,Z2330⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z5108 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1468,Z6902,Z1468,Z1468⟩,⟨(R u108 Z2498 108),(R Z7828 u118 118),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3378⟩,⟨⟨(R u15 Z765 15),(R (R Z5342 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1911,Z7155,Z1911,Z1911⟩,(R u113 Z2739 113),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3701,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z911 u81 81) u90 90),Z5411,(R (R Z911 u81 81) u90 90),(R (R Z911 u81 81) u90 90)⟩,⟨Z1977,(R (R (R Z7205 u34 34) u88 88) u98 98),Z1977,Z1977⟩,(R u127 Z2841 127)⟩,⟨⟨(R Z296 u102 102),Z3886,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1078,(R (R Z5578 u26 26) u90 90),Z1078,Z1078⟩,⟨(R u108 Z2163 108),(R (R Z7409 u88 88) u118 118),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u63 Z3025 63)⟩,⟨⟨Z503,(R (R Z4942 u36 36) u100 100),Z503,Z503⟩,⟨Z1274,Z6155,Z1274,Z1274⟩,⟨Z2360,(R (R (R Z7650 u34 34) u98 98) u118 118),Z2360,Z2360⟩,(R (R Z3225 u118 118) u128 128)⟩,⟨⟨Z697,Z5207,Z697,Z697⟩,⟨Z1509,(R Z6955 u88 88),Z1509,Z1509⟩,(R u49 Z2550 49),Z3467⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z961,(R (R Z5466 u36 36) u100 100),Z961,Z961⟩,⟨Z2029,Z7245,Z2029,Z2029⟩,Z2882⟩,⟨⟨(R u79 Z344 79),Z4776,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1094,(R (R Z5772 u36 36) u100 100),Z1094,Z1094⟩,⟨(R u108 Z2223 108),(R Z7486 u118 118),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R Z3095 u44 44)⟩,⟨⟨(R u79 Z545 79),(R (R Z5014 u36 36) u100 100),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1375,(R (R Z6455 u34 34) u98 98),Z1375,Z1375⟩,⟨Z2386,(R Z7730 u118 118),Z2386,Z2386⟩,(R u127 Z3254 127)⟩,⟨⟨Z718,Z5241,Z718,Z718⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7032 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2635 113),Z3524⟩⟩,⟨⟨⟨Z194,Z3813,Z194,Z194⟩,⟨Z983,(R (R Z5516 u26 26) u90 90),Z983,Z983⟩,⟨(R (R Z2077 u100 100) u102 102),Z7287,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R u113 Z2946 113)⟩,⟨⟨Z406,(R (R Z4803 u36 36) u100 100),Z406,Z406⟩,⟨Z1154,Z5831,Z1154,Z1154⟩,⟨(R u108 (R Z2290 u100 100) 108),(R (R (R Z7524 u34 34) u88 88) u98 98),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,(R u63 Z3126 63)⟩,⟨⟨(R u108 Z604 108),Z5075,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u96 Z1426 96),(R (R (R Z6561 u34 34) u98 98) u118 118),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7757 u34 34) u98 98) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3323⟩,⟨⟨(R u79 Z747 79),Z5320,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z7091 u88 88),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,Z2691,Z3572⟩⟩,⟨⟨⟨(R u38 Z256 38),Z3860,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1025,(R (R (R (R Z5547 u26 26) u36 36) u90 90) u100 100),Z1025,Z1025⟩,⟨Z2115,(R (R Z7359 u34 34) u98 98),Z2115,Z2115⟩,Z2994⟩,⟨⟨Z455,(R (R Z4863 u36 36) u100 100),Z455,Z455⟩,⟨Z1194,Z5870,Z1194,Z1194⟩,⟨Z2340,(R (R Z7566 u88 88) u118 118),Z2340,Z2340⟩,Z3177⟩,⟨⟨(R u79 Z656 79),(R (R Z5112 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1478,(R (R Z6907 u34 34) u98 98),Z1478,Z1478⟩,(R u49 Z2515 49),Z3418⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z5359,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R (R Z1920 u97 97) u102 102),Z7176,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R Z2750 u118 118),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3716,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z915 u81 81) u90 90),Z5417,(R (R Z915 u81 81) u90 90),(R (R Z915 u81 81) u90 90)⟩,⟨Z2004,(R Z7211 u88 88),Z2004,Z2004⟩,(R u127 Z2850 127)⟩,⟨⟨Z300,Z4748,Z300,Z300⟩,⟨Z1082,(R (R Z5585 u26 26) u90 90),Z1082,Z1082⟩,⟨Z2169,(R (R Z7434 u34 34) u98 98),Z2169,Z2169⟩,(R u127 Z3050 127)⟩,⟨⟨(R Z509 u90 90),(R (R Z4966 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z6196 u34 34) u98 98),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2364,Z7682,Z2364,Z2364⟩,(R u63 Z3233 63)⟩,⟨⟨Z705,(R (R Z5222 u26 26) u90 90),Z705,Z705⟩,⟨(R u96 Z1528 96),(R Z6980 u118 118),(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R (R Z2593 u98 98) u118 118),Z3493⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z966 u81 81),(R (R Z5470 u36 36) u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u38 Z2034 38),(R (R Z7250 u34 34) u98 98),(R u38 Z2034 38),(R u38 Z2034 38)⟩,Z2891⟩,⟨⟨(R u4 Z359 4),Z4783,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨Z1108,(R (R Z5777 u36 36) u100 100),Z1108,Z1108⟩,⟨Z2241,(R Z7501 u88 88),Z2241,Z2241⟩,(R u108 Z3100 108)⟩,⟨⟨(R u79 Z556 79),(R (R Z5018 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1388 u95 95),(R (R Z6535 u34 34) u98 98),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2395 u102 102),(R (R Z7740 u34 34) u98 98),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 Z3260 127)⟩,⟨⟨Z722,(R (R Z5271 u36 36) u100 100),Z722,Z722⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z7038,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,Z2652,Z3542⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3828,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u4 Z989 4),(R (R (R (R Z5522 u26 26) u36 36) u90 90) u100 100),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2081 u100 100),(R (R (R Z7310 u34 34) u88 88) u98 98),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u113 Z2955 113)⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z4816 u26 26) u36 36) u90 90) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1171,Z5840,Z1171,Z1171⟩,⟨(R u108 (R Z2294 u100 100) 108),(R (R (R (R Z7529 u34 34) u88 88) u98 98) u118 118),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,(R u63 Z3139 63)⟩,⟨⟨Z618,(R (R Z5088 u26 26) u90 90),Z618,Z618⟩,⟨Z1430,(R (R Z6568 u34 34) u98 98),Z1430,Z1430⟩,⟨(R Z2475 u44 44),(R (R Z7765 u34 34) u98 98),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3352⟩,⟨⟨(R u79 Z753 79),(R (R Z5328 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1817 u97 97),(R (R Z7118 u34 34) u98 98),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R Z2697 u100 100),Z3579⟩⟩,⟨⟨⟨(R u38 Z263 38),Z3868,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1052,(R (R Z5559 u26 26) u90 90),Z1052,Z1052⟩,⟨Z2125,(R Z7368 u118 118),Z2125,Z2125⟩,Z3005⟩,⟨⟨Z472,Z4880,Z472,Z472⟩,⟨(R Z1203 u32 32),(R Z6048 u88 88),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2344,(R (R Z7590 u34 34) u98 98),Z2344,Z2344⟩,Z3196⟩,⟨⟨(R u79 Z660 79),(R (R Z5152 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1482,(R Z6915 u118 118),Z1482,Z1482⟩,(R u113 Z2526 113),Z3434⟩,⟨⟨(R u79 Z791 79),(R (R Z5377 u36 36) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1927 38),Z7185,(R u38 Z1927 38),(R u38 Z1927 38)⟩,Z2768,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3684,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z885 u17 17) u26 26),Z5392,(R (R Z885 u17 17) u26 26),(R (R Z885 u17 17) u26 26)⟩,⟨(R u38 Z1938 38),(R (R Z7192 u34 34) u98 98),(R u38 Z1938 38),(R u38 Z1938 38)⟩,(R u63 Z2811 63)⟩,⟨⟨Z281,Z3878,Z281,Z281⟩,⟨(R Z1070 u81 81),(R (R Z5565 u26 26) u90 90),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2134 u97 97),(R Z7397 u118 118),(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R Z3015 u90 90)⟩,⟨⟨(R Z485 u26 26),Z4900,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1208 u32 32),Z6088,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2351,(R (R Z7596 u34 34) u98 98),Z2351,Z2351⟩,Z3201⟩,⟨⟨Z689,Z5186,Z689,Z689⟩,⟨(R Z1494 u95 95),Z6935,(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3454⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z941 u17 17),(R (R Z5424 u26 26) u90 90),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2013,(R (R Z7228 u34 34) u98 98),Z2013,Z2013⟩,Z2870⟩,⟨⟨(R u79 Z328 79),(R (R Z4758 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1087,(R (R Z5762 u36 36) u100 100),Z1087,Z1087⟩,⟨(R Z2187 u98 98),(R (R Z7450 u34 34) u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u15 Z517 15),(R (R Z4973 u26 26) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1363,(R (R (R Z6363 u34 34) u88 88) u98 98),Z1363,Z1363⟩,⟨Z2371,(R (R Z7693 u34 34) u98 98),Z2371,Z2371⟩,(R u63 Z3239 63)⟩,⟨⟨Z711,(R (R Z5229 u26 26) u90 90),Z711,Z711⟩,⟨Z1536,(R (R Z6994 u34 34) u98 98),Z1536,Z1536⟩,(R u113 Z2621 113),Z3501⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3771,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z973 4),Z5503,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u38 Z2046 38),(R (R Z7256 u34 34) u98 98),(R u38 Z2046 38),(R u38 Z2046 38)⟩,(R (R (R Z2911 u88 88) u118 118) u128 128)⟩,⟨⟨Z383,(R (R Z4789 u36 36) u100 100),Z383,Z383⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5786 u36 36) u100 100),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u108 Z2275 108),(R (R (R Z7512 u34 34) u88 88) u98 98),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u108 Z3111 108)⟩,⟨⟨(R u4 Z576 4),Z5057,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨Z1394,(R (R Z6544 u34 34) u98 98),Z1394,Z1394⟩,⟨(R Z2400 u102 102),(R (R (R Z7746 u34 34) u98 98) u118 118),(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z734 15),(R (R Z5276 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z7058 u34 34) u98 98),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R Z2671 u36 36),Z3550⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3845,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1011,(R (R Z5528 u26 26) u90 90),Z1011,Z1011⟩,⟨(R Z2105 u33 33),(R Z7317 u88 88),(R Z2105 u33 33),(R Z2105 u33 33)⟩,Z2968⟩,⟨⟨(R u65 Z440 65),(R (R Z4822 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5853,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2326,(R (R Z7550 u88 88) u118 118),Z2326,Z2326⟩,(R u127 Z3154 127)⟩,⟨⟨(R u15 Z630 15),(R (R Z5103 u26 26) u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1447,(R (R Z6891 u34 34) u98 98),Z1447,Z1447⟩,⟨(R u108 Z2491 108),(R Z7796 u118 118),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3373⟩,⟨⟨(R u15 Z760 15),(R (R Z5336 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1887,(R (R Z7134 u34 34) u98 98),Z1887,Z1887⟩,(R u49 Z2707 49),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z902,Z5402,Z902,Z902⟩,⟨(R u38 (R Z1946 u34 34) 38),Z7201,(R u38 (R Z1946 u34 34) 38),(R u38 (R Z1946 u34 34) 38)⟩,(R u127 Z2834 127)⟩,⟨⟨Z290,Z3882,Z290,Z290⟩,⟨(R Z1075 u81 81),(R (R Z5573 u26 26) u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2143,(R Z7404 u88 88),Z2143,Z2143⟩,(R u63 Z3019 63)⟩,⟨⟨Z496,(R (R Z4923 u26 26) u90 90),Z496,Z496⟩,⟨Z1254,(R (R Z6132 u34 34) u98 98),Z1254,Z1254⟩,⟨(R u38 Z2357 38),(R (R Z7645 u34 34) u98 98),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3213⟩,⟨⟨Z693,Z5201,Z693,Z693⟩,⟨(R Z1499 u95 95),(R (R (R Z6949 u34 34) u88 88) u98 98),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u49 Z2545 49),Z3462⟩⟩,⟨⟨⟨Z88,Z3747,Z88,Z88⟩,⟨Z951,(R (R Z5428 u26 26) u90 90),Z951,Z951⟩,⟨Z2024,(R (R Z7238 u34 34) u98 98),Z2024,Z2024⟩,Z2875⟩,⟨⟨(R u79 Z340 79),Z4769,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1091,(R (R Z5769 u36 36) u100 100),Z1091,Z1091⟩,⟨(R u108 Z2217 108),(R Z7466 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3086⟩,⟨⟨(R u79 Z539 79),(R (R Z4978 u26 26) u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1369,(R (R Z6396 u88 88) u118 118),Z1369,Z1369⟩,⟨Z2380,Z7698,Z2380,Z2380⟩,(R u63 Z3245 63)⟩,⟨⟨Z715,(R (R Z5234 u26 26) u90 90),Z715,Z715⟩,⟨(R Z1551 u90 90),(R (R Z7000 u34 34) u98 98),(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R u113 Z2632 113),Z3519⟩⟩,⟨⟨⟨(R (R u4 Z165 4) u36 36),Z3799,(R (R u4 Z165 4) u36 36),(R (R u4 Z165 4) u36 36)⟩,⟨(R u4 Z978 4),(R (R Z5513 u26 26) u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2065,Z7275,Z2065,Z2065⟩,(R u49 Z2932 49)⟩,⟨⟨(R Z403 u88 88),Z4797,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1130,Z5824,Z1130,Z1130⟩,⟨(R u108 Z2284 108),(R Z7521 u88 88),(R u108 Z2284 108),(R u108 Z2284 108)⟩,(R Z3119 u128 128)⟩,⟨⟨(R u108 Z595 108),(R (R Z5063 u36 36) u100 100),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1414,(R (R Z6556 u34 34) u98 98),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7752 u34 34) u98 98) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3318⟩,⟨⟨(R u79 Z743 79),Z5311,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1791 u33 33),(R Z7080 u118 118),(R Z1791 u33 33),(R Z1791 u33 33)⟩,Z2684,Z3559⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3854,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R (R (R Z5544 u26 26) u36 36) u90 90) u100 100),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2110,(R (R Z7355 u34 34) u98 98),Z2110,Z2110⟩,(R Z2989 u26 26)⟩,⟨⟨(R u65 Z449 65),(R (R Z4860 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1188,Z5863,Z1188,Z1188⟩,⟨Z2331,(R (R Z7562 u88 88) u118 118),Z2331,Z2331⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z5109 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1470,(R Z6903 u88 88),Z1470,Z1470⟩,⟨(R Z2504 u128 128),Z7831,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3395⟩,⟨⟨(R u15 Z767 15),Z5345,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1912,(R Z7168 u118 118),Z1912,Z1912⟩,(R u113 Z2743 113),Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3703,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z912 u81 81) u90 90),Z5412,(R (R Z912 u81 81) u90 90),(R (R Z912 u81 81) u90 90)⟩,⟨Z1978,(R Z7206 u88 88),Z1978,Z1978⟩,(R u127 Z2846 127)⟩,⟨⟨(R Z297 u102 102),Z4735,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1079,(R (R Z5580 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u108 Z2165 108),(R (R Z7413 u34 34) u98 98),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u63 Z3037 63)⟩,⟨⟨(R Z506 u90 90),Z4949,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1280,Z6156,Z1280,Z1280⟩,⟨Z2361,(R (R Z7651 u34 34) u98 98),Z2361,Z2361⟩,(R (R Z3227 u118 118) u128 128)⟩,⟨⟨Z702,(R (R Z5208 u26 26) u90 90),Z702,Z702⟩,⟨Z1510,(R Z6956 u88 88),Z1510,Z1510⟩,(R u113 Z2569 113),Z3488⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z963,(R (R Z5467 u36 36) u100 100),Z963,Z963⟩,⟨Z2030,(R Z7246 u118 118),Z2030,Z2030⟩,Z2883⟩,⟨⟨(R u79 Z346 79),Z4777,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1095,(R (R Z5773 u36 36) u100 100),Z1095,Z1095⟩,⟨(R u108 Z2224 108),(R Z7488 u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R Z3096 u44 44)⟩,⟨⟨(R u79 Z550 79),(R (R Z5015 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1376,(R (R Z6456 u34 34) u98 98),Z1376,Z1376⟩,⟨Z2387,(R (R Z7735 u34 34) u98 98),Z2387,Z2387⟩,(R u127 Z3255 127)⟩,⟨⟨Z719,(R (R Z5248 u36 36) u100 100),Z719,Z719⟩,⟨(R u96 Z1644 96),(R Z7034 u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2636 113),Z3525⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3817,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u4 Z984 4),(R (R Z5517 u26 26) u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z7290 u118 118),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u113 Z2947 113)⟩,⟨⟨(R u1 Z408 1),Z4810,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1155,Z5832,Z1155,Z1155⟩,⟨(R u108 Z2291 108),(R (R (R Z7525 u34 34) u88 88) u98 98),(R u108 Z2291 108),(R u108 Z2291 108)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u108 Z607 108),(R (R Z5078 u36 36) u100 100),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u96 Z1427 96),(R (R (R Z6563 u34 34) u98 98) u118 118),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7758 u34 34) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3324⟩,⟨⟨(R u79 Z748 79),Z5324,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z7093 u88 88) u118 118),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R Z2694 u100 100),Z3574⟩⟩,⟨⟨⟨Z258,Z3861,Z258,Z258⟩,⟨(R Z1046 u17 17),(R (R (R (R Z5548 u26 26) u36 36) u90 90) u100 100),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2116,(R (R (R Z7360 u34 34) u98 98) u118 118),Z2116,Z2116⟩,Z2997⟩,⟨⟨Z459,(R (R Z4864 u36 36) u100 100),Z459,Z459⟩,⟨Z1195,Z6032,Z1195,Z1195⟩,⟨Z2341,(R (R Z7568 u34 34) u98 98),Z2341,Z2341⟩,Z3182⟩,⟨⟨(R u79 Z657 79),(R (R Z5114 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1479,Z6910,Z1479,Z1479⟩,(R u49 Z2518 49),Z3420⟩,⟨⟨(R u79 Z788 79),Z5360,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1922 u97 97) u102 102),Z7177,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,(R u38 Z2761 38),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3718,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z917,(R (R Z5418 u26 26) u90 90),Z917,Z917⟩,⟨Z2006,(R Z7212 u88 88),Z2006,Z2006⟩,(R u127 Z2852 127)⟩,⟨⟨(R u15 Z305 15),Z4751,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1083,Z5590,Z1083,Z1083⟩,⟨(R u108 Z2174 108),Z7441,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u127 Z3051 127)⟩,⟨⟨(R Z510 u90 90),(R (R Z4967 u26 26) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z6255 u34 34) u98 98),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u38 Z2365 38),(R Z7683 u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u63 Z3234 63)⟩,⟨⟨Z706,(R (R Z5223 u26 26) u90 90),Z706,Z706⟩,⟨(R u96 Z1529 96),(R (R Z6982 u34 34) u98 98),(R u96 Z1529 96),(R u96 Z1529 96)⟩,Z2594,Z3495⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z967 u81 81),(R (R Z5471 u36 36) u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2038,(R (R Z7251 u34 34) u98 98),Z2038,Z2038⟩,(R (R Z2906 u118 118) u128 128)⟩,⟨⟨(R u4 Z365 4),Z4784,(R u4 Z365 4),(R u4 Z365 4)⟩,⟨Z1110,(R (R Z5778 u36 36) u100 100),Z1110,Z1110⟩,⟨(R u108 Z2269 108),(R (R (R Z7502 u34 34) u88 88) u98 98),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3101⟩,⟨⟨(R u79 Z557 79),(R (R Z5019 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1389 u95 95),(R (R Z6536 u34 34) u98 98),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2396 u102 102),(R (R Z7741 u34 34) u98 98),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩,⟨⟨Z723,(R (R Z5272 u36 36) u100 100),Z723,Z723⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R Z7039 u88 88),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,Z2658,Z3543⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3829,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u4 Z990 4),(R (R Z5524 u26 26) u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z7311 u88 88),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u113 Z2956 113)⟩,⟨⟨(R u1 Z423 1),(R (R Z4818 u26 26) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1174,Z5843,Z1174,Z1174⟩,⟨Z2295,(R (R (R Z7530 u34 34) u88 88) u98 98),Z2295,Z2295⟩,(R u63 Z3140 63)⟩,⟨⟨(R u15 Z619 15),(R (R Z5092 u36 36) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u96 Z1437 96),(R Z6624 u118 118),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R Z2476 u44 44),(R (R (R Z7766 u34 34) u98 98) u118 118),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3353⟩,⟨⟨(R u79 Z755 79),(R (R (R (R Z5330 u26 26) u36 36) u90 90) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1871,(R (R Z7128 u34 34) u98 98),Z1871,Z1871⟩,(R Z2698 u100 100),Z3585⟩⟩,⟨⟨⟨(R u38 Z267 38),Z3873,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1053,(R (R Z5560 u26 26) u90 90),Z1053,Z1053⟩,⟨Z2128,Z7382,Z2128,Z2128⟩,Z3008⟩,⟨⟨(R Z480 u26 26),Z4885,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1204 u32 32),Z6060,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2345,(R (R Z7591 u34 34) u98 98),Z2345,Z2345⟩,Z3197⟩,⟨⟨Z669,Z5167,Z669,Z669⟩,⟨Z1483,Z6916,Z1483,Z1483⟩,(R u113 Z2527 113),Z3437⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5378 u36 36) u100 100),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u38 Z1928 38),(R Z7186 u118 118),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u38 Z2769 38),Z3671⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30532 ok30532)
