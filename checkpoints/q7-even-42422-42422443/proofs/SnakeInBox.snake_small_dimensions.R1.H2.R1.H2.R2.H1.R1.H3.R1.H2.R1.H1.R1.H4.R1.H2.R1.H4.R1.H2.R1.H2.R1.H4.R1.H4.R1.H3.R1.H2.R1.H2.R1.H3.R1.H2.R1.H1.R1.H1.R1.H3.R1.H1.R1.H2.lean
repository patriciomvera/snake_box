import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s36018 : Store4 := (node (node (node (node (node (node (lf 1161964988953346054) (lf 3391869) (lf 1044956066809086000) (lf 1161964988953346054)) (node (lf 101716168335497) (lf 105560632983576) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523139655) (lf 1098953083654496264) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147447) (lf 1044957723861254236) (lf 8121147447) (lf 8121147447))) (node (node (lf 7453250302387237781643) (lf 105564391891008) (lf 118753162035260) (lf 7453250302387237781643)) (node (lf 3959873587) (lf 1117015863360159772) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748167) (lf 1004423673115541524) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329366109) (lf 891789696731414540) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 46731190542357) (lf 15033720916) (lf 46731190542357) (lf 46731190542357)) (node (lf 67623924883483) (lf 963865985285799982) (lf 67623924883483) (lf 67623924883483)) (node (lf 9445746397716005191840) (lf 127550328922160) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3285391) (lf 9002902902068126203924) (lf 3285391) (lf 3285391))) (node (node (lf 720662262378037388) (lf 1008906381753237520) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1876165) (lf 9298276019115222040654) (lf 1876165) (lf 1876165)) (node (lf 16846266603) (lf 1004423676336767044) (lf 16846266603) (lf 16846266603)) (node (lf 3260743) (lf 1062942977796210730) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000343173) (lf 864780748316999696) (lf 9002893911361545863218) (lf 10000343173)) (node (lf 129205167022219) (lf 1135024762163740696) (lf 129205167022219) (lf 129205167022219)) (node (lf 62127843434513) (lf 1004410478438940684) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528306077753) (lf 8117233999950018412552) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301985295) (lf 123156980588590) (lf 8117459212916736180292) (lf 5301985295)) (node (lf 499769) (lf 123157785935930) (lf 499769) (lf 499769)) (node (lf 15101272279) (lf 1004421475300212774) (lf 15101272279) (lf 15101272279)) (node (lf 139104664527069) (lf 9003001976861882023948) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429642899) (lf 119859854573658) (lf 14429642899) (lf 14429642899)) (node (lf 499771) (lf 1117015865104990262) (lf 499771) (lf 499771)) (node (lf 1925315) (lf 1004423675128807474) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 8560280123490093989908) (lf 3375389) (lf 3375389))) (node (node (lf 1319067) (lf 1008919575892967440) (lf 1319067) (lf 1319067)) (node (lf 14564253893) (lf 9150566962934502342742) (lf 14564253893) (lf 14564253893)) (node (lf 7584211023) (lf 1004423676470984774) (lf 7584211023) (lf 7584211023)) (node (lf 3227987) (lf 909828284765110320) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13355835527) (lf 113262784528408) (lf 990893079265771576) (lf 13355835527)) (node (lf 401421) (lf 783712102706954268) (lf 401421) (lf 401421)) (node (lf 133605361344659) (lf 1062972117002059788) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905641238745) (lf 8117513223126915891208) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 44531361882121) (lf 878307492936286266) (lf 9002920943954426413126) (lf 44531361882121)) (node (lf 135802102669491) (lf 136350717116500) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 1004418177033715754) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 972858889278455828) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 92368640606224) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 9298086860234290741312) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 1062972119954849848) (lf 7047274567) (lf 7047274567)) (node (lf 3359023) (lf 882796790993616934) (lf 3359023) (lf 3359023))) (node (node (lf 2214830105) (lf 1116971880479064080) (lf 2214830105) (lf 2214830105)) (node (lf 58829979639883) (lf 630578720997998600) (lf 58829979639883) (lf 58829979639883)) (node (lf 111225898279995991730552880) (lf 1044946171204460618) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3539291) (lf 129749620326448) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11342585993) (lf 837759151358033948) (lf 9003002001051137835064) (lf 11342585993)) (node (lf 1071961176664260774) (lf 9298023790048298139676) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133264076869) (lf 105013293056020) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389615675) (lf 765688906493804556) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570256915) (lf 123158390112320) (lf 8117540285406610391122) (lf 5570256915)) (node (lf 8120705081) (lf 864786791604420654) (lf 8120705081) (lf 8120705081)) (node (lf 139103053766813) (lf 122608700391472) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067521) (lf 882786895388966932) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129237020685) (lf 783718703803252752) (lf 51129237020685) (lf 51129237020685)) (node (lf 1153027620231119008) (lf 981897974504915022) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 197919610052710) (lf 122610311200828) (lf 197919610052710) (lf 197919610052710)) (node (lf 3375425) (lf 1062942977795948586) (lf 3375425) (lf 3375425))) (node (node (lf 1368103) (lf 15033761816) (lf 1368103) (lf 1368103)) (node (lf 14832722117) (lf 909801897895477256) (lf 14832722117) (lf 14832722117)) (node (lf 8389566579) (lf 1004423677276291154) (lf 8389566579) (lf 8389566579)) (node (lf 3375473) (lf 1062960569982206000) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1099005860212703280) (lf 1335429)) (node (lf 101166412513416) (lf 981897974504865816) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644900102929465414) (lf 1004384090159480844) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712130775) (lf 1062977068226936936) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321394720907) (lf 15033761955) (lf 972892974139195452) (lf 86321394720907)) (node (lf 133603213598867) (lf 95668786593838) (lf 133603213598867) (lf 133603213598867)) (node (lf 118211661586583) (lf 1062972117538930708) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658419804) (lf 972854491232043020) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85771907383428) (lf 136352529055828) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 1116988373153480750) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 134153237332016) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 945837291111841812) (lf 3227913) (lf 3227913))) (node (node (lf 990878240020267148) (lf 1008908580776525840) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 47834057990151) (lf 1135024762163740756) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943787) (lf 1062957271447494724) (lf 16040943787) (lf 16040943787)) (node (lf 3244363) (lf 8707908131370195288106) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221666949) (lf 123158389719056) (lf 8560262125584258891826) (lf 13221666949)) (node (lf 1053944578863022218) (lf 138553498501144) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1513271052884099088) (lf 1004413776973873164) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 113643749955258445950943288) (lf 828737101985349640) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13892722831) (lf 1135014320159031342) (lf 1098986069003206724) (lf 13892722831)) (node (lf 958525) (lf 123158188589120) (lf 958525) (lf 958525)) (node (lf 136354476007638) (lf 1098983323579875366) (lf 136354476007638) (lf 136354476007638)) (node (lf 1153060609606910172) (lf 7231871355800711905300) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 31337759285257) (lf 15033303107) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107771) (lf 864793390553235514) (lf 8389107771) (lf 8389107771)) (node (lf 1597603) (lf 1099000916571226162) (lf 1597603) (lf 1597603)) (node (lf 3522845) (lf 9003074038853966594068) (lf 3522845) (lf 3522845))) (node (node (lf 1826977) (lf 79172354080784) (lf 1826977) (lf 1826977)) (node (lf 14564253833) (lf 1135030265761988694) (lf 14564253833) (lf 14564253833)) (node (lf 16040943791) (lf 1062972120894373958) (lf 16040943791) (lf 16040943791)) (node (lf 3359063) (lf 990893079265738800) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7305658333200028598407) (lf 117660831105048) (lf 7748515317645549535288) (lf 7305658333200028598407)) (node (lf 892989) (lf 819740899725983772) (lf 892989) (lf 892989)) (node (lf 1089990970752647314) (lf 860278798225293332) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141303956185273) (lf 666609713886167052) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 82209907429036952849072136) (lf 981891933633462330) (lf 9003002008747719229510) (lf 82209907429036952849072136)) (node (lf 9076653869361651925158) (lf 1117010366607327318) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605909) (lf 1044957720505810986) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056431) (lf 1098959680723877908) (lf 2056431) (lf 2056431))) (node (node (lf 10537361555) (lf 79170474541072) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 1135012667535818816) (lf 1581247) (lf 1581247)) (node (lf 16577798375) (lf 107758515421244) (lf 16577798375) (lf 16577798375)) (node (lf 3326257) (lf 882796791798988838) (lf 3326257) (lf 3326257))) (node (node (lf 4362346521) (lf 864776894657298456) (lf 4362346521) (lf 4362346521)) (node (lf 12175328513094792527882) (lf 1004393985495842824) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577896691) (lf 1098989367538040895) (lf 16577896691) (lf 16577896691)) (node (lf 3514795) (lf 972885277557686320) (lf 3514795) (lf 3514795)))) (node (node (node (lf 5033271307) (lf 107212853379100) (lf 107757508788284) (lf 5033271307)) (node (lf 4362477615) (lf 1008919576698273820) (lf 4362477615) (lf 4362477615)) (node (lf 48933972254741) (lf 1004410478975811604) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980599003) (lf 76969840869388) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013707411) (lf 1135012670153392192) (lf 9003002015344788996178) (lf 12013707411)) (node (lf 136902151184567) (lf 864786793483468846) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353181) (lf 111063492804656) (lf 16980353181) (lf 16980353181)) (node (lf 17249050873) (lf 972858889278554132) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127537679366701088780) (lf 963862688898400272) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 565315) (lf 8043744299713359953998) (lf 565315) (lf 565315)) (node (lf 136904835915945) (lf 129749620613180) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506497) (lf 7969822195638356869162) (lf 3506497) (lf 3506497))) (node (node (lf 100617059377319) (lf 864786790262095896) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832722061) (lf 945830694914506760) (lf 14832722061) (lf 14832722061)) (node (lf 8389566549) (lf 1062972121699680338) (lf 8389566549) (lf 8389566549)) (node (lf 3506545) (lf 120952453726256) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 7969822200036403380274) (lf 1597575)) (node (lf 1044936279962468488) (lf 119852807913496) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 113813078204559) (lf 105012756086796) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577781975) (lf 1099005860212703327) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940485) (lf 136352529449080) (lf 1062968266563715132) (lf 9731940485)) (node (lf 1089973376418857106) (lf 927841590071377974) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798002144061472918) (lf 1004400584578973734) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852565098911132447113276) (lf 7748515293456293724172) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10470203524) (lf 123159664943190) (lf 10470203524) (lf 10470203524)) (node (lf 1126004372998078634) (lf 864791191529979958) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990885) (lf 1004403883919212594) (lf 1990885) (lf 1990885)) (node (lf 3326221) (lf 1098959680724140052) (lf 3326221) (lf 3326221))) (node (node (lf 270351) (lf 8043645186436697161744) (lf 270351) (lf 270351)) (node (lf 12027736550504384708614) (lf 15033303124) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9224444023324234301610) (lf 909835982755938374) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178833) (lf 97861903990832) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2617319431) (lf 1135014318145765392) (lf 8707908135768241799218) (lf 2617319431)) (node (lf 7315267627) (lf 837761900137103388) (lf 7315267627) (lf 7315267627)) (node (lf 63227757764691) (lf 972854491702034444) (lf 63227757764691) (lf 63227757764691)) (node (lf 136905775554777) (lf 1062924286098276360) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13892706439) (lf 107214598209590) (lf 8707809066472044118084) (lf 13892706439)) (node (lf 1499191) (lf 113260972638286) (lf 1499191) (lf 1499191)) (node (lf 67626072694811) (lf 860285396771553322) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056863) (lf 801722100888240148) (lf 1056863) (lf 1056863))) (node (node (lf 84626873552489231146975240) (lf 138553498820732) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389140541) (lf 123157785247802) (lf 8389140541) (lf 8389140541)) (node (lf 15638241477) (lf 1004411580903374904) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 91263492030502) (lf 3490079) (lf 3490079))) (node (node (lf 1826971) (lf 1008923973939544080) (lf 1826971) (lf 1826971)) (node (lf 15637979273) (lf 1117015867520909402) (lf 15637979273) (lf 15637979273)) (node (lf 1076488969238724782) (lf 1099000917913403462) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3539287) (lf 107756703416368) (lf 3539287) (lf 3539287)))) (node (node (node (lf 145137145552902) (lf 10939662360) (lf 1044936275599687736) (lf 145137145552902)) (node (lf 1433647) (lf 837755298235498524) (lf 1433647) (lf 1433647)) (node (lf 64327403610195) (lf 105013292957716) (lf 64327403610195) (lf 64327403610195)) (node (lf 9445854497302812360888) (lf 7969660049559096819724) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 720655664502898824) (lf 1116994973108994106) (lf 9002983996548232970314) (lf 720655664502898824)) (node (lf 1515577) (lf 1117012565630582874) (lf 1515577) (lf 1515577)) (node (lf 1567320846287716436) (lf 105015306240048) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 2023647) (lf 8560090972305744085012) (lf 2023647) (lf 2023647))) (node (node (lf 12550627475) (lf 1134986279256260624) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 1008926176184057920) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 122609103093820) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 8117459196424061763622) (lf 3424567) (lf 3424567))) (node (node (lf 15100813469) (lf 85769423388696) (lf 15100813469) (lf 15100813469)) (node (lf 15772278987) (lf 1004400582565707784) (lf 15772278987) (lf 15772278987)) (node (lf 16577880275) (lf 122610042732624) (lf 16577880275) (lf 16577880275)) (node (lf 3178857) (lf 108857020432432) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9597722763) (lf 123158389817372) (lf 1044942872669356092) (lf 9597722763)) (node (lf 62126769446959) (lf 123155771981852) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327672045589) (lf 1004413777510744084) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250203) (lf 972854491231944716) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013756563) (lf 963883583041880142) (lf 9003056064037875679324) (lf 12013756563)) (node (lf 1116998273120780456) (lf 1008919577906233390) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778327) (lf 12818448432) (lf 778327) (lf 778327)) (node (lf 17249018049) (lf 882786896194338836) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663781805736230924) (lf 1134999474738790416) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 9298122896727891165262) (lf 1614019) (lf 1614019)) (node (lf 16712016041) (lf 1004411581708681284) (lf 16712016041) (lf 16712016041)) (node (lf 3195205) (lf 909820588183748650) (lf 3195205) (lf 3195205))) (node (node (lf 127005875314855) (lf 864791188308672536) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906414733) (lf 990866691188293640) (lf 15906414733) (lf 15906414733)) (node (lf 1135043461982863588) (lf 1004423677678944344) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3375481) (lf 972892974139195440) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335443) (lf 878287698908119056) (lf 972875381952970802) (lf 1335443)) (node (lf 3154468875) (lf 138546787287064) (lf 3154468875) (lf 3154468875)) (node (lf 999912930287337614) (lf 1004403881369075724) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2039929) (lf 6789032397843495747592) (lf 2039929) (lf 2039929))) (node (node (lf 1171471) (lf 864786796906020910) (lf 1098999263142838332) (lf 1171471)) (node (lf 4094058517) (lf 1116992774421282870) (lf 4094058517) (lf 4094058517)) (node (lf 48934106603545) (lf 1004410480183771174) (lf 48934106603545) (lf 48934106603545)) (node (lf 139105067180253) (lf 8117513225325939146764) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5838675991) (lf 1135024766928781398) (lf 5838675991) (lf 5838675991)) (node (lf 4362575931) (lf 1116992771199762486) (lf 4362575931) (lf 4362575931)) (node (lf 1990887) (lf 1004410480989077554) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 9002956945263654748180) (lf 3424537) (lf 3424537))) (node (node (lf 778267) (lf 9298023783451228373008) (lf 778267) (lf 778267)) (node (lf 15503909063) (lf 138546787516500) (lf 15503909063) (lf 15503909063)) (node (lf 16980484331) (lf 1004418178912763974) (lf 16980484331) (lf 16980484331)) (node (lf 3293521) (lf 1098976173398310960) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10134560903) (lf 95668450738200) (lf 891813885987225656) (lf 10134560903)) (node (lf 4093992973) (lf 92369446633500) (lf 4093992973) (lf 4093992973)) (node (lf 102158438020455122562727954) (lf 1044940126306500620) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905775325369) (lf 882780298319200264) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 26939175854093) (lf 107214598438966) (lf 9002983993249698086980) (lf 26939175854093)) (node (lf 93696104730989123407855638) (lf 117659019165780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 882798991828877354) (lf 138003542139091) (lf 138003542139091)) (node (lf 974943) (lf 891794094777827348) (lf 974943) (lf 974943))) (node (node (lf 84628054252200188107210760) (lf 138549404860528) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 499741) (lf 7896134310629814681664) (lf 499741) (lf 499741)) (node (lf 1099008067021611204) (lf 1004423675531460664) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3309863) (lf 990883183661023270) (lf 3309863) (lf 3309863))) (node (node (lf 1564815) (lf 981863891120898064) (lf 1564815) (lf 1564815)) (node (lf 127556637982856) (lf 1135043460572610680) (lf 127556637982856) (lf 127556637982856)) (node (lf 62129722499121) (lf 972888576562495562) (lf 62129722499121) (lf 62129722499121)) (node (lf 3277145) (lf 115454224334896) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11342520455) (lf 107213659275292) (lf 8117513249515194957880) (lf 11342520455)) (node (lf 96218744414351) (lf 864776895999770652) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995624981) (lf 1004400583371014164) (lf 51132995624981) (lf 51132995624981)) (node (lf 9445854496202495295672) (lf 747674507984289804) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 87970662154376) (lf 107215269298240) (lf 1044953867785797712) (lf 87970662154376)) (node (lf 35737953558553) (lf 136350717116528) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218715) (lf 12818284592) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445859000902036996286) (lf 828743700665794580) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698373275) (lf 7895909104260166680592) (lf 14698373275) (lf 14698373275)) (node (lf 96718788228421268288176160) (lf 1135030264285593664) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 9076870068535266164902) (lf 118760074313788) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440955) (lf 93462515286058) (lf 3440955) (lf 3440955))) (node (node (lf 1008911880453062800) (lf 113260972589080) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15772246155) (lf 891817738707189768) (lf 15772246155) (lf 15772246155)) (node (lf 16309182643) (lf 134155384815696) (lf 16309182643) (lf 16309182643)) (node (lf 3342697) (lf 1098987168514752560) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11476787339) (lf 1135014318951071772) (lf 1062958370958917692) (lf 11476787339)) (node (lf 7583703057) (lf 8043744272225569259548) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 972882532805312532) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 1098955282677366796) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 1135020368882270286) (lf 1220629) (lf 1220629)) (node (lf 136352328261800) (lf 95665028497454) (lf 136352328261800) (lf 136352328261800)) (node (lf 1827031) (lf 122609640030256) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 8707745989688981749780) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 1008901983706660880) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 9298140911126400680014) (lf 1613893) (lf 1613893)) (node (lf 7449960523) (lf 1004418178778546244) (lf 7449960523) (lf 7449960523)) (node (lf 3342661) (lf 1044928579018129450) (lf 3342661) (lf 3342661))) (node (node (lf 8486322024707362447522) (lf 1116992771199516696) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129755929673868) (lf 1062954524547579912) (lf 129755929673868) (lf 129755929673868)) (node (lf 138554908754148) (lf 1062972122102333528) (lf 138554908754148) (lf 138554908754148)) (node (lf 3539321) (lf 990910671452045360) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 1106053) (lf 3416479) (lf 1062970465587003440) (lf 1106053)) (node (lf 128105521160359) (lf 1116998268757737496) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028331806795) (lf 1099000913752653832) (lf 61028331806795) (lf 61028331806795)) (node (lf 7986667575) (lf 1062970465587028060) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155085) (lf 107215269986368) (lf 120952453726268) (lf 1155085)) (node (lf 102816619585683) (lf 1135030261869674524) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441748119) (lf 1044916484390510612) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329366077) (lf 909804095509331980) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5704458261) (lf 15033073731) (lf 5704458261) (lf 5704458261)) (node (lf 94905178124558541550665770) (lf 981880383795314734) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1153045214564941984) (lf 129755190755376) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3350935) (lf 7748542319452104507412) (lf 3350935) (lf 3350935))) (node (node (lf 8117288054694580748428) (lf 819734304535265296) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613957) (lf 981902372551442516) (lf 1613957) (lf 1613957)) (node (lf 15906726091) (lf 1044942872669577284) (lf 15906726091) (lf 15906726091)) (node (lf 3293511) (lf 8117540263416377835562) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 878307490117713936) (lf 7969885250431186681906) (lf 13221568645)) (node (lf 837765199679471754) (lf 123159932780568) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 184725470322766) (lf 891789698409218060) (lf 184725470322766) (lf 184725470322766)) (node (lf 66528305946681) (lf 8707529810309797806088) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9731956875) (lf 123158389964846) (lf 9002902928456405270596) (lf 9731956875)) (node (lf 466965) (lf 927847087629516864) (lf 466965) (lf 466965)) (node (lf 136904298930391) (lf 1004423674323501094) (lf 136904298930391) (lf 136904298930391)) (node (lf 9445872513900345131228) (lf 8707908114877520871436) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12282159239) (lf 1117012567442522202) (lf 12282159239) (lf 12282159239)) (node (lf 4094124061) (lf 1116992771199991862) (lf 4094124061) (lf 4094124061)) (node (lf 1925283) (lf 1044940128856637490) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 9003001981259928535060) (lf 3391773) (lf 3391773))) (node (node (lf 1319063) (lf 927820695592353808) (lf 1319063) (lf 1319063)) (node (lf 15637995717) (lf 9298140915524447191126) (lf 15637995717) (lf 15637995717)) (node (lf 7584210991) (lf 1044943972181205062) (lf 7584210991) (lf 7584210991)) (node (lf 3277139) (lf 101160438923312) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208417415) (lf 10939432984) (lf 1044936275599523896) (lf 11208417415)) (node (lf 892977) (lf 1008901984511967260) (lf 892977) (lf 892977)) (node (lf 1089990970954113218) (lf 1098983321835044876) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905641238713) (lf 9002956938666584981512) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 44533509398541) (lf 927848738104918074) (lf 1098987168514834502) (lf 44533509398541)) (node (lf 101717107859607) (lf 138549740404820) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 972870984376451114) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 990873288056373268) (lf 2105567) (lf 2105567))) (node (node (lf 6107127827) (lf 783705503086870544) (lf 6107127827) (lf 6107127827)) (node (lf 516155) (lf 123158187900992) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 1098983324787834936) (lf 7047274535) (lf 7047274535)) (node (lf 3408175) (lf 972868784883204134) (lf 3408175) (lf 3408175))) (node (node (lf 2214830097) (lf 9298275985030361579536) (lf 2214830097) (lf 2214830097)) (node (lf 58829174300683) (lf 1004379691844468744) (lf 58829174300683) (lf 58829174300683)) (node (lf 1990771) (lf 1044957722653294666) (lf 1990771) (lf 1990771)) (node (lf 3244381) (lf 134148203708464) (lf 3244381) (lf 3244381)))) (node (node (node (lf 756683911430455428) (lf 864780749122306076) (lf 8707908139066776682552) (lf 756683911430455428)) (node (lf 1071961176664260750) (lf 927827290783072284) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672078421) (lf 81370236289044) (lf 64327672078421) (lf 64327672078421)) (node (lf 8255135803) (lf 765688907835981836) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570453523) (lf 105564055928896) (lf 8707836095766389784658) (lf 5570453523)) (node (lf 8120639513) (lf 7896071250339426730030) (lf 8120639513) (lf 8120639513)) (node (lf 16980386013) (lf 108864469516336) (lf 16980386013) (lf 16980386013)) (node (lf 8658034801) (lf 891794094777925652) (lf 8658034801) (lf 8658034801))) (node (node (lf 51131384569877) (lf 819747500822282256) (lf 51131384569877) (lf 51131384569877)) (node (lf 140750441922720) (lf 123159127425102) (lf 140750441922720) (lf 140750441922720)) (node (lf 197920146923622) (lf 127556167467068) (lf 197920146923622) (lf 197920146923622)) (node (lf 3408193) (lf 1098971775351783466) (lf 3408193) (lf 3408193))) (node (node (lf 1324087980348203014) (lf 11275206680) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 15906463941) (lf 1004413776705437704) (lf 15906463941) (lf 15906463941)) (node (lf 68727597867093) (lf 1044950569250971730) (lf 68727597867093) (lf 68727597867093)) (node (lf 3441009) (lf 1098989367538040880) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1099008059235991600) (lf 1597573)) (node (lf 127555698237606) (lf 123159127375896) (lf 127555698237606) (lf 127555698237606)) (node (lf 100949364644900102929465358) (lf 1004393985764278284) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712130743) (lf 1062977062656868447) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731940491) (lf 15033983144) (lf 1062964968028782652) (lf 9731940491)) (node (lf 837769598262853778) (lf 123156980629550) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798002144061571270) (lf 1099000914557960212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658419772) (lf 1044912086343712780) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10470203538) (lf 138546787287107) (lf 10470203538) (lf 10470203538)) (node (lf 138001260109995) (lf 1135002771931398190) (lf 138001260109995) (lf 138001260109995)) (node (lf 1594336947366314050) (lf 134148203995184) (lf 1594336947366314050) (lf 1594336947366314050)) (node (lf 3293449) (lf 990873288056635412) (lf 3293449) (lf 3293449))) (node (node (lf 990879889489035404) (lf 7600923328666862616592) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12027736550504854511682) (lf 123159932780628) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250187) (lf 1062972120760156228) (lf 16846250187) (lf 16846250187)) (node (lf 3260747) (lf 828760191729549360) (lf 3260747) (lf 3260747)))) (node (node (node (lf 882786900221427845) (lf 89619862257680) (lf 8707836078174203740210) (lf 882786900221427845)) (node (lf 8633913991695749628042) (lf 136347495825432) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 184725470322704) (lf 122604942393356) (lf 184725470322704) (lf 184725470322704)) (node (lf 113643749955258445950812216) (lf 74770817613832) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 11745222795) (lf 837769597188259894) (lf 7969939303522319876164) (lf 11745222795)) (node (lf 7852236821) (lf 105564391473216) (lf 7852236821) (lf 7852236821)) (node (lf 1794139) (lf 1099000915765919782) (lf 1794139) (lf 1794139)) (node (lf 1139548161054703836) (lf 7969741118750436147220) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 48929945329673) (lf 15033983088) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723570860061) (lf 9298023806540972556346) (lf 68723570860061) (lf 68723570860061)) (node (lf 8929278100447367282850) (lf 105015708975160) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 765703200144965670) (lf 3359007) (lf 3359007))) (node (node (lf 1269911) (lf 1116971880478834704) (lf 1269911) (lf 1269911)) (node (lf 15637995657) (lf 1117010363386036310) (lf 15637995657) (lf 15637995657)) (node (lf 16040911055) (lf 1098987168514752575) (lf 16040911055) (lf 16040911055)) (node (lf 3424599) (lf 1044936275599491120) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122313) (lf 119859854393368) (lf 7969876246530466807864) (lf 1122313)) (node (lf 892941) (lf 1008906382558543900) (lf 892941) (lf 892941)) (node (lf 8929206034056095482002) (lf 1004393986301149204) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956054201) (lf 7231790286609372577804) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 79724190736521) (lf 123157785894970) (lf 1098989367538090058) (lf 79724190736521)) (node (lf 9076653869361651925142) (lf 1135024765116842070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398294557) (lf 1062954526829281322) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056415) (lf 801722101559345172) (lf 2056415) (lf 2056415))) (node (node (lf 10537361547) (lf 123154966183952) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 8043744292016778559552) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 122608700391484) (lf 15638257863) (lf 15638257863)) (node (lf 3424565) (lf 7969876236634862157862) (lf 3424565) (lf 3424565))) (node (node (lf 4362346513) (lf 927827290380009496) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519691862294538) (lf 860280996443275272) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846332147) (lf 1098989367538212938) (lf 16846332147) (lf 16846332147)) (node (lf 3162467) (lf 990899676335603760) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2885902347) (lf 963877533110681628) (lf 945863679390810172) (lf 2885902347)) (node (lf 3288719377) (lf 9150512887853136592924) (lf 3288719377) (lf 3288719377)) (node (lf 64327403610133) (lf 891794096455729172) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980598971) (lf 882782497342357516) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161191059) (lf 1135014321366990912) (lf 9003056058540317540434) (lf 14161191059)) (node (lf 136901614297257) (lf 9150449847353957941294) (lf 136901614297257) (lf 136901614297257)) (node (lf 1135030266232520860) (lf 111057050353712) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050849) (lf 1062930883168141332) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663781805736280084) (lf 123156577779728) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 1008923978100293710) (lf 581699) (lf 581699)) (node (lf 15638257833) (lf 129757338239036) (lf 15638257833) (lf 15638257833)) (node (lf 3522881) (lf 8707691958588081111082) (lf 3522881) (lf 3522881))) (node (node (lf 96218610196615) (lf 95663149137944) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906463885) (lf 1004418174752014344) (lf 15906463885) (lf 15906463885)) (node (lf 13724936103172250681428) (lf 1098993765584617535) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3539313) (lf 127550328799280) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 9002839868166017318962) (lf 1204363)) (node (lf 127555698237576) (lf 15033073688) (lf 127555698237576) (lf 127555698237576)) (node (lf 131405532717199) (lf 76972189679628) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577781943) (lf 1099005867393450088) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537279629) (lf 138551552704636) (lf 1098997064119550012) (lf 10537279629)) (node (lf 8929061901273685835922) (lf 100066833104950) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 1004403883113906214) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792886373586534460) (lf 8707745985290935238668) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1237015) (lf 123159665205334) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078618) (lf 9150449851752004452406) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876163) (lf 105015306321970) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 7969939277134040809492) (lf 3490065) (lf 3490065))) (node (node (lf 778273) (lf 1008911879311458320) (lf 778273) (lf 778273)) (node (lf 14430101703) (lf 136354475212884) (lf 14430101703) (lf 14430101703)) (node (lf 1941613) (lf 1004413780866187334) (lf 1941613) (lf 1941613)) (node (lf 3211601) (lf 972875381952888880) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4764803079) (lf 89620666875928) (lf 9003056040948131495986) (lf 4764803079)) (node (lf 499755) (lf 864783497901375516) (lf 499755) (lf 499755)) (node (lf 47834460741651) (lf 1004421473555382284) (lf 47834460741651) (lf 47834460741651)) (node (lf 136905775554745) (lf 1098953083654111240) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13892968591) (lf 123157517459510) (lf 9002956971651933814852) (lf 13892968591)) (node (lf 30239992635415) (lf 123159128113230) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 860288695306485802) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007735) (lf 828743699055116308) (lf 1007735) (lf 1007735))) (node (node (lf 84628054144109948558278664) (lf 138553499082876) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 4362575901) (lf 8043744288718243676218) (lf 4362575901) (lf 4362575901)) (node (lf 16443613413) (lf 1004418177973239864) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 891803990382477350) (lf 3522847) (lf 3522847))) (node (node (lf 1237135) (lf 963849492611383312) (lf 1237135) (lf 1237135)) (node (lf 15638143113) (lf 1135030266030424154) (lf 15638143113) (lf 15638143113)) (node (lf 62129856946281) (lf 122609103142986) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178841) (lf 108856349261872) (lf 3178841) (lf 3178841)))) (node (node (node (lf 145137145610249) (lf 13087146008) (lf 1062950674377605176) (lf 145137145610249)) (node (lf 26941189349415) (lf 1008908581581832220) (lf 26941189349415) (lf 26941189349415)) (node (lf 48933972369429) (lf 81370236190740) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445854497302812229816) (lf 8117234002149041668108) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 79724123619464) (lf 1135009371618508858) (lf 9003002010946742485066) (lf 79724123619464)) (node (lf 4362543159) (lf 15033761904) (lf 4362543159) (lf 4362543159)) (node (lf 1567303803656110108) (lf 122607492284464) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2023615) (lf 9002812830075578630164) (lf 2023615) (lf 2023615))) (node (node (lf 14698111123) (lf 756690508969115664) (lf 14698111123) (lf 14698111123)) (node (lf 96716463925156082222497824) (lf 981890279399964736) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16577781959) (lf 14965932092) (lf 16577781959) (lf 16577781959)) (node (lf 3522871) (lf 1062940778772955174) (lf 3522871) (lf 3522871))) (node (node (lf 12953329809) (lf 1116978477548142616) (lf 12953329809) (lf 12953329809)) (node (lf 13893197963) (lf 105012487749640) (lf 13893197963) (lf 13893197963)) (node (lf 16577880243) (lf 122610311200848) (lf 16577880243) (lf 16577880243)) (node (lf 3211625) (lf 972886377069330480) (lf 3211625) (lf 3211625)))) (node (node (node (lf 10403029131) (lf 89620667564060) (lf 1062957271447273532) (lf 10403029131)) (node (lf 62125695688721) (lf 85769423847452) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327135043605) (lf 122605479264276) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250171) (lf 990868890009862156) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161240211) (lf 981897981551394894) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 963865983540953134) (lf 136352328261814) (lf 136352328261814)) (node (lf 778319) (lf 6375997488) (lf 778319) (lf 778319)) (node (lf 17248821441) (lf 7748515297854340235284) (lf 17248821441) (lf 17248821441))) (node (node (lf 86322065875085) (lf 7084333429808762830864) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 1008926177123582030) (lf 1630403) (lf 1630403)) (node (lf 1117020816129425576) (lf 909834883244310596) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3227973) (lf 93463857561642) (lf 3227973) (lf 3227973))) (node (node (lf 100617059360903) (lf 100061195714584) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906611341) (lf 1004423672310235144) (lf 15906611341) (lf 15906611341)) (node (lf 1135043461982863588) (lf 1044953867785855064) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3424633) (lf 990907372917112880) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597587) (lf 92369916657680) (lf 990889780730888242) (lf 1597587)) (node (lf 7181033515) (lf 981902372551442456) (lf 7181033515) (lf 7181033515)) (node (lf 1071978770998050958) (lf 76972189777932) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528440393833) (lf 630578718649188360) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3154255887) (lf 878307492130979886) (lf 1062977062656868412) (lf 3154255887)) (node (lf 417813) (lf 1135007172930797622) (lf 417813) (lf 417813)) (node (lf 66526426882073) (lf 1004411579695415334) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224719085) (lf 9002956940865608237068) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3691175955) (lf 123159933378650) (lf 3691175955) (lf 3691175955)) (node (lf 4362575931) (lf 1008923976489680950) (lf 4362575931) (lf 4362575931)) (node (lf 1892547) (lf 1004411580500721714) (lf 1892547) (lf 1892547)) (node (lf 3490073) (lf 8117540251321749930004) (lf 3490073) (lf 3490073))) (node (node (lf 778263) (lf 927820693713305616) (lf 778263) (lf 778263)) (node (lf 14430036103) (lf 1135043453861691476) (lf 14430036103) (lf 14430036103)) (node (lf 16980484325) (lf 972886377539240006) (lf 16980484325) (lf 16980484325)) (node (lf 3342673) (lf 101159096746032) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11208302727) (lf 107214597963800) (lf 101160438956088) (lf 11208302727)) (node (lf 7315365931) (lf 1116985077034582044) (lf 7315365931) (lf 7315365931)) (node (lf 133605361377491) (lf 1044912086343999500) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956283625) (lf 74772159889416) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 26939175854089) (lf 1116999922186387510) (lf 8560280149878373056580) (lf 26939175854089)) (node (lf 93696104730989123407757334) (lf 119858042454100) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 1004410480452206634) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138689183988937637950) (lf 909808493555744788) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84628054252200188107194376) (lf 138551552344176) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1024061) (lf 8043708263219759530048) (lf 1024061) (lf 1024061)) (node (lf 1892455) (lf 1044940129259290680) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 1062940778772693030) (lf 3326247) (lf 3326247))) (node (node (lf 1826959) (lf 123154966904848) (lf 1826959) (lf 1826959)) (node (lf 127557845958792) (lf 1135043453861691504) (lf 127557845958792) (lf 127557845958792)) (node (lf 62129454063665) (lf 1004421477716131914) (lf 62129454063665) (lf 62129454063665)) (node (lf 3359067) (lf 118753161871408) (lf 3359067) (lf 3359067)))) (node (node (node (lf 92918464454789) (lf 783715955829489692) (lf 9002956965054864048184) (lf 92918464454789)) (node (lf 131403384971431) (lf 1008911880116764700) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158341) (lf 860288693830090772) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 8707610877302113878028) (lf 2056315) (lf 2056315))) (node (node (lf 1204243) (lf 963877535526600768) (lf 1062968266563715152) (lf 1204243)) (node (lf 66524816023607) (lf 138549740404848) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709890977949) (lf 14965768240) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105473) (lf 7748461254658811691028) (lf 2105473) (lf 2105473))) (node (node (lf 1286173) (lf 8043483056850111528976) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268019740704) (lf 1116998268758130752) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1908841) (lf 122610042732604) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 93463857463338) (lf 3506491) (lf 3506491))) (node (node (lf 1368227) (lf 11274977304) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 891787499385962504) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224480056519836713138) (lf 972892974609006674) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3195245) (lf 111056043720752) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11476885643) (lf 95668787241006) (lf 1098987168514752572) (lf 11476885643)) (node (lf 62126769446929) (lf 1008923974744850460) (lf 62126769446929) (lf 62126769446929)) (node (lf 48934106587207) (lf 972858889748545556) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727732084845) (lf 828739301277106188) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 15944596496403) (lf 117660831105108) (lf 15944596496403) (lf 15944596496403)) (node (lf 33539064487979) (lf 1116988373153251374) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 118753631862832) (lf 1827023) (lf 1827023)) (node (lf 3195139) (lf 9002893894868871446548) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682645) (lf 783705507516235792) (lf 121506840682645) (lf 121506840682645)) (node (lf 178126521409602) (lf 123159127654478) (lf 178126521409602) (lf 178126521409602)) (node (lf 8255266891) (lf 972885278027612228) (lf 8255266891) (lf 8255266891)) (node (lf 3162439) (lf 1062942977796046890) (lf 3162439) (lf 3162439))) (node (node (lf 8486285992611741450374) (lf 102260219002904) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129757137682572) (lf 1062924286098661384) (lf 129757137682572) (lf 129757137682572)) (node (lf 138555110105316) (lf 1098997069152944216) (lf 138555110105316) (lf 138555110105316)) (node (lf 3187075) (lf 1044953867785797680) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 1138821) (lf 3441021) (lf 1098999263142838320) (lf 1138821)) (node (lf 128104447402121) (lf 1135012667535654936) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028331806791) (lf 860268902083624972) (lf 61028331806791) (lf 61028331806791)) (node (lf 16712130803) (lf 1062972122370768988) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946296333) (lf 13087604820) (lf 129749620490300) (lf 1946296333)) (node (lf 133603213631667) (lf 1116978477548830748) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441649815) (lf 1044957719029415956) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329235005) (lf 76971183144972) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5704491029) (lf 15033983060) (lf 5704491029) (lf 5704491029)) (node (lf 94905178124558541550665754) (lf 123156980170798) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564909216) (lf 129749620613168) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178761) (lf 8117477200926966628372) (lf 3178761) (lf 3178761))) (node (node (lf 990879889489084564) (lf 9150404794865009737744) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630279) (lf 123159664312404) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 1044957722250641476) (lf 15906726059) (lf 15906726059)) (node (lf 3162443) (lf 8707836073776157229098) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000375941) (lf 107212048072720) (lf 1098976173398556722) (lf 10000375941)) (node (lf 1053944579064422562) (lf 15033303064) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 184723389923344) (lf 1004411577950584844) (lf 184723389923344) (lf 184723389923344)) (node (lf 66527500640313) (lf 6789167505832317108232) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731956871) (lf 95668451278894) (lf 8117477227315245695044) (lf 9731956871)) (node (lf 958521) (lf 105564391243840) (lf 958521) (lf 958521)) (node (lf 16711885015) (lf 1044926379995160614) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606975724) (lf 747678905225494548) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14429642887) (lf 1135026965952036954) (lf 14429642887) (lf 14429642887)) (node (lf 8389107771) (lf 864793388674187322) (lf 8389107771) (lf 8389107771)) (node (lf 1990851) (lf 1044957721042681906) (lf 1990851) (lf 1990851)) (node (lf 3440925) (lf 8707908119275567382548) (lf 3440925) (lf 3440925))) (node (node (lf 1319055) (lf 963849490866536464) (lf 1319055) (lf 1319055)) (node (lf 13356277897) (lf 123159664525398) (lf 13356277897) (lf 13356277897)) (node (lf 7449731119) (lf 1044957722384859206) (lf 7449731119) (lf 7449731119)) (node (lf 3424597) (lf 945857082320945200) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355901063) (lf 13086916632) (lf 1062950674377441336) (lf 13355901063)) (node (lf 7315365937) (lf 783712104586002460) (lf 7315365937) (lf 7315365937)) (node (lf 981902380672499858) (lf 1098955282677751820) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905641107641) (lf 8707836055084459556872) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 44533509398537) (lf 102265520816186) (lf 9002956972751445442630) (lf 44533509398537)) (node (lf 135802102669479) (lf 123159664984150) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 990885382885965866) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 1044916484390125588) (lf 2105535) (lf 2105535))) (node (node (lf 6107389979) (lf 819734300642705424) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 105560633147456) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 1099000916973879352) (lf 6912794663) (lf 6912794663)) (node (lf 3457327) (lf 1062940778772791334) (lf 3457327) (lf 3457327))) (node (node (lf 4362346525) (lf 92369445945368) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519692063694914) (lf 666607518017028104) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7852679251) (lf 1062960569982378058) (lf 7852679251) (lf 7852679251)) (node (lf 3277149) (lf 107757508788272) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1138699) (lf 878307490923020316) (lf 891820483057057852) (lf 1138699)) (node (lf 1071961176664227982) (lf 7896134290838605381660) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133264076821) (lf 122605479100436) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980599027) (lf 8707628891700623392780) (lf 16980599027) (lf 16980599027))) (node (node (lf 10134659219) (lf 107215269527616) (lf 9002984000946279481426) (lf 10134659219)) (node (lf 66524816023577) (lf 8043645202929371578414) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101304989) (lf 108858027065392) (lf 15101304989) (lf 15101304989)) (node (lf 8658034753) (lf 909808493555843092) (lf 8658034753) (lf 8658034753))) (node (node (lf 51131384569869) (lf 864783497096069136) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231119008) (lf 113257214541902) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 197920146980969) (lf 127558314950716) (lf 197920146980969) (lf 197920146980969)) (node (lf 3440961) (lf 801734196187250730) (lf 3440961) (lf 3440961))) (node (node (lf 1324114368627269638) (lf 136350717116440) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 13624713357) (lf 105012487913480) (lf 13624713357) (lf 13624713357)) (node (lf 8389599349) (lf 1044957723190165586) (lf 8389599349) (lf 8389599349)) (node (lf 3457393) (lf 115454224498736) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 828760191998033970) (lf 1138823)) (node (lf 127554691580040) (lf 1135020364117164056) (lf 127554691580040) (lf 127554691580040)) (node (lf 100949364644900102929432590) (lf 860280996711710732) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880279) (lf 1062977070374420584) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537246859) (lf 11275624560) (lf 1098993765584617532) (lf 10537246859)) (node (lf 1089973376620322978) (lf 95668786823214) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8191327264458147414166) (lf 122606686961702) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658288700) (lf 1062926485121630220) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10000416900) (lf 138551552344148) (lf 10000416900) (lf 10000416900)) (node (lf 138001260109979) (lf 864791189650931766) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 134155384815664) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 1044916484390387732) (lf 3326217) (lf 3326217))) (node (node (lf 270363) (lf 864770298930003984) (lf 270363) (lf 270363)) (node (lf 12027664488512300269574) (lf 119854284357716) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250155) (lf 1098986069003329604) (lf 16846250155) (lf 16846250155)) (node (lf 3457359) (lf 97860561813552) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1105927) (lf 107212048302096) (lf 9002983983354093436978) (lf 1105927)) (node (lf 401451) (lf 138546787516440) (lf 401451) (lf 401451)) (node (lf 1728595) (lf 945832893937762316) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445145505848) (lf 990866690986606600) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13892706443) (lf 878307492667850806) (lf 8117513256112264724548) (lf 13892706443)) (node (lf 958485) (lf 1116998271979421760) (lf 958485) (lf 958485)) (node (lf 51133398278219) (lf 105014769352746) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609204256988) (lf 6789167512429386874900) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 48932092846101) (lf 136354475565176) (lf 48932092846101) (lf 48932092846101)) (node (lf 532541) (lf 1008919578711539770) (lf 532541) (lf 532541)) (node (lf 15906709733) (lf 122607895019576) (lf 15906709733) (lf 15906709733)) (node (lf 3408159) (lf 8707628905994274553894) (lf 3408159) (lf 3408159))) (node (node (lf 1269903) (lf 1134986279256752144) (lf 1269903) (lf 1269903)) (node (lf 15638143173) (lf 1135024762163953750) (lf 15638143173) (lf 15638143173)) (node (lf 16040911023) (lf 1098987173548294214) (lf 16040911023) (lf 16040911023)) (node (lf 3473751) (lf 1062950674377408560) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13745036271623) (lf 15033720856) (lf 8117450199120411656248) (lf 13745036271623)) (node (lf 7315365901) (lf 9150404801462079504412) (lf 7315365901) (lf 7315365901)) (node (lf 51133264076883) (lf 860280997248581652) (lf 51133264076883) (lf 51133264076883)) (node (lf 136904835801273) (lf 666609716033650700) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88520417976457) (lf 123158390063162) (lf 8117513259410799607882) (lf 88520417976457)) (node (lf 9076653869361651826838) (lf 123159933419610) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 1062942977796333610) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 801722102901522452) (lf 2056383) (lf 2056383))) (node (node (lf 12550643867) (lf 79172353589264) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 1008923977160769600) (lf 1564855) (lf 1564855)) (node (lf 15638257831) (lf 108864469516348) (lf 15638257831) (lf 15638257831)) (node (lf 3359031) (lf 7748524314949199642662) (lf 3359031) (lf 3359031))) (node (node (lf 10805813393) (lf 85767544340504) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385788735498) (lf 105012487651336) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662547) (lf 1099000918181838922) (lf 16443662547) (lf 16443662547)) (node (lf 3195235) (lf 1062957271447273520) (lf 3195235) (lf 3195235)))) (node (node (node (lf 5033385995) (lf 981891931620196380) (lf 972885277557686332) (lf 5033385995)) (node (lf 7583703087) (lf 963856087936303132) (lf 7583703087) (lf 7583703087)) (node (lf 64327672045637) (lf 1004411578487455764) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315739) (lf 76971183046668) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013723795) (lf 113260637093966) (lf 9003002018643323879512) (lf 12013723795)) (node (lf 136902151184553) (lf 9298023799943902789678) (lf 136902151184553) (lf 136902151184553)) (node (lf 1826911) (lf 122609103093808) (lf 1826911) (lf 1826911)) (node (lf 17249050817) (lf 1098959680723976212) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127663781805736280076) (lf 92368641327120) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 963883577471844430) (lf 614467) (lf 614467)) (node (lf 16712016101) (lf 134155384815676) (lf 16712016101) (lf 16712016101)) (node (lf 3547567) (lf 882798990016872490) (lf 3547567) (lf 3547567))) (node (node (lf 127005338443943) (lf 123156979630104) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906611397) (lf 972852292678778888) (lf 15906611397) (lf 15906611397)) (node (lf 139104933028083) (lf 1099000918718709842) (lf 139104933028083) (lf 139104933028083)) (node (lf 3277173) (lf 129749620490288) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1335435) (lf 3539327) (lf 97861904072754) (lf 1335435)) (node (lf 1400875) (lf 7516880920) (lf 1400875) (lf 1400875)) (node (lf 131405532684431) (lf 122604942131212) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577650871) (lf 1099008059235991647) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537246853) (lf 819750800632234030) (lf 1044956066809086012) (lf 10537246853)) (node (lf 466995) (lf 123157517500470) (lf 466995) (lf 466995)) (node (lf 1777753) (lf 105014501015590) (lf 1777753) (lf 1777753)) (node (lf 139105067245805) (lf 9002893890470824935436) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1677910023) (lf 117660831318102) (lf 1677910023) (lf 1677910023)) (node (lf 1126004372998013082) (lf 1008919578443104310) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876131) (lf 122607492366386) (lf 1876131) (lf 1876131)) (node (lf 3375385) (lf 8117513229723985657876) (lf 3375385) (lf 3375385))) (node (node (lf 221207) (lf 864770300809052176) (lf 221207) (lf 221207)) (node (lf 15503843527) (lf 138553498501204) (lf 15503843527) (lf 15503843527)) (node (lf 8389533805) (lf 122608834707526) (lf 8389533805) (lf 8389533805)) (node (lf 3244369) (lf 1044932977064558640) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4765048839) (lf 107212852920344) (lf 9003074055346641010738) (lf 4765048839)) (node (lf 352269) (lf 92369446404124) (lf 352269) (lf 352269)) (node (lf 63228026216531) (lf 990868890211549196) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905775456473) (lf 828737102253850632) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7600842263877932630150) (lf 123158390030390) (lf 8117540277710028996676) (lf 7600842263877932630150)) (node (lf 65424633258023) (lf 113260972867662) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 93464864194602) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007727) (lf 81367887380500) (lf 1007727) (lf 1007727))) (node (node (lf 84628054252200188107210772) (lf 136350381572208) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389140541) (lf 1008923976758116410) (lf 8389140541) (lf 8389140541)) (node (lf 15906676933) (lf 972882535221231672) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 91264834207782) (lf 3162407) (lf 3162407))) (node (node (lf 1564823) (lf 9298122862643030704144) (lf 1564823) (lf 1564823)) (node (lf 127557845958852) (lf 136354475212912) (lf 127557845958852) (lf 127557845958852)) (node (lf 62129722695761) (lf 945866978798223434) (lf 62129722695761) (lf 62129722695761)) (node (lf 3211609) (lf 111055640952880) (lf 3211609) (lf 3211609)))) (node (node (node (lf 92918464454791) (lf 136352529055768) (lf 1098979471933440056) (lf 92918464454791)) (node (lf 91277957943850287122169870) (lf 9297996768450533867548) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132995625029) (lf 122605479002132) (lf 51132995625029) (lf 51132995625029)) (node (lf 9187586568371679461560) (lf 8559955859918876213260) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 87970662170764) (lf 1135014320964337722) (lf 990907372917112912) (lf 87970662170764)) (node (lf 3825655833) (lf 136354475606136) (lf 3825655833) (lf 3825655833)) (node (lf 12839492372788973043740) (lf 105015708942384) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1958111) (lf 828743699323617300) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 7084252365015470014480) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268288241712) (lf 123158188130368) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577781927) (lf 115461539381308) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 8560262118987189125158) (lf 3359035) (lf 3359035))) (node (node (lf 15100813457) (lf 100066832859160) (lf 15100813457) (lf 15100813457)) (node (lf 15772377291) (lf 122604673794056) (lf 15772377291) (lf 15772377291)) (node (lf 16846315731) (lf 127558314950736) (lf 16846315731) (lf 16846315731)) (node (lf 3228009) (lf 990900775847247920) (lf 3228009) (lf 3228009)))) (node (node (node (lf 11476770955) (lf 107212853608476) (lf 1098986069003108412) (lf 11476770955)) (node (lf 4362477585) (lf 1116978477548601372) (lf 4362477585) (lf 4362477585)) (node (lf 102762974726248130400632900) (lf 945837291984273428) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846119099) (lf 1044912086343614476) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161436819) (lf 123159128072270) (lf 14161436819) (lf 14161436819)) (node (lf 136351858475176) (lf 981880382318870574) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843423) (lf 14965932080) (lf 1843423) (lf 1843423)) (node (lf 1157563659344150720) (lf 7969876226739257507860) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 121506572230805) (lf 783705505637187600) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663171) (lf 981897975981359182) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 122608700489796) (lf 1925227) (lf 1925227)) (node (lf 3260741) (lf 972870983906459690) (lf 3260741) (lf 3260741))) (node (node (lf 127005875364007) (lf 123157516566552) (lf 127005875364007) (lf 127005875364007)) (node (lf 129757137682628) (lf 1044909887320743944) (lf 129757137682628) (lf 129757137682628)) (node (lf 138555110105330) (lf 1044957723592818776) (lf 138555110105330) (lf 138555110105330)) (node (lf 3449251) (lf 1062964968028782640) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 7158066364012550996100) (lf 107213659176976) (lf 1062947375842558002) (lf 7158066364012550996100)) (node (lf 102816082649227) (lf 123159664312344) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998018190) (lf 122604942229516) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 70926621122665) (lf 666607514862911496) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5301739535) (lf 95663149309998) (lf 1099005860212703292) (lf 5301739535)) (node (lf 958515) (lf 864793394311331898) (lf 958515) (lf 958515)) (node (lf 66526426865689) (lf 122606687223846) (lf 66526426865689) (lf 66526426865689)) (node (lf 141304224719069) (lf 8117540246923703418892) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5838921751) (lf 123159933640794) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026781) (lf 1008926175512969270) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 972882534818578482) (lf 1892515) (lf 1892515)) (node (lf 3522841) (lf 8707836061681529323540) (lf 3522841) (lf 3522841))) (node (node (lf 516111) (lf 7896134284241535614992) (lf 516111) (lf 516111)) (node (lf 127008023109831) (lf 1008926177660452950) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554371817700) (lf 1004421477447696454) (lf 138554371817700) (lf 138554371817700)) (node (lf 3162451) (lf 882806686598234160) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13355786375) (lf 107214866432024) (lf 945857082320977976) (lf 13355786375)) (node (lf 7315218445) (lf 1134999475544096796) (lf 7315218445) (lf 7315218445)) (node (lf 120410953375891) (lf 1044957718492545036) (lf 120410953375891) (lf 120410953375891)) (node (lf 141303956283609) (lf 1062924286098374664) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 18143082815497) (lf 1135014320695902262) (lf 9003002007648207601732) (lf 18143082815497)) (node (lf 101717107957927) (lf 15033761876) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 891817740988891178) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 81369229557780) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 1135043458626453624) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 1008919579114192960) (lf 8389107741) (lf 8389107741)) (node (lf 7449944167) (lf 1044936275599810616) (lf 7449944167) (lf 7449944167)) (node (lf 3391789) (lf 1098969576328527910) (lf 3391789) (lf 3391789))) (node (node (lf 8191210140627507527822) (lf 1117015862554853392) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127557845942408) (lf 122605479125012) (lf 127557845942408) (lf 127557845942408)) (node (lf 111225898279995991999184944) (lf 990902975072010314) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3391835) (lf 120952453562416) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9731907717) (lf 819744752848519196) (lf 8707836081472738623544) (lf 9731907717)) (node (lf 131403384971407) (lf 864776897878818844) (lf 131403384971407) (lf 131403384971407)) (node (lf 46734814781461) (lf 828743701672427540) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615723) (lf 765688905688498188) (lf 8389615723) (lf 8389615723))) (node (node (lf 1812111379) (lf 981891934036115520) (lf 1098997064119550032) (lf 1812111379)) (node (lf 66524279136281) (lf 1135043456814514296) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353243) (lf 107764957872176) (lf 16980353243) (lf 16980353243)) (node (lf 8658067577) (lf 8707691946493453205524) (lf 8658067577) (lf 8658067577))) (node (node (lf 51129505521677) (lf 1008892088101863440) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115624272032) (lf 1135012667536048192) (lf 106115624272032) (lf 106115624272032)) (node (lf 66528037642343) (lf 120959097602108) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522875) (lf 972870983906361386) (lf 3522875) (lf 3522875))) (node (node (lf 1400995) (lf 117659019165720) (lf 1400995) (lf 1400995)) (node (lf 129207314768011) (lf 1004411577682149384) (lf 129207314768011) (lf 129207314768011)) (node (lf 2007157) (lf 1004421478253002834) (lf 2007157) (lf 2007157)) (node (lf 3244397) (lf 972888576092618800) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13624369291) (lf 100066833752118) (lf 972888576092618812) (lf 13624369291)) (node (lf 11216124835161333678096) (lf 1008926173768138780) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 103367511432038939215151126) (lf 1004421474092253204) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727732084829) (lf 8707691942095406694412) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 5704425491) (lf 119857706909780) (lf 5704425491) (lf 5704425491)) (node (lf 32439015923739) (lf 1135002771931168814) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564942040) (lf 120952655151152) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3219847) (lf 7748524305053594992660) (lf 3219847) (lf 3219847))) (node (node (lf 121506840682637) (lf 9150368766067990708240) (lf 121506840682637) (lf 121506840682637)) (node (lf 21743837250) (lf 1117015866715603022) (lf 21743837250) (lf 21743837250)) (node (lf 7181262891) (lf 1004421477313478724) (lf 7181262891) (lf 7181262891)) (node (lf 3211591) (lf 1098971775351881770) (lf 3211591) (lf 3211591))) (node (node (lf 8486322021408760414342) (lf 105558753935384) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129757137633420) (lf 1062972116733624328) (lf 129757137633420) (lf 129757137633420)) (node (lf 2023543) (lf 1099000919121363032) (lf 2023543) (lf 2023543)) (node (lf 3219847) (lf 1062968266563715120) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 1204357) (lf 3506557) (lf 1062977062656868400) (lf 1204357)) (node (lf 128105521160329) (lf 963883575726948376) (lf 128105521160329) (lf 128105521160329)) (node (lf 61028197556295) (lf 666609717040283660) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130791) (lf 1099000919389798492) (lf 16712130791) (lf 16712130791))) (node (node (lf 1206980094371930122) (lf 117660831776854) (lf 134148203872316) (lf 1206980094371930122)) (node (lf 133602945163411) (lf 864786797241565230) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804116164807) (lf 1062930883168428052) (lf 135804116164807) (lf 135804116164807)) (node (lf 68726792364093) (lf 945832893065166860) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85771907383428) (lf 13087146068) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550600218) (lf 1117015864568119342) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 129757338239024) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 9002920916466635718676) (lf 3211529) (lf 3211529))) (node (node (lf 990879889489084556) (lf 7084387473004291375120) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 56630687948871) (lf 117655261069396) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943819) (lf 1062957277017636932) (lf 16040943819) (lf 16040943819)) (node (lf 3195211) (lf 9003001993354556440618) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221601413) (lf 123156242235408) (lf 9002956961756329164850) (lf 13221601413)) (node (lf 1053937981793255562) (lf 136354475212824) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1513271052884099088) (lf 909804096918732812) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 113643749955258445950943320) (lf 765686707470549000) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 11745239183) (lf 1135002774548742190) (lf 9002920942854914785348) (lf 11745239183)) (node (lf 499733) (lf 981890283158061120) (lf 499733) (lf 499733)) (node (lf 16711950553) (lf 1062972118746890278) (lf 16711950553) (lf 16711950553)) (node (lf 1153060609606975708) (lf 747678906030800916) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429905047) (lf 15033720944) (lf 14429905047) (lf 14429905047)) (node (lf 4094124061) (lf 1008911882130030650) (lf 4094124061) (lf 4094124061)) (node (lf 1990819) (lf 1062972119552196658) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 9003056024455457079316) (lf 3490077) (lf 3490077))) (node (node (lf 1564833) (lf 123154966675472) (lf 1564833) (lf 1564833)) (node (lf 15638143175) (lf 1117015867252473942) (lf 15638143175) (lf 15638143175)) (node (lf 16040943823) (lf 1062958370959122502) (lf 16040943823) (lf 16040943823)) (node (lf 3490133) (lf 972878680487821360) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13356032135) (lf 117658683621400) (lf 1098979471933276216) (lf 13356032135)) (node (lf 499725) (lf 7084369465202851627036) (lf 499725) (lf 499725)) (node (lf 1089988771729391762) (lf 1099000914021089292) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303956185305) (lf 9003001974662858768392) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 82209907429036952849072140) (lf 107214866645050) (lf 8560262136579375169606) (lf 82209907429036952849072140)) (node (lf 7010591510958326464662) (lf 117659019378774) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 1044940128319766570) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 1062930883168043028) (lf 2056439) (lf 2056439))) (node (node (lf 85232590957988797898440714) (lf 864770297587499024) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516143) (lf 1116998268757901376) (lf 516143) (lf 516143)) (node (lf 16040927463) (lf 107764957872188) (lf 16040927463) (lf 16040927463)) (node (lf 3506479) (lf 1098969576328626214) (lf 3506479) (lf 3506479))) (node (node (lf 2214797329) (lf 819740897712504856) (lf 2214797329) (lf 2214797329)) (node (lf 12175256455500754599946) (lf 1004384089891045384) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7718199347) (lf 1062972121162809418) (lf 7718199347) (lf 7718199347)) (node (lf 3318163) (lf 945863679390810160) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2885787659) (lf 927848736091652124) (lf 909834881834975292) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 8043708243428550230044) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 882786897200971796) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980599019) (lf 828739301008605196) (lf 16980599019) (lf 16980599019))) (node (node (lf 10403094675) (lf 1116999922857476160) (lf 8560280157574954451026) (lf 10403094675)) (node (lf 106115288719529) (lf 1008911881324724270) (lf 106115288719529) (lf 106115288719529)) (node (lf 139103322218653) (lf 122608834625584) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657969217) (lf 81369229656084) (lf 8657969217) (lf 8657969217))) (node (node (lf 85835946946058649289785356) (lf 92368641097744) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1597507) (lf 1135020364117213262) (lf 1597507) (lf 1597507)) (node (lf 16712016103) (lf 129755190755388) (lf 16712016103) (lf 16712016103)) (node (lf 3473729) (lf 828755793951522858) (lf 3473729) (lf 3473729))) (node (node (lf 1324114369164140550) (lf 138549740404760) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 15906611403) (lf 122604673957896) (lf 15906611403) (lf 15906611403)) (node (lf 8121131093) (lf 1062964968028889170) (lf 8121131093) (lf 8121131093)) (node (lf 3482023) (lf 118753162035248) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 828760193340211250) (lf 1204359)) (node (lf 1044936279962468488) (lf 117653516222488) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532717255) (lf 1004396184787566604) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880247) (lf 1099005865245966440) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321394720901) (lf 13087604848) (lf 990910671452045372) (lf 86321394720901)) (node (lf 1089971177395601554) (lf 864791195288076342) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798002144061571222) (lf 860285396503117862) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672121417788) (lf 1098955282677465100) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85771907383428) (lf 981902379597906006) (lf 85771907383428) (lf 85771907383428)) (node (lf 855786745484361882) (lf 1008911881861595190) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925349) (lf 860288695843356722) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 1062930883168305172) (lf 3244301) (lf 3244301))) (node (node (lf 270359) (lf 7896071233846752313360) (lf 270359) (lf 270359)) (node (lf 12027736546106338197510) (lf 1117012562409111636) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772246187) (lf 1099000917779185732) (lf 15772246187) (lf 15772246187)) (node (lf 3490127) (lf 882803388063301680) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1543577607) (lf 1116982327450206224) (lf 9003001997752602951730) (lf 1543577607)) (node (lf 4094042155) (lf 1135043453861691416) (lf 4094042155) (lf 4094042155)) (node (lf 50033618231379) (lf 1004418175020449804) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775554793) (lf 1044909887320358920) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11745222791) (lf 927848737836482614) (lf 8560235113882099269700) (lf 11745222791)) (node (lf 11363716799950966112276) (lf 1135012670488936512) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 67626072694859) (lf 122606955397162) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056891) (lf 765693304540315668) (lf 1056891) (lf 1056891))) (node (node (lf 48932092846089) (lf 136354475827320) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575901) (lf 981886979388637242) (lf 4362575901) (lf 4362575901)) (node (lf 16443580645) (lf 1004410481391730744) (lf 16443580645) (lf 16443580645)) (node (lf 3440927) (lf 828753594659766310) (lf 3440927) (lf 3440927))) (node (node (lf 1564827) (lf 8043744265628499492880) (lf 1564827) (lf 1564827)) (node (lf 14564237449) (lf 123159932960858) (lf 14564237449) (lf 14564237449)) (node (lf 16040714415) (lf 1098987168514957382) (lf 16040714415) (lf 16040714415)) (node (lf 3490135) (lf 1098979471933243440) (lf 3490135) (lf 3490135)))) (node (node (node (lf 145136608681990) (lf 15033983000) (lf 9002893914660080746552) (lf 145136608681990)) (node (lf 11068532865974057385996) (lf 7084387479601361141788) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 48933972369477) (lf 765693306889125908) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445854497302812360920) (lf 7748299120674179547148) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 720655664502898824) (lf 102265521045562) (lf 9002956974950468698186) (lf 720655664502898824)) (node (lf 9076653868811560468630) (lf 119858042634330) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556701) (lf 1098983323848310826) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 7969795161945964691476) (lf 2023663) (lf 2023663))) (node (node (lf 14698127515) (lf 1116971880478343184) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 963875880890449984) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 122608834625596) (lf 16040911047) (lf 16040911047)) (node (lf 3408183) (lf 7969885243834116915238) (lf 3408183) (lf 3408183))) (node (node (lf 12953329821) (lf 123155771523096) (lf 12953329821) (lf 12953329821)) (node (lf 14698537163) (lf 74773166424072) (lf 14698537163) (lf 14698537163)) (node (lf 16443662515) (lf 122609640030288) (lf 16443662515) (lf 16443662515)) (node (lf 3309923) (lf 1098986069003108400) (lf 3309923) (lf 3309923)))) (node (node (node (lf 5033517067) (lf 123156242333724) (lf 990899676335603772) (lf 5033517067)) (node (lf 35737416622097) (lf 981870486714220572) (lf 35737416622097) (lf 35737416622097)) (node (lf 51132995510293) (lf 909808494965243924) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315707) (lf 945832893065068556) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161207443) (lf 113262784577614) (lf 8707908156658962727000) (lf 14161207443)) (node (lf 105565532897448) (lf 927837186387722286) (lf 105565532897448) (lf 105565532897448)) (node (lf 778331) (lf 5369225264) (lf 778331) (lf 778331)) (node (lf 17249018081) (lf 7305793440084505690132) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663780156267462668) (lf 1116985076229275664) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 680003) (lf 9150548944137946316878) (lf 680003) (lf 680003)) (node (lf 15638241449) (lf 891820484734795844) (lf 15638241449) (lf 15638241449)) (node (lf 3178821) (lf 891806189405831210) (lf 3178821) (lf 3178821))) (node (node (lf 100616656707719) (lf 95665028186136) (lf 100616656707719) (lf 100616656707719)) (node (lf 14832672909) (lf 1004421473286946824) (lf 14832672909) (lf 14832672909)) (node (lf 139104933028069) (lf 990910671653404760) (lf 139104933028069) (lf 139104933028069)) (node (lf 3252619) (lf 134148203872304) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597579) (lf 734172510832263184) (lf 945853783786094642) (lf 1597579)) (node (lf 3959808043) (lf 136347495596056) (lf 3959808043) (lf 3959808043)) (node (lf 1071978770998051014) (lf 1004400582834143244) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9150697582724241866934) (lf 1099008066416705644) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 702640716170477700) (lf 837765199141748782) (lf 1062970465587003452) (lf 702640716170477700)) (node (lf 499763) (lf 100066833334326) (lf 499763) (lf 499763)) (node (lf 66526426882133) (lf 122606687060006) (lf 66526426882133) (lf 66526426882133)) (node (lf 139105067245789) (lf 1062926485121794060) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3691192343) (lf 1117010368419266646) (lf 3691192343) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 123157516812342) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 882810542271004722) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 8707809040083765051412) (lf 3408153) (lf 3408153))) (node (node (lf 221199) (lf 9150449830861283524624) (lf 221199) (lf 221199)) (node (lf 13893165191) (lf 136347495825492) (lf 13893165191) (lf 13893165191)) (node (lf 1639378441600868458) (lf 945864779774967878) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3260753) (lf 1062947375842476080) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9597689991) (lf 13087604760) (lf 882806686598266936) (lf 9597689991)) (node (lf 892971) (lf 123156577878044) (lf 892971) (lf 892971)) (node (lf 102158438020456222141603906) (lf 1004423672578670604) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905775456441) (lf 8707691939896383438856) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1187857) (lf 100066497790006) (lf 8707836088069808390212) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 1117005968560816206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439179) (lf 882810541734133802) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007711) (lf 882786895388868628) (lf 1007711) (lf 1007711))) (node (node (lf 84628054252196339615170568) (lf 136352529055856) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723839311901) (lf 123157785477178) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547845) (lf 1004421476508172344) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 972868784883105830) (lf 3211559) (lf 3211559))) (node (node (lf 1826967) (lf 1008926172962832400) (lf 1826967) (lf 1826967)) (node (lf 118760544960648) (lf 138553498501232) (lf 118760544960648) (lf 118760544960648)) (node (lf 62129722695729) (lf 1004418179181199434) (lf 62129722695729) (lf 62129722695729)) (node (lf 3227993) (lf 5369200688) (lf 3227993) (lf 3227993)))) (node (node (node (lf 9731907719) (lf 138551552344088) (lf 7969939296925250109496) (lf 9731907719)) (node (lf 91277957943850287122137102) (lf 7600923335263932383260) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327672045651) (lf 860285395295158292) (lf 64327672045651) (lf 64327672045651)) (node (lf 9445854497302006923448) (lf 9002677717688710758412) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 87970662170760) (lf 927848738507571264) (lf 1098993765584617552) (lf 87970662170760)) (node (lf 8120639543) (lf 138553498861692) (lf 8120639543) (lf 8120639543)) (node (lf 15101305051) (lf 122607894986800) (lf 15101305051) (lf 15101305051)) (node (lf 1958079) (lf 7231952420594004721684) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 702640712344371216) (lf 14698111115) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 1117015865776078912) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 122609640030268) (lf 15503777959) (lf 15503777959)) (node (lf 3391803) (lf 828755793683021866) (lf 3391803) (lf 3391803))) (node (node (lf 15101075617) (lf 105564391079960) (lf 15101075617) (lf 15101075617)) (node (lf 14698504331) (lf 882780300131205128) (lf 14698504331) (lf 14698504331)) (node (lf 16846315699) (lf 129757338239056) (lf 16846315699) (lf 16846315699)) (node (lf 3309929) (lf 1062958370958917680) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13624254603) (lf 1116999920441557020) (lf 972886377069330492) (lf 13624254603)) (node (lf 7583834161) (lf 1134992876326518812) (lf 7583834161) (lf 7583834161)) (node (lf 102762974726248130400632852) (lf 1004418175557320724) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298289549712696230074) (lf 1062926485121531916) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7748434236364146507923) (lf 123159128334414) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116998273120780456) (lf 123156979941422) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827035) (lf 115455096930352) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 8117450179329202356244) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230797) (lf 7895990169053459496976) (lf 121506572230797) (lf 121506572230797)) (node (lf 1728707) (lf 9150566958536455831630) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 945863680263340100) (lf 7315742795) (lf 7315742795)) (node (lf 3293509) (lf 990885382684377130) (lf 3293509) (lf 3293509))) (node (node (lf 6715398561535624495238) (lf 100063074762776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120959836651660) (lf 1044957718224109576) (lf 120959836651660) (lf 120959836651660)) (node (lf 136355885498596) (lf 1062968266563772504) (lf 136355885498596) (lf 136355885498596)) (node (lf 3506553) (lf 1098993765584617520) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 9463472261) (lf 837759150552727568) (lf 1098976173398392882) (lf 9463472261)) (node (lf 129204361715851) (lf 117655261069336) (lf 129204361715851) (lf 129204361715851)) (node (lf 8781650092016033906830) (lf 882782499154460684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306077785) (lf 7748299118475156291592) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3154239495) (lf 107214061338670) (lf 1099008059235991612) (lf 3154239495)) (node (lf 7852154901) (lf 102265856360506) (lf 7852154901) (lf 7852154901)) (node (lf 1549304248486510676) (lf 1004418176765280294) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 141304224653533) (lf 8707836057283482812428) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12282159251) (lf 119857707090010) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311931) (lf 123157517041718) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 1004421476105519154) (lf 1990891) (lf 1990891)) (node (lf 3244315) (lf 9002983966861419020308) (lf 3244315) (lf 3244315))) (node (node (lf 86441664369572614215221262) (lf 8043708236831480463376) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 981902374027870294) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 990900776048754758) (lf 1957999) (lf 1957999)) (node (lf 3195219) (lf 891813885987192880) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11208351879) (lf 107215269134360) (lf 972878680487854136) (lf 11208351879)) (node (lf 499761) (lf 7084333436405832597532) (lf 499761) (lf 499761)) (node (lf 133605092909203) (lf 1062926485121916940) (lf 133605092909203) (lf 133605092909203)) (node (lf 141303956283577) (lf 1098953083654209544) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 26939175837705) (lf 864793393975787578) (lf 9003056050843736145988) (lf 26939175837705)) (node (lf 101717107957911) (lf 11275206740) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 909820589593149482) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 945837291111579668) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 702640708586242064) (lf 3959660571) (lf 3959660571)) (node (lf 8389107741) (lf 927847083871420480) (lf 8389107741) (lf 8389107741)) (node (lf 7986815079) (lf 1044957721445335096) (lf 7986815079) (lf 7986815079)) (node (lf 3457325) (lf 7969795171841569341478) (lf 3457325) (lf 3457325))) (node (node (lf 1318945) (lf 1135030261064368144) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 105013293342740) (lf 1663051) (lf 1663051)) (node (lf 111225898279995991998988336) (lf 1004423676739420234) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3490139) (lf 127550328635440) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11342520453) (lf 878301993364799516) (lf 9002983986652628320312) (lf 11342520453)) (node (lf 855780147877691534) (lf 9150449837458353291292) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158293) (lf 1004403881905946644) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615707) (lf 6789167508031340363788) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570207763) (lf 123158188548160) (lf 1098999263142838352) (lf 5570207763)) (node (lf 4362543129) (lf 819750795330633774) (lf 4362543129) (lf 4362543129)) (node (lf 14832853149) (lf 107758515421232) (lf 14832853149) (lf 14832853149)) (node (lf 8658067569) (lf 9002839851673342902292) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537050976269) (lf 702640714223419408) (lf 33537050976269) (lf 33537050976269)) (node (lf 140750441922744) (lf 963883575726997582) (lf 140750441922744) (lf 140750441922744)) (node (lf 1621361844068098150) (lf 120952655151164) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3350935) (lf 1044928579018031146) (lf 3350935) (lf 3350935))) (node (node (lf 1466531) (lf 119858042454040) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 909832137216704520) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867123) (lf 990907373118521426) (lf 68727597867123) (lf 68727597867123)) (node (lf 3285391) (lf 990902974870536240) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13624500363) (lf 107214598897718) (lf 1062960569982206012) (lf 13624500363)) (node (lf 1466419) (lf 123155772211228) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 990873288258060308) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 70926889558109) (lf 882782497342455820) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1946361877) (lf 119859854393428) (lf 1946361877) (lf 1946361877)) (node (lf 67623924949035) (lf 1008923975952810030) (lf 67623924949035) (lf 67623924949035)) (node (lf 1013431976714764448) (lf 122610311200816) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227907) (lf 8117459186528457113620) (lf 3227907) (lf 3227907))) (node (node (lf 121506572181645) (lf 7084369458605781860368) (lf 121506572181645) (lf 121506572181645)) (node (lf 178126521409602) (lf 1135030265225117774) (lf 178126521409602) (lf 178126521409602)) (node (lf 16040960235) (lf 990899676537126980) (lf 16040960235) (lf 16040960235)) (node (lf 3227975) (lf 8707746001783609655338) (lf 3227975) (lf 3227975))) (node (node (lf 8486322024707295297670) (lf 123158187737112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 1098983321566609416) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 1044956066809110620) (lf 8121147479) (lf 8121147479)) (node (lf 3375485) (lf 1098997064119550000) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p36018 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7f60ed81fc83ff076c0ff422983ba08a2889c07922250a2e0ef828a851f077c147444b86ee112a222c377088907de0ed81f6892713e4249449189f21242247c4f9091d0b1e1a682c685970d3416545fb869617ea149c1df05250a360ef828c8523077c148422b83ba08aa1cfc373073d11261bb8448891713e4245448d89f212321afc34906bd0d761a4835c8a0313d428044c589ee1312260c4f7098112fe27b84be898713dc26144ff89ea13fa27ec4f509f9140e27a8502a36f0dcc8ec51a786ee469a8c9c1dd232514a629491b6a3db073c8bf513789f244da8a2c1df228944ee1a6913aa3d714bc2f951e9812646028f3c0d7007e07ea38cc7f50e31098e0fb81fd0aa2098a396c72d033d479628c85f2a3c700a408347af8f921eba3a8c7f50ea147860a68180a3bf042c8eec1cf06c5476e01f91d703f547660238557073d475e05780ab003947567618fbd02be39ca7a5cf4b08a211ac2338ef29e973d2c22f845b1de93d2e789847321553aae33484e10d4d111e1bb84469d533aa47a584731d553aa623584671d51474e22f90ac8e531db439451d182d609340b44145828a198c21784b2a39f19ac18851cd893a125c50e47f38fea1fca8e5cb45169e10bc5a951c98a9a15ca8e3c03b0042018a8e2cefb2172114c85951c39e4642f422e90e8a3831afc36386a2888f176422351bf89f218441cc8490a37b322c6f6845d1b1d46ee776908d08ba41d28dccfcf1d9211747fb444781ea111a8dbc51b002207f2189c34b062546d601d8062a36703ac22451b18016004403151af801e018a8d6c4f909ea12a28d5c6c10afe1aa28d4c03b03f9469e27b84f9088515562aa85510db146961398aeaa3470ddc0758446a34319ac18943618dda0d828cfc377088d46762a080330ac60144385c7d70f8e1c2a8cdcfd91fc610047f750a3a146429c20090a883f3076c2a681f884af026c12b5199839a13a48ca431586960c528cbc34b0cd60c528cac14d030d464e2c7807f0451464636e85e50d1909961a78264a31f0d240e7835c9ed30984756c5ad0b5214aa1bdc36906f5386670c8e290182399a70cc0c3018a3862712ce251d5a04ac7b4518d8d8e1af432b518b8dbe1a32721c34b0b96173c18847778f8e1dda720ce4108e211647214e419c82117c7234b138aae2c4a8a3c3490de6451a8c4c6f30a05461e37686a8a30b1bcc0eb8362a307168c1a38273013609528c0c0a701a945fe3768362a2fb168c2ca85bea2f71b841ab517983a60d8a1bec36906f945de8af86e90db145d61b984fb09f20e7a8b9c1d522b545c6379850481b318dc32486d881a703640d280d28a0b13d40eb8504a2df02a4068516d81ea112a15cc345057145ae3838770a2d30dcc02080b3073d45461b984fb22a232728b3c2bd1625459600e9119050e0b2a8b1c4f9223600740a481bc8e8320343a05161834e06e4068472390061c8a8afc6670cca14aa8aec1d322b7029c06b41fb83b607ea589c1db16250d961a486f105d20d928acc34906c9455e29786430ae545561b981d301ae0104054839ea2a7074c06c512389f602cc891441b86e6099420d9151808e0e7a8a7c1d301ad453601287a30039452e33181450609452627b834b0cea1b628a3c1d706c945162ec80f5051d44f62e4852b0317181c2fb4189831206840c5505f8a8a00d41c847078ffa1c1a81fd13d0cb3417c154903e86ff1dbc3e8837f0bce158a32ac6590d7e19528a1c7a9101a1c528a0c6f90edd44fe04b817302f206f23eec7ef0fb944f6299905d04863e9a89dc615024e0b2a3c2c7850ff61dba89cc5d70cea0a4289bc615024e123a89ac62f0c761b62899c1390c5a44c638d87c90fed44be0d281a304ca1b3c16641118cd21302085c111000e042a896c075012d44ae27a8504a25318d432386d8a24f1e8c08351258a5616c42e586d88f47039c07281bc8e6b1e8c39a51238b5e106a890c34f04c51ab627d85af083d1aae35586bd0d5944360ef910c8e7713ec20d47038e061cea3c1c7c70f051dee3fd87848df31be43bd47d38ef61e8e3fd87d08e031df43c346fd8e021e8a2f5c6fd0fa514262b185090bd51df637e877c8e6f1ff439b425f869e097a88fc7fb0e694476075810ea2370484092801ca233048c08f801c86c70d241b151178cd2053c2604b13808e07f254cc4f7079e106a2fdc1cf06c506760ce81970cc20c1c3478755101a1ffa1acc34106b1016e074828e80ab015402d801c8beb17ec28885f493f327e417082d3153127e655682d7151d27c64fc8b1305c60b5c4f84b1393f22c4c16a8a0293f30b8416982df13f144567328e5d04963d82732c243048208b4732511383b609641115111865a0c84593510f86422c92825d04b089a1184824504ba096115482b50638b7616e4831510d81d2173c147510b834606ac0c35109834a06b40c3510788da115482d50fd857a0bca809d01321fa0a9414a901ea0270a8480950ff854243fa882c6c50d7a05341895103853a3e3287ed01321f94406074801d0a4a0a42809c2a9052e404a87fc2a91f5d43f6806829d208d40c681885b90b6a3efa818cfc10b76426a7cbd0fd1f2e16ec81850fd8b7216d47ca50fb807e010c0de50f984e209ec4be50f7804a043a87ac44f08c23c5211dc24d048a08ec72e50f38a4e149402c805f0039) (ReplayFast.packedGroup 6 0x13a435452e7829a4682939c5cf24e54b962e785f6a5c7072c8c186e70e821d841ad5235a586056491a8314a4ef1ccc93b471f815e07cc13240bb803e025a05cc13f0686070c05d8167017202fc38f8719026102ee39287210e321bfc05d8130a5c314cc2f952df8062079a964c5af25914b7612f81b3059d4b6e2f4900aa5b303fc0e0816aa5af197c347514b8502452a96acfc31d1e02fc71f52d381d20a2a968c12709214b3e3a987ce833b085c0ce52cd86ee0dd425f52cb85023e32964c0b304c94b1e30182b8a58b448c8c99188a5870f5c0ab84c2a57f0f3c95f52c18bd2041479152bf8d7a1b0495ec4c3257706b439d52b985ce4564954c6bf0d824aa295bd23102d94ad638c871e8fdf09b43f752b3804a44b2958d2310d194abe0128096a55b06b426152ab8bd6142a954c1e904ca06cc166518981664622953c563254b17ac3b852a387261072935c34b24d544fe010913f00394a861c98416a53f424c774847320d94a7689f8062a5370f3c1fb5299835a035a94bc58f0e754a5629785f6a42b19a490a52938a1e147c2fb5235844e088c2c79234a5230e4c1da528fa3260fd20b4c10102d14a3637981d725170fcc281528986b205b4943c7270ed14a162ad804b07714a0e0f9828300394a060479162a4bb04fc92e527f8292052c00e527d82a206f292ec32b24b949ee0e9917ea4f3053c0c352778fc216fa93ac14d232d49ce29b85f6a4e31afc36386a8a4df085c7ac526d8c1a1b62935c66f0626174e2e986d8a4d3169412a5267839e4652932c58d0455498e19b86e106b1498608891452341497e09f925d8cc20c1a92dc5850449398e1208e62a4b31b8492bc3590d1e49563f6876289cf1bac273525389ca07443e45251829e4852927c3bf0815493637584e323b5492e12f82650b5208a2909c4e30dd6484a912c4f9244949261ab91c90271491e88c82cca48b19d4262524380c24572920c101026948fe731822d1cd948f61ac91f7018d48e63379238a477029406b523982a20a2418b5237843a097a91ac15909851cb6391872ca4670f7c1fc52318e522022917c06101a548b605480d6a4570a0c1635229807607ea913c0d507d61cea912c6150db1488e2a681faa443046409c44e783a2139c281521f89c6140a90ec14f0985486e2d0840aa43306b406844b58282133432f84b4a42f1d7c4035215879e130a909c1d70a05484604981cd23f5483e1e79122a41b02a4905c09301a90676330868f033a1ffc3a08254a2cb07448b25209879e481e0ac8675098548161c98418a40704040b55201872610743678490a3ff07148fec6e706b147ee05480d4a3f30d3c27d91230db20f442e4852aa3ef1c4c3b451f5814e448239fc73f0ecd10261c28408a3e700dc03151f18fca17028f7c66909851fae3b587eaa3b7075428151c98e361da28e2c1410cbe10bc25951898b5e448237ec6fd0ee945f632f84b2a2f71fb43e6516589ca140a8a8c1cf22b144fe01b8039037944be2968572a203067c3e54f69803e025c40ac00d00c5204e29691c890230e4c248480f88b63ada406c0f50bb20a42405c7ed0d25106e1a7841a9007009489f4801869a4592131c1db04c51ff61a78f688ff7076c8ed47f59e9647123f7c6df22f91f9e0ef9100828b13bc0a24257868e095a3e4c4f523111f1e1a0917a8f7f13e48a8476d834e44ba1adc34106b509561a38254879b0db41e6438b86d60e2a1c8c36b07210aee1a282ba87930db41e442b7868a0ada181c34306050d5e1a0835686ab0d041aa435386820d4a1c6c36b07190e3e1b5838e886f0dbc21b44b589de12d2205c4f308151cae3b6872a8ed71db43b5475d8eda1d723a9c76d0ea51c763b6871c833f1f240cf47a78f921e9a393c7c90e4d1e3e3e4878e8ebf1f243df47138f921c4a38dc7c90e351d263af87488e231d7c388470d8ebe1c323ccc7c70f311f963f387e48f1b1f9c3c647458fce1d1239fc7e70e7d1e963fa87a48e971fd43a547ab8fea1eaa3f6c80310011ef640187bc8eaf200c3ab473d90061cf2399c80d0e651bfe40686fe8f7720343dd47a9901a1ea23aac80d0ea91d36406874c8fbf1f7c3f647c58fbe1f123dcc7df0f71051e3f781468f871fbc3e147958fde1e523c4c7ef0f111c3e3f7870e8f6b1ff43da47938ffa1e4a398c7fb0e611bde3fd86f68f3b1fec3ce46bb90221aea3e7c8150d751f3640786ba8f97204c35d473390161aea285c7cd0a151cc63e5850a8e5f1f3c285419f8e62067a395c733033d1c7e397819e8dff1cac0cf41478e3e051a000c6ff00011bee37d80008def1bdc000430586860c12183c343060d12ce27784b288fb13c423e447f89e211fa204c4f308111036279840c878f0db41e343cb86da0f2a1e2c36d078910e61b78438a1eb11a487a51cf8696473a088c4f702210d861a48360a3571b248d551a983b646a28d0c34b234146660499198a3670ddc8d951678aae459a8ecc1d3230145b62ec916ca273077c89c514b8686452a82fc36b20bd445e270911684c30d3c1304267869e099a20fc4fb083d088e0ee8222844f0774113422583ba089225ec4f709790f7e1ba83de80b7077c02d441989f6106220bc4fb082d107627d841c85930d3416442cd869a0b32167c34d059d110e1bb8442862f0d2c18b431186960c42187c34b061d)) (q (ReplayFast.packedGroup 6 0x8fc60e53af89f213dc9d553ad8b9a469a9d5c0eb08894ea61bb916c984b13d427c86190951302e61291b718154e9e33a81590629495e370865f24ad4e960ed820aa7474a942b053a18c4a158a90cc1a124314e7e37791daa6ff4dfc4de5399806a07929c9c75706094e3e30f849ea71b19a425e538b844e145c0fd536780d24d9a9c4c54100660e3a9b3c577079130e62a08c38a6330af40fe52df8a864b7a39bc7370df54a2615e828e80fb01f403f83149c13185498c4d3b873e00f41de4d23896e46ca689c357189218aa630c52f0b9a19042fb4439838a4a22071c0e30b8e10e262bc2f118ae344c14d8c60999f4df43e54ccb8d42331e29985f898af0bc462b4cbd8256014262bc297054e315a659c53326cd32c632285f498a31b943158c4d86b631263b587f89887158c602c7d70eee0dea5efc6e506b52f2e07590f68e071c0c3bc45918766082a178c59105e22f2c3668c429797164417882ad18090bc617882ad0d9a3424116936f199d0bc61a5834d051a314428f82f1045a3132366c34b069a323a2c8c34b069a4b4a178c34b069e1b320fccc4926da2f2c6588591045a340c5ef81f905e231222c8c59127122f2c624823719634e4c65845918b2616446244c398066331a606c54117ff16d42b04bf98a822f625e5cbdf17952f96027870b0ac12f7e1bc8c4917be348c6654bcb98922f2c9b68bdf181a08b46084bdf98924db4120823519591ec639587b126592f662dd8560979731241a6834f179600ec5ff81ff0a2e4e3c5ec829519652f660fc8c4905e2340a5e5cd3b18924db49bc837d0ede1dec61c8bd9179608dc5fc83eb17be2f94037857d08020f2261ccc4926da30e40fc9379271a32f41788237271534ee624939919b9332e624936d181a08dc6654d2387e20f942c88cca998f10041c74c3983f2312461c8bff1a760a546914c3983f231249bc8c39198e38249cbc3f10771331e0fc8c49046e331a61cc1f9187207e46248235198f4db46634d4d84d609d457447078e0e013a62dc5410ac11c0638083c883f33534624834d069e07e41018c5a999731249b68ccb19ba340c65683f11a1f08d46084ccb98924db4120822d273230341f88cca98b74e4c9cb8c5b0536343a9cbc2a3272d4e762e6919e9a9b0d34624834f0a9a35329cdc5cd0a554e66116936d196d4e5e14a939318ad4e161bd916b009d4dd62c2822a996708b49b68cb28e5f1e0c3974d23a726348a9b6c34b069a0d3c11293750445383e1a5834d01d20a4a6d6c119262e358e89881349abb09ec1398ae09aab14cc35085f09a8700cc0284d178a3e17ca178d39305e2345c14b8d4697a717348d142f1a7324e5c14b829505e214cc6a18bd29a9b07fc695c003001e04325e9d3791ac63534695936d1ab22ffc5e9938d06f6113c2fc85cd1aa9350e9bc86a11ac635346958d5d26da3564230837b271a2f4c5ffc20126a90bc69bc8dad1c1e350c2a082f104022ffc019938506f94e5e9c99396a7334e4c14e939799a208b464a8cb085e30d341a482f0a72b00cc0948050a7270d2c1a6834f27230a341458519001e07fa366c07504551646366834b0dae0d341a7938f0a2e16440ff800d04454e3e1a5834f048608dc1128caca71b1504019834d06921de43b8870d0bd6013c2b08563052a09e430c82f319a94e2e14b8d66a7130d2c1a793878b1e01fc1155385869a0d243bc87710e1a17ac028856305c618641798d42a7071ebc3e55381a556158a9bfc49b13614df627980a1033d4dee3be86faa6f30d341a793778aae011c0ff53758a2e00340ff53738a820e2a9b8c5cd0be14dbe1a5834f26c932561a5834f24b5323e2e7828c98933124647829719294db61a683490c8a0bca9b5c17f21ed4da635085f4a6cf173435085f8a6cb01d411153638a8200cc1c853618a82158a9afc48123454d76010935b81d604329abc3b119530ebc32b4c4986960d3414692d30b9e31241568ca885e34d5c17853598b9a46ca9abc6c5069a1b4c1a482ef0ca14d561a6834f26a700ec0fb532d89364cb29a8c3310f8d4d3e1a186610e654d363a68760a6971b9c0e5827b24794d260ee81db04c14d1e21f84928ba7175c2e9468f8cc21a3a82aced9055a41529a2c093039a061a9a1c1590cea13029a0c0a3014a007299fc6ef2671487e375921ea3ef47dc1ad533d83ae1f2299dc613059d4ce60e88500a66f075489553358c06047415d533383a64cc61769326a65f099492586c10bf5497e19f821724bd4cb608c85ff08f94cae3a8875886ff1cc41bf532993ce16544f153278de245628a6c07503ba4532992c4cd09962e52991c2dd022e180415d53218496090c73a531f8496090c7334e7d848239f2751d00704823a8a98ec49b093a2e12728c16302ca394274fce9f0496090c7384e9f9ffa090474f531b8b2a1a4a98cc12709254c5e2ff862aa62b05240c0531381e603bc0de53118cbe13248c5530f83920cc437082df06ad4c361a5814d03794c2e0a68314a613053c1ea84c2a60f07a41335297844e169c94b53058126034a981cbb5137a10845be53018b5e02cc20e52ff9cd208d47ac52fd874a0e8c10652c7823a4b1a97dc3a50746084a97cd2d320254bde183835925eb1d5c3b152f380ea4bb2978d2a706f94bbe03080d6a5db161411352eb844e01e403a80d4a5d3) (q (ReplayFast.packedGroup 6 0x32062f38b9898b31a0422b85b51731312e009810e980713e427d85430a8215e25dec013000a04324adc42f16c5021e120808727a208d465740878482021c4ad824b1a0d256e1208cdb0552343414b80bd19a51c4607481068e1f0ebc1fc46fb880210d22afc55f0ee1187601091af021915ee2a1803103c915e66d491b7194d046e2c28228817b173c6654087849a13e427684fb0e1e02f46408c71177a322c1b680690df631a4236837b0ede1de43b8911f0ef61c3438885eb12b612545c78c03079615e42bd8c5918da46dc1d48c4b178e00c404386f70ac601440f3811b0c36188430e93dd026931666458c81180601a46458c8118d211b41bd876f0ef60f1c2008c72980713e427b84ad18ee0ddc8b68bef853a31625c7c4f909f6150c2a08c4b236e31b24adcc8b190231a4236824d0d8613d43688c7d0c9e187c5c946fb9916093436184f50da21bec63e864f0c3e375237dc6fb18ee12b46398083037606a427b84fb07420ebc6368bc701a24f5237dc06906da13e427b91a7088a146406d800f075e45d45e38c6d18e6100401986fb0efa4e2205ec70f010606ec27a81a909f6256c64293af017a36145c783a1075e03446b2870f12b6321405e8d85171e2fbc22b8dd9010606ec0d483a1075e36c40688c031c1b100406093d897df1c3c4ad8c851bca02f25c7d3af0d861b4427b864f17de3834256844d171d383627a8ded1bab118c5c94bef89ee37f46ee845717dd36164ad870f190a02f49d78c2509ea13dc6c28dfd1bda11347064d85849a187c6ee84571bc905762008b60817b4ebc6ea93af1b6e373422b8db3010606ec27a81a9075e3612043c15d017a021a9eec71d0f9d4ede27c84fb0a86150464c91b71ae1384e1c283b8994313e427d8ca1236e3672706c4ad171532ae27c84fb195646dc6d84bef895a2e3a4adc70f1c0e4ebc6f08dbf010606ec0d484fb1c1a36046e98bef1be20ebc1d080d112b52fbe2288bee9c1b020c1bc83f69beb13e427d85430a82328c8db8da08e1f1c3c6424dc38b0a1672642c08307ed1c3e9d684f509f213ec6428dd50e1e37c46f08dd317de370c1d28da108f610045b54dc39ba6020c0dd84f509f206a427b80d117e603046e189b697df374c04181bb09ea13e40d48b8508f636841d280d11a7e2fca387d3ad010606ec27a81a909f62fbc6e7870f16c610046cc83a501a234fc5f5470f9b9e01a404181bb09f206a427d8e0d080236648db83a5193e03445f580310182013c6fa870909961c3c0434e0d89ea06a40d884f709f62dcc265818714d12fbe27a84f709f612b46f2844d1ba2384c0608e0d17dd384e6e88083037613d40d484f709f637d40688e0d874a3674700c40116e537d627a84f7136d379625684f509ee2e2a6eac083037613d427c81a91b6e36ec6df8db3089a2e1423d8d93074a36160688d3f17c5321604193ad037613d40d483af01a236146db8db317c6321406089a709ea13e46e1c42f1361361604181bb03520ebc06883a1275a13ec6c28de11ba6256e5f9895b1b41361604181bb03520ebc06883a1275a13d427d8c85095a35966e78beb1b320304692c4011341321604181bb03520ebc06884f509ee321404289b6990b020c0d484f5036213dc0c38a7c8abf17ac2af4c3d81d20a424acd10d1a4d0f0615e910c849b25646fa83c11b0a384c9d68de509ea06a40d884f7049a3804692844d190a2e2c2568dc302160f940c3424d9aca0f046c283ef187a0fb41268e0c933711ec200899a97ef2fdc6d2c4f517252fde27a84f92639266e27a84f909f62daa4acce13078236149d68de5037606a427d83af07422fdc6ea8da512b238041f783e1187a03446e1895b818210049ec899a92b30f046c28e13074236946ea8d65275a379436586c3098e25641f883e51c1a1aa46e1868708024f724acc4c7078236146ea8e13075e2fdc6b293ad1bca06ec27c81a9036213dc61e818701a203040b2895912b610bc4ab4d3f8182269a692ce13078236149d68de51a4a13d427c84591a7e37d40958bf7074a369423d8b849a7f0f046c28e131a4a13d427c83af09522fdc32281291a7d0f066b28e13275a37941e0844f1bea13d427c84a90c8a0a8469f4cc98d8606a41b182ee8783384c27a84f9078212a43228d3f0542359221ac0350a8a0e3a1e0c37b0ede0de470993ad1bca0dbc36a81bb09ea13e427b84fb1bea2e2c5c28b63086a11ec6d291b7276e14ec39883c11b864f44664826704362bda9eec4f709f62de425683e51b854f6e27c84f7088a469c007851922e94d9e000878926cd4f6627c84f709f62674217899e9c27384c1548d64a7af00f48ba53d5818210044cf4a6f810606a40d884f701f205840c184ad08b229ba9dbc4f909f637d469d93b6a7a713d45ca53d189ee13ec9e7c07f0b1e0f7a9e6c0e92797173c14853c98182255a9dac00d012d34969da8d251bca13d427b93c3085e288a692d1a709f24ebc64285cd1c26111c14f8d24a78f13a408551f184f647c29e2d2550d154f0e27a8a12a78313e427b93a8a77f00a408653bd81d204329ddc36305e528a64e78a23099a28a29dcc5cf0bf14ede23d8da4a4d3028493453b589ea13e450e4a0f89f2283a9d9c7b50ee147c637385a1039610848f8835aa76313d427c84f717390d563738354a3e347c43b34c15982a) (ReplayFast.packedGroup 6 0x13d45c844318af210c42ad82a3010e0a8460e45798862379460c824119ad10c6218857900a20dec3b885eb275a2f242e18bd91b9d170e9d68cf88af3156c8d38b8e88633794218447585360a9c68a443188622f241bd87710bd630942b144318ab6014422a8b8f1bea00940bf871119110f0e0bf810a872305849e4437f8b6a10045bd40fd89ea13e45c2405180a203f49d682a705460dfc6bc8d2f08a637946be437fa75a11746ab40fd80a203f41568d8e81fb014407c84f909ee11cc8de837722da2ffa028c051075e170c1f683ef06fe11ac22980fd275a311c1258e1686ff30cc1258df881fb30bc1258de880a30dbc02883ef01fa2f0c1f6824b17f903f61f083790066131c1b58bc90206350c8ce87050e1a1be43ec93890722158424b85ff0dc60ab415382a301fa18ac37b87f70f4e11d4218873107863542028c5c317ee300c1bf845917d6373c019857900a204a46f28d328af31c1438686f90fb24e2460684011bd20f8c6db437f8b86300c6e985790e1a1f64606837e8af337942bc4c039806381c22f8de0980711c422c8dec97ef0dc427c84f722da4eb45fb847117ff0a6c6944bf79c0e0a7469045c38b864eb45fb8e0708d637c25fbc47108ca37f22e1c5c317bb119422c8ddc8b8737842298df08af334e49ca8bf286ff06ec0d48bf31bc238141f883e3186e36fc6e980d11c190dbe5fb86c30da2156c5ee85c31956090c2bc82ad06de0dfc605865104261884560457989f213ec2bc45c38b862f7627c84fb19ce46dc64645c38ab62f745fb836f0b86302427c84fb27c2156c1068ca70b6e2afa2e1cde50b86302a5eec2a7193d170e1508c9e86df156c04385c3171e2f2427c84fb275e2f7460191b719220dbc6b88c091b5236146ca436f8ab6021c2e18b8f275e2f7427d84f9180646dc1b78bc906f20fc41f28c591b52364c2568d950aee4ec45ff843125553246655845708b636841f78d709807156c5c793af17ba326c6488cab08a2116c6018ca09923156c5c793af17ba021c2e18bc9192232646048ca71b0a3272648cc9b07de328c1d0844d194131666b88da107de0fb42e1824b1b51300e1d08c9897ef300c6a7855b19362fdc62c82a7171d316614b82a119220f046054c0389f613e48db83a519320ea4650855b18062e3c234837b0ee217ac64e8bc917b23232601c4fb09f246dc5fb855b01f23024653824319192fde36184f90da213ec2ad8cab180646dc1d483a51942193c64c861f08ce2fdc50b4c0399560ab464d8c030a32156c5c7829d054a324460582bd00b5300e6018c911926302c9eb8c589807300c14a8c0a98074f5c14d855b19ce0dfc1218da8979314ec2a1854118062f249eb93b719220a5c6a74c93a7ae4f7a601c5430a82300c64d93b719220a5c6494c039806125402584f909f6156c9f0d1b707754ede9db82a70a86150464f53b78a82150c2ad8087171e170c68dc0e927c5300e2a08543180632ac1548c9f9926353a648c4f909f6327a601c5410a8632846f285410a8606dc27c86d109f6156c60582a51956300c5c782951a3646dc166910d1921300e2a08543181604a42a08543054a32ac6508c03276e13d49d68bdd08ba284a601c5410a860e846018c0b1a37150462cc2a11a9d300e60183a10a82150c1568cab0c8a14dc2fb85cf0536346a60ac6450951300e2a085430d961b0c2ad8087171e30542e193af1bca300c1f78bdd19561a8c1548c58a7bf326c100803b263136063b98d318fba165a64fcd1b236e32425eec4f909f6327c8db8d98979313e427d8bdd236e2f22649c4f909f646dc64b4c0b89f213ec69891b719250dfe1bf8c091956302c6c08caa982b0dfc604824d0a8615046558c151b030a746484c15849a1504605c4f909f646dc14e8d1a8b8713e427d8c0a86ff021c12684f909f60dfc2a18541181609341bf8543181215046558b8f182a1b2c0d8831525a60af42e14c15849a150c2a08cab1b02170a1bfcb8f01d23024043837f27c6311a1bfc37f171e0af496980870d9606c460a8314a78308048d44c15982a36069ef92f28b870aa464b437f9b022e3c07493d5049a021c9f093e501d24f0436581b107d60c5414885c307e20aa46ab836f1aa2352c2be837ea7cb303c9f1c02502194f8604392f318294f7e03a802501d2077c36181a9057a016c1b18525003a07ac17753dd80ea089a6c0c6d503760992604cb8f049a30249ea83f31b0237d669c82a11ac136061f883f31b024ebc6f08df51bca37c4227837b0ee217ac67f8bd91ba54f560438c14a34f4ebc6f28d330542355a6f2c645235930260438c09182a2e3c6f2824d036e1b0c27c81a90da213ec1da83bd06e646dc69d803d0a3a14ec8d382cf19124f541b182f30c324bc29eacd4b052e34628d3c0250d9606c407493cd003a01d418a4de5971e021c60a8025235a191408680e91913322414a82a11a29322669682971a2130265c793af010e00a41f183f1185230bc60491ad0c8a3064086829501d2305a604cc33089a37925c7c087049a30245c791a719120fc4634837d0ee217ac9ea8c72a7b30af414653d597b23152952c4f709f601dc1ef51a7848631526eacd3b076936161be92a517fd359616f8d07826a334e8e48356995f371c2568de8965f12b459740e388aa038a642c4cd171531666a98c591ac1)))) (q (q (ReplayFast.packedGroup 6 0x374c36091dd27e628e44f1823f048603fc77553f392a608fc12182791dd603fc4a053f18dae1b5440180251895254e13c8952a7df46dc8b4825ea7db13142754945928a09e459153eb80fe0fe29f4c27704f226329f3d38927cb09dc13c8996a7c3054402a4a8f85aa2a3a9efc07f07bd30ae88f8c2aa7931b949244985961209ac4e04945930a0b8c16b8944930b261416a894ea76f25bc13c8ad8a76b0b8c56c4b239646418e17182d713ed2c8e59182d5145525ee13c896692e725ec13b827904da25ca829ca0105c62d6a828d06320a616dc82853b193c60b9455553a3808607f29cac9e315560b6454b52158a1e14348ec921501a949260e49248a713270413a8b5aa6fb2034167534d8072124a968c9e315b2126c5634f27a5a209e413689609ba73c9c13b8dd2951b2a349a3c27704da2a1a546caab04d22a32991c04703f54c8632282f8a2d745ac02952638086498a98dc1e905e548d60188ed0815702ac91a457b8a8615ec39a8560a613129c17952518dca072492852e386ae31243164c81976a051e512849d172103762f28c8080db179436e809d09e6071c31587f70fe21c6c3c7819f269e1ccc09a813908160374036865f01fe0006026814700014b464b6826b1519364e53f8b911b262eda916cb5504d22c126a6c719180525ee6a6899504d225ea793cf2712d9436e24e89a69e1f1c140274f0d9e1e3c3286cc6c90d8248b2792d0d90b6e436a787c5bb0b723c92786cf0f0b6e3c32960c6dd0bca18aa955c601022e4402941c03b00720b3a3c1c00327691ce639c878320bd498e16181fca4a34c8c9a68356a2db0754287850d22e645b291ec0c5270948d603a825ea45b138c35140cf8366033a90ac0a90b614716385804ea37b074c8ac51a780663b428cec50f0a1a45748b6d22d0b61445e0098096a06707a41664f7382b21312793c27515553b46027916b06f93b3e053825e9d470b8416f8a2a9c2f179417090469c1b2b6413b8aac9c0f096c2d84e05839a0602700c5431be137e63eb877706f937d656d8335155537c69d1837c9bd318642fa4de184ee09e46eb836303a625c419f89529baf2abc19f8a329ba709e44b2441ba2d2106a6d6c49b1b59371e0ef92829b7f072c91e48018a4a2002670c60d19c136a69908ea29b431b7c98d4d958cea48d26c9c4cf2581206e135881a9b17119c1bd4c918a8e32425f1d1cd17c536161a3937c9ae309ec9714d5189964712623c123188d266e199899a9a8718349a34d3f89be4c2269cc1c524c534ce26e92149a43137c92847c983a61f2267cc4f7222d33d60d081ad01a933b611f822d1ee5339e925822299c3149c292911b003a0e6c2484cd787a602b420c4caf8c2a4b42655c5470a921b62653c6010571328e03a8071224132861f880d2993f053c2604c9d83a213fa64dc3df07e93266336814f0876137c2604c938b0e0f7a648c57f0a5a14aa646c6d70d9e13e4092849118b301040de4c4783de0b32620c2a7052e3b3a61bc10d030530ae2a181e4985330a414d82ad204930a6788829d1d9930966129033055a3b42612c29d05363c9a607c5d30521302e27d80a90379300e0e481349093076c1b9855722bd211e42388490a552ff60e281cb039224fa3d0c7c30f412fde2788ba697e7274c0818a7497cf2f9c08280ff13f92f9e4e4810314b12f8e5138499174d2db614082ae8b4f169c2954b6589ae0f3c95f85030342069426186c90e7529be2ca86df0b7d266e13b91fe881b027421085a108191e9e0eb86f30a0115e603a822886ff1ba4327415d83aa035207ec2db05b2289a028c36f035206c42ad815d0af20dfc07e8c33010e03e402887a70306156c0438df102c213d453847a789f60f841f68dbb1bf2266c6e840fd86fe15e49d6836f09f6156c07e87a7185e378404383e107da01446db8de91b9e266e20085b516c91e9e07e836f06fe15e42ad87a701f2021c61b83e11852266c61547a78ab60dbc23d84f509f22e3c0288b8481fb0dbc3d3844d08f603f23d3c4c706fe4eb427a81a90362156c617808702c203e4028818314e10dfe2bc93ad06de0fbc3d383e509f213ec1f8837f1ba637846df8e050b6a100423d8b6c86ff13d427d8a6f195e2f8c6db837f1b9d2f8e27c847b089a12b45c385b51b6529be53784f509ee37a46e785b5175d29be27c84f708f611345c147a78af20fbc1f293ad02ba0dbc27b84fb1b7637c46ee84ad07e237e46e885b508022dd2398c021021915e60ae836f070a156c1da44318b9e4a220aec55b086205742bc8d8b1812057421882a71a95170e2e785f28af310c40ae824319c1057627a85c300a2057439883918b6a2e420aec5c30af20ebc9d6815d054e354a0aec05101f20dbc0dd81a90362057406887a7080229bc1f0818307c631041c88e0494df13d469f8c288f4f13d427d8b6282bb13dc27d83ef07ca0fc47028dc7195e05722e1c36f275a13d427b84fb0ab6021c60485c31bae31041f783e51c0a371c6578e008b87156c04385790b861cc61218cf48b870dbc60687d10df24e2420085c318524f4411b8c0e8b870f941218cec8af30ebc9d6836f09ee13ec2ad8beb0af2021c5e183f107de0f945fe8bf317c62f9c2da8401095a2dd22bcd3ad075e2fac0288be70b862ff42da85788b870fc41f683e317862fcc5378be28af3) (ReplayFast.packedGroup 6 0x6f2945c4dd0985492e2f385e515854926248942b091548c603c8226a3cf13140d584929c9b090c726507b8cbe05043468f85a46205aa575caeb0bc62b8239ad07b213a3d1c90a873526c13e0608c92489d4717942f48afa9c9b08b47c04e138096384a612c22d04863e12405c6dd261e0cc42f2880a96a748a48f34a87a8420832515c94304d2251a4b2c10102dd1386270921c92c3358c31547178e2e258413489648e2f09d41358a868277049c167406d80da1c5c5a9813b0a5a14cc36089e31d4628ac512916513a2285408585e7020a4a34726471796a61c5c92581d3184911f608e847ca49709e45a9806d246f46144a540ab8156492a38bc71700da09e44a0406d80da46145a94e5581fe040c5394e4d8482395a359c6c10d9e50b2098c1310b76090472a413184823932036c71700da25e4905406da46e16bc945871716a604ec29685330b2626ec5bd8b1f038e13cc569811705aa3a8c5da892914fe01b407f8339018a04c42cd8bb7028e1aca494c601068a1b042cf85fb23da2cdc5db82810cc21b749678ca680db4a2c91b8b1f027614cc2968b530e2e2b4c7518bb50c020b5408b8345137616bc5bd89290b3e166c5db814700d948de5a986c106c604ec299852d16a648dc751928b0e2e06fc0e78279128a26f44c094250e2e04ec299852d16a63a8c86d89bca84b045c4ae833901fe164c09a86b30b3626fa945c71716a61b049458f2705ce0d7a945c13b0a5a2d4c945923715a54a2e17381e9041548de38b919ca45b0ba4328519d84f225aa612c06123391c6e61485bb18491c5e3928b528d67179436e87170e361fb43fb868b0d6618aa72fc241045a397a905c9bb04d62c128b6c03d08313a8e36086cf05da19424bec26d04f225f24bcc27904da25e25f9c0ff17e52d4e5a98a8d1ba6029c09d86c1284a3a8a81fc1cd24153a8e5a9922d15a52d4e916916d00c22d4c4a6827514012d4e8b68061245a04ec29685330d821b3c5a9864f094e334e81f8b5496a745b4030922d00961b049c48b5304ea3a8c91b916512be334c24e89a899a71b94669523780c240fe13a89ba96a748b48b68061271204ec3608b5522ca29745a9849d16892d4e030899512e616bc59f852d2516016402585350a1a1b04a17903f04022d4c5889237073e0ed25a9c1c7013a13cc1a2811702721c5437f814116a650c626b84fca46f017c02c85150a261b043678127226e0b3c89580f5101a069491b542f838e012c36486c109422d3c08c85ff02721c543d4847d085a472c26b850303421302945c2d105ba082c0f48b10a287450c09c522d84ee48b46e98a8d014e04ec3609425155148b613b922ca46f48dc00e522da45a04ec29685330d821b3c945942d894e193a945d28b245a04ec29685330d8209e49f2859b133245944aa833f285a16ec4cc85e5213950b64cc85e5210d4a2e916813b0a1e1434360928b0b62029ca12542b82421122a12c15d07e6476a945c1d50d8202a494580d4a45b09dc13c922d132530de009814b186d48b6030916da45a374c8b69425245a2b4aa12c277284950a60d582cea84f045c6535425a45a374c8b6922d1551508e26184bd02a6467aa10c3b9077a12848db541f8bce46eaa0ec5ff08fd506626c84c2a45b48b409d85af0a5a083429a85330d821b3ca0c852d041a07a4a0dc2f30425506632783b9094a46da916c97322da48b4136827715cd414e829826d04ee27a2829ca0104d227ba09dc22d048608fc829813b00c215bc106941904b63deaa0cc13b20a601841168243047e143c06993dd1ef5505e01991c518b550560489118a8270d441795411872616c295ad2b50269334e0e480ff065e334c09b540da2320b2ca00c0f10379202e40587628cf719ec39953f382b205442245053a0a64fca9ccc139226218aa831c1270599414e09d850f0a1a414ca069401047e090c11690630b624f741ff93991f02503e3b887930845418e2b7940f040207a412d8f6b1f124e643b885eb20c61592a07c3812809503609d856f281708fc1219409a0624212a00c56f0a1a084c10682e7280207fc12d823f2807090c1168f7aa8031b04001800d23ba025a829d403027650044b9822d048608fc2b7838120a65012a03c6c90d821aa2a02cf452136380483950538ade080412d8f6b1f124e643b885eb0aca0b8430c9052a80725cc121822d027615bc106825b047e3deaa00c9730276500413c8277128e15bc3609403015602ec8b28992a80708040f4905105aa25faa00c973045a090c2b7820d04b63e242dd8f80a7330e041be8f7ea42b15149cc519183461242553c1a3225504ee09d8aa72322074c90a53ff838a0cdc3e353fd8f7a1d8a8c8ca8d154e04ec053919102ba2b4a8c8c0a701aa07548c84aa782761c9409d93f1048608fc3608aa715560754041809323b6487c51c84c709ae2b6c0e28acf0dc24fee0a092b725ad2a9e09d823f04864fc4360827703aa020c04991db243e28cc26384d7155e2a9c55286df25ae201c393816f0202275a9f8cad3232309dc55447258d8245e20b8c0ff026105be0b7818d02e116de2f286df0e4a1c9c3f9880723221a4c35985b682774fc49f941378276063c09b53f99b5216ec74b53f7832a05aa9fac6c123b94fce11f824304823a322dbc5b70c514fc66e986c106c647740d181a527e2)) (q (ReplayFast.packedGroup 6 0x1c524a3c49d27ed24a607f81c10dba1794a334807a30a1fde3d68133017249ec90547ad826602e4360920b15a6074ca268b1f0f5224a4279920d16f51ea609992408f4b020c90c41bf86ee4d0c492416b826602e45824133817204cc0b5924d04ee09b405c8ae702d602e493d813282d706fc13680b904ee1b04099816b15da476ca2484c709ae2b845758a3f15ca070419f8101262205047c241bfa30a05ae05c826d04ee2b9c392813392e646144bc40b9817204cc0b58a01144a09d44a6944313c505ae09980b904ee09e44eb89ff2886251a099c16b037e49340df8133017201b45da8b5515a6018417286e5285e24ac75685a90d9e2e440a381c9014e035ca1e81cd163e29fc08b83330202341a0dfc16b026602e49c481bf19a510263d78768837f0b8c36081bf04ea1b944d4849d0392138c8b2895f09fa0ccc08084a106ae26cc3b281191a9906fe17186c1132a071c5a2849d09c6459490f8a5d09fa068408084a1169e046409a87150f524cb42168111239505ae05c81bf081205ac36080b9026606fc20487a505ca4cdca218495094245cc6fa8ac7009651fa3d2cb5d16b6167c36086c90b5e1b7459f84f303aa029c99b9443168a125425080d50a064ec42f18b4f07d217fc98b87f70fe21ebc9a7932d165210b47b991ca881306fc360916508111e3608c85ff093a0b8ca204409826602e49209388837f04cc05c85a900da1b3c5da892b124e2edc5aa86dd1d5a0cd413a82e5039226ec56983570eca1fcc36e8b91028e178ca1f93170c022e94a1d8b1e826704cc204924d00da1024a178277017223847568b57155216a43678b43093a1b8c0538061287a035c58781bf2895102605c827704f24f944c981330d8210248b28954881309dc13c898d093a01b441094771d5a1b8c6e986cf0382040420490d905c617742e794671b5a25fc4c781e90275102613b82791ba601b441094771d5a0b8c2d784e3131a04040e0849d0dc61b0420484fd0ab612844c785ff023211de6b1862c88131b0427184fd0942263c90f81a1131a04044c584090b7611dc4c884cb085e3c849d590e688ef487c0d084e30d92044496184c308820f8c8798a868813263c4c6810108122644265842f1e164eac86a44098d92167c08892c3098610b422083bf07c64cb487987ad07721e34204413384ee02e4360813308ee512455481cd014e4bba23bc0b904ee09e40998953132505aea218e0c826701b405c827708ee04cc0b59443155d05ae05c806d28ae11dc13b81330b2a1b040b594431bc105aea21944f281104cea1785a90d9e2d5c52d88e115522d645a181c11d5a0cfc24e81010bc6133c6d08805100e1c64393816b032a04d409982dd009650f4587447784f209dc05c93e5132626644aa93e903820cfc24e81010bc6133c6d08805100e1e94393847702d610b409f8141130e264426b934281731b048bc80b912d246145124969817209e491b40b9817225a48c28bb492e32eec5cb85e922f525a69fa897112d202e45f9810b249a01b4a2b9443289e3c324b8c0b915aa490c4b4c279017246144de40b9a7ea02e2494c6c1039e45641688117125102e639280b88a0b1b744b440b98a0a25c43b6948124260b8c2d485ad0b5e01b436486c1125629fc4938b7b13762c7c75680ff067213cc08b80b9166e0d8c0d091a12572173c35386a51722042c1f6941ea9031414920c06d28ae395406e917a92e3141456981d7243e28e407f806d28ae25c42f2917b821617d4794c2431e51292607f81031491436e24e944092d3070424e81010bc6519a282c6c122f214124a2c1c1248114169fa85050eda25148c289689303197c8bd49698dc609e44c0895d0382436c08b86012882269a4a9c6c122c914168ce8505093a25ea282c6c122ca451c16886e304f2254c0e0850512d217fc08c944112f5141636084a10a0951fe08c93c89ed70ebc1fa4245a8fe09141178f6aa8ff3d9c1189044a8fb05441894e7da63e39f2a3dc6c90d821a941f986a6a87b029c06b80d3034650f2a3cc83f05ba22b2410c821105609d4471482184ee09e44105477a8ee239413a882ca8ef09dc13c8822911f223c13b8882903b207413c888ea5bb07740ed81df25b925c656d827912e125ee4bd8abea8eb034c1f883bca8e74724987547181d24daaa37c1c5065e0d5aa36c1410dfd51ae28c851f0b6151a626b84c0a7ef04040e48337099e1f1c3b287690e321c9c9fb5467822e18044b054658346123aa31c5cf234151860aa8226a8bf06cc06b545d83660352a2dc1a106c54ba636486c125d151662539336a8af15fc2ce545583b6077c16454538b124f729fbd3f7026951462788d510cbe1ef63de87cca89f151c2b9544d85ce46f22d3c5ab0b4d512e08b82dd0c025102a1fc6dd0bc618aa78bc127287e382277ccf17089e3be2a24c4e523b5511e36b86d5224d511616f8706a26344c4601544380c245ca383c1c90e0d510608185e712c150fe2ec82ce8e0f03fc1978d068a171c1c285543d83d20b3c76782850af150ee03081e9024e3b3c16782850af2034aa1cc37706e6122aa1bc3f301a550d61d3820ca573077c1bb85d90a551db617392b903d21db2a19c4d7097950be0ee81db1d9d50b688d8490a85717342fb5425a3da042aa10c4a722e12bae5758aeca59f053c224528d816a) (q (ReplayFast.packedGroup 6 0x507608c849b2839521e2b39486a91319a433286c7094a0dfc2f792490732457aa43c56d22bd52161c99300a90717b41bf51b98c12124226ad1b909a9520637784a709f951fe2488a3f011a442a4d9cfff200a11847e7426f84de26caa3cc58307bd51be2a986d8a497492ca3750eb88aa11b48755477a69200748eb803b04c951be56085e915b9099e0ed8266a89347dc0634d178a66345c2ce53f786ea0dc429085130b3a0fd29f4c5cd088526364c6827527d126369fb898ca21f0cb488753f784ee26a29f4d3e9168948362728c9ca40751249069202a6fb4fdc7e5900508e63b0a9a5c46f1f8d4bde33081908e9f143428b859c8e8710849a543079f963fcc22e8ec2860b070c19f808527f50ae62c0859c831b063c0c6874e84ab1d943b087510eaa0c1415c4197824e32bc89b932326f90646134831b042e1b9c2d1830704aa06440cb92f6860f1d0c3a087570ec20c1c0c691fc80a30144126546d8dde44aaa30c52d0a2e160406c8572a8bf024c401545d82c2059475a544d86e65132a2cc25b2821436673290d89c0f16247034bcb82fe2f2aa0cc6692831509e16e94269e2f185478b544f8dde5162270c66909c1418e30a9062a647155c9914d438242350a69fc6711a7d47e62d791f8a69b00f49a6544d8a9e14aa88ad0ef0c461894804484d925a213424d8910964308ec59050d9a1b2445411a8e76a8970f845725449a406119c2348ec892432454490842f120d08ee11d824b046e39824b4c969226d151e2a385b0a88f0e4c65754418fea3d2c234844f1e3150f68c983f6a8773ffc1568ec0a85b0084a235415827247268e48352a82300ec97151fb89a246e63e187729d23117c7485181a3024b8a407d1fb101e46e29fbd3f71d9211b475b53f788e211bc7e75389a71246429f2c11702322c6a138c271155143e687c9190a7c31264562539397c62af2703c5511c0d436611b9114964f436459353898fd616f298ecaa9066628da98bd1fd21f31fac87c531188a611948744edb88d6118c2288f149daf3b5c76f845b1db54b8e2a881faa5331224262505ba53211cc22e905aa533413c22f9048a48316d471852379eba08dc7fe520d9ffe11cc76052039f9e3f242358eb6a3f746e422f84731f8d479e3c283c8a39b10bc0808f0884e32b4c1388a8a9ebf3d7c1198fbea2d745ac1be4b098bb22c22593cb2714b53a5e12182411d2d3d861258e6c96532ca412482331ec129362c485b0932329344c84b299eb208dc7e04b27864e2c9a4e9d09104963a2216dc2db13a525365ab894d13fd2c8674682351ef50b6e17282da81fb03f459082e513e92c2e5948b0aa3973c5422d8ef6a34b39c411a8f5ca3231b9c1ad517b9cea188473c4b2996520b94a3c50f98dce16fa407c80f1d7d2c7e58f82d9144943be7d38ffb0c423ffa86cc3330636294a2dec6e70b7943561e78418a04b1b9c2de87eb23f9403698e91cd14253e1604594149ee7473ca3091a09e9f0dcc1b883b6949b07240e289ce93a7293416c89d2964303f45904b0b961621523aec54f28211d3e3a78ca68ea70d0c30082d705021f3c3a9875d1e4b329c182c19506093c8662492c09e17203470441e7806a079a70bc4cf24051c1e24d87068e9f4e4c3a74e0da37e14aa6fac39309253786191832514c136b604e809b15e1358e2f286dd03960b849a88d5d98924c5a6a6c2a71e212d6e1398af684df35745a2826f15f12d3e76a829b20192c2607a8448960346448954ae38342140a4c7c1d1225525de571898f12ed2b8e571827304de2d3a571cae304f62c024d9c975131a09c44d4498f931e09c44d94997932e35345ad826f1611353687c91a4932f270487c89969a0f45640d182cc97e71b2436791e685b7272416d89c6965351e416d883a9617239c16c88ba960f0bcc1054b0582aa4f82581c1d523f52bfe1658201059d0d5e372835695db0a5c81249eda02a0a748434979821603da4b8c97913da126c4b84aeb89020ee2574c54f073d2b9e2e7828e9317262c81d4ae581521062543c6e525c52a16052804894bb3c942dd85b921dd08ae2c4822a819f068c0674a558bce179450c49ed944a27fc13889ec948b311c4004a3fa87250b2515c319065e0cc452a49e98346517a4dec5431e9d26464ff81c114b51c1e08c870692e325c457f498b8b7241124c3c3311c2d25fe0e2832f28de4a1c0b341338dae1b2436a86c1026525e65da8b5704e22c1a4b8cba504e22d324afc6d70daa01c603980710379201e01380968007000c00280b48fef162411347ad85024b1a099c55503fd02e609980b90d82201c8bc90528f5304144e7416b83424a62099c16b04d204cc3d48b550e4a201a3d4c95f02d609a409988070d821ea43d6944916a91eb65ae833b0fee2d6a3d4c1330f521eb45da47a98d821ea4a2488068f5301b4a2b81330f522a1407f897092d3049c95c82ce92bf4934403494d893a2d0a3fbc5f517ce042c2f28eec8a0b0b74282416b900e02e409987f7148a1b04a24816a8fef04cc05c87f71616201c926816a8fef04cc05c8af9067e04cc05c8b090dba070440386c1099e250c08085e315d241ec3fb8b0309ae476a4a3c1a328b9250e1728946900f201c4a1826b04da25324a1c0b9100e250c13c89ee92ab28ac135827513d1201e05c813312e6201c4c24953a8da) (ReplayFast.packedGroup 6 0x300427994cd299e118c70183ef07c230fc6e28bf50f0e1df43c99373084a369c06083a517f5533ea668c0109e61e043db87950b8a108aa66c3f107da0f8c60084f3299a118c61a8dbd17ea1e1c3be879326e610946cf80c1074a2fc2a66cc0109e61e043d987b70df21dec3ca9373084a108c2dd8c1317ea03046c883a517c153260d5848ea9771bbc27e53b398fe11ac6f74c7b88c611c463d538f8b0614aa6d7c0c10849365e27987710f26108c2dd8c129a472fd43c2837c9a17119c239845b1a0b147c2c18db51b2236e49af8c6e99bf4dcc3bf84298f2a337c27985bb018610a21e6c4f309de01bc2be83cc978b13cc27784f1173a0e4c5b947db8b6a13cc21187930f321f6c3eb85650ac2179428385968f4313cc68584230f261e1a3cbd3731b3510de27784368f0313c49c745c58b76341221bc46309a50efe1c08437077e17143c083e71ae51e062968bc51b05171621b83bf09e636242e287810f2236bc21147818ef6342c1f48d728b8b0efc6c4824b183d14e61568c66886f0efc21b8d830a5a36241218cde886f0efc6008d7f09e613c421b8d7b0c3e118c24f87b70f2a1e0221bcd7f09e613bc27885391aee171422b84370f3e1e4c3c0c4230b76337a29ccd7f0f2e33dc28884f309e214e49b98d6f0902313c22145398a2214e46c483eb183e13bc3c087c509a605843d08c6699ef35cc5e2cbc519bd31169b98d6e978b13cc27785bb08461e443cc877b0fae0f142838bd88f2f14446bf84710f2e319a3d0c5110f2f4d7c6b7854126e61be43e88bd919bd14e627985b50f42108c6bb87910f2e1be43e29373188a35bc238846318ce4d7c6bd43bf98022f1429c83be99d713cc27883f5189f0f3c5af43bf89e613bc1be876f0ee21be43bd879326e6108c67585bb077e0f1c032806f19ca1bf46138cf719f61444287935f0902110c9038229055a313a675cceb281e16ec6724ceb984e33ac6cb8d23281e1bf42dd8cf69b2f503c2dd8cfa99d7503c2dd8cea9a471204288850d0886467c00783cf073d33f62408442997f1be43b7837c98a7135c5c24c2789e2119c30f837b2766127a29ccbc50ab614e4613940f0b760fcc6094c2786fa52ec3b780c30ef62fd41f38cea97eb13cc27794c8978b30042888c5317ea14b41be876f19fa1dec6138bfb1a161bf45f08be9096e46cc1568bc4984f1dc43c984f31b2e109406080b70ede1dec68586fd0a2208dc1568cbf185a309c6034cbf997e0fa46374cbfa99601dc03a8cbe984f348c61354cb82fe4abaa5fcc2d180e308c9af8c3099fb1dd43e28cfd17f62fc42368c4499fb1dbc37c851109e613c437e8cfd08ce11b42398def1bbe31fc9af94bf1b3d33f63ba87c51b2e3114a5b80c519f9365ea5d8ccd818a34125facbf5199a37fc23694b7018a3402666c6fd1bc6144461d91b3190611cc6c64c3b89e613bc25b8dc106fa1dbc3bd8d0b078e382c03483f31875314e6008ccd0b26314c29c4d8d89e613bc2788b6117062e2c1c984a10769314e666851109e613c4a65802d007a36341bd876f0eea1be43bd879d0f8a0e3468594c1188a365c6c88d9f1a46314a6c6d4cb007a00b427984f108b60df43b786f9071a36346cb54cba996314c010856f00c531162778c4498a73334a0785b9055a314a666c6fd06fa1dbc3bd86f9299a14b46f394cf199a0ab46434ccd8a2a144c27984ef004203ac00e8065078e371403b807f187e08d466654cf89e613c4016803d071a369aa66c37d0ede1be427984f1055a320ca66802d007a0e346d154cd8dfa378c010837d0eea1f143b7877b09de53346ff846d09a6056c88e54cd8a2a144c28884f309de008407591b3003a12dc03283c71b81532e05b94baa98313bc27885c5086d52de2798773884a1dcc1bd54b5819a302a70ac0c319bd1e8627784f10b8a115c70a87a1086d3856277868108ae1342708c0770039372e03a801c9b5f16e466f46fd89de13c422d85c50dfa0dea6c6c2ad26ba31aa622c68109a11bf637e8436980352dc6c684f309de30043c8877b1b5e311470894c91b9538461f1824b1c2936be1f88e151a160f946e54d0b89e613bc2bb83c4980330046858e108f37013c386879a980336bc60084f329821dfc3ca94b5084953066d78c01296e363427984f1298136bea5b8d8d299653343c886f9296e36349b983a51b5d4dce27984f126e55336a5b8d8d1a16532e1d88e10a99301a41e354c782c2134aa60c3a32981342e27984230b76342aa62c0eb003938361b883811c19530e2508b68a98336bca5fc033071952f63ca87d4a97713cca5cc37d0ee61092a5bcd0b09e60df4a0787710f2609e4212540f89e6503aa5ac0c51a1552ce376835ea96315dc1e5544b8746512aa57c5ed0bde169aa56c34d0c161b6287dd0fb03fd52ae3088490a953174c14654a7a94e24342f3893ca94f17a42f28908a94b17542e886d8a947190c94a540fa81e0df2a50c42b0ee71e543b9549f8b96172436c4d5d83961b946ae835aa93b070c19f808502d91a2632f84c90d11526e19a83589a6f0c4c07b86750cde110a69acd371a6a06f2a4cc6070c0a14aaa4bc5a1084216fa8fbc1cb23ed52562ff849b0c59524e30494918726523e408948d836610728fbd1f70191522e13d9190980704642ff86e506b61d9438c87ab0fe6300c996845f0c55))))) (q (q (q (ReplayFast.packedGroup 6 0x13c40778c0718262fcc5d14c138c5a03bc27884ef180e26be60087230dde2e842f18b828e4745c427884ef16964cdc4c789af14f20cdc60987230ec634e413d8b9e982713bc2788a1b0332064c70b8b82980f18b407783cd180213cc277899d07262d8460385e916f1301e31680ef17e71bac27184fc933b45c427984ef17e6068c0d281d1092246e4367841d16c22cec5bb8a0914ce040424e899c97e751b489586bf0d821bac248948d16d313cc27784d116c11ece2338d8281df18b41df84ef09e62dcc5e284f1173a246c1bb8cd70f6603bc88d844907060edc8798acc8f6752ac40886cf0c1a105c3cac3d10a5518b660084ef09e21ecc5b4862d0f2a2e725e7cbcf1aee11cc63a4bcf88b62fca496c41708321b3c37ec1b3092518b631683cd18022f3c49686fd082e106436481ad098924b65e7862d180e105c3168bcf180e2f8426e892c980f2da41e68c01074e0e846c1846d187637fa496cbcf16d21ecc1df8c0109e224b45fdc5e9175124b61bb843b094a169c49685e312612fd626e8be097e7117c6334be1882e106436492ac97b712f425f86c925752f5e0ac9244979f1ecc5b48c0109e213cc5b584a50bce2df25e0c4dd09792da63d9862d077e2da427984ef16c624045c5890507261e1c5f9843b0b4d2da63d984f117091f6e5b28b708f67129c2508c0109de13c43d98ba10bce10923d9c4a10c5a30043ed8b6509e613c43d947db8dd61f6a268c4f309de13423edc4d915c650623c3c4170e7612041ce81ad0cda1312338cbf3082d19b633686710a5518b627984f10c5a0f3c3ed8b6b0f0e129c5b747878f0e0f345e08dff0c5a0f3c27887db09e62dac99e8b39092a30045b48b5e978318b41e784f10fb613cc3c38b6b267a2ce424a83cd18022f045b783ad16be281c3db899c978313c427984a716d52da627884f308e2281c4cec2e508ed1f6e3ed862d079e13cc25084a516f91f6e31683cf180213cc25085e716c51ede23984711afd18b63c3862d09421eda23bc6b90326066c35884768f6f13bc3db8b8a8f870fac06947b789de1edc5d885e718011ee6054841c8f6f1e1c252862d89e213bc5ce933d169612541e68c010f6e2e8421284ef09e22e7435c819b0d62178c5d184e7143629e408082e5226218b23dbc4ef09e2129c5ce4787980213bc27887870f6e2e742718b831746178c2538ba08f6f13cc27884d7079e2daa3d9cb5f16de178c5b846fd87420e9c6c186fd1bc51e5e35c819303361ac489947878f0e300427784a117161e5625285e717611e46168878b85ba44ec58e4787980213cc26b84dd079e2d8c3c2c5e916fd1e060048019021115260028c4a8a731524306852a89a32ddc2f18b78886f1dfc214c79508450f3660087db18021e5c1e68d89184e37dc214846d08e6116c7018c871bce10dc240878b1b4d10de0758445096e2f2c1fc44299b12309c6fb84f106f61dbc37c879d26e653046d38de7090210946298cea884b13bc2788b82879b1e5c2128429079a0fac67b43cd87d60fcc24a8c01077e13bc21b837b0ede1dd437c879d0f8a4dcca6083cd1b7a134433c859d055a34121e6c4f3180210dc1bd87750f8a1dbc3bd83bf09de0f141e6857516d21674662867909a110de236847308b636f463f8ddf197e4dcc6cf935f0a3e2da4662837d0f0a0f32212c4290f2e10941fb85390f021e1c21b878b997e4dca3c3cc0108b61e1c24a83850902300422d878708e60efc3c58d23180e52fc075851f088a13742ce478b980211cc1df8d0b18de167407584dd08891e1e6168d231b6914e63cb8425085214e43c0cc1f1ae62fd43c3877d0f2633345eb83a9188914e6212842906f61dbc37c9373086e365c1bd87710f261dbc3bd83a9299910de6118d231b2110962148797180213cc212843706f61dbc3b886f90f264dcc21185bb19ca13cc1bd87710f26108c2dd8c1309e60dec3b88793084616eca5b80c107522f3a21bcc010f2e10a4212855b09e613c460f8cdf1ade0ea45eb8ccd0f221e74a608d770902313c6c6442587ce10dc6bf84571aee11c463380eb183e13cc2788e15084a1e4437c93731ade12049af84450a320f3c1d4899d16d607540688041073d10de236837d0ede1dc437c879326e630d41d48d9e88531e5c60084370a720f9c21487811af611b46f74781984e118c6bf453987ee2f046138c1f1ae62fd43c587870f721df43c9878126e6333423584511ade2f5c6338d770042447426f84e5178910de1f983eb0f66309c6bf8463086e009429c47b38ab613cc2778d7b1b7237bc2368d8d06f6481c3b7877b078e0f34032811b198510de2798c270f0235cc6bf87b30f6e1dec3ca87c3079a109421b8cb9016e056c89644298f2e10a46bd8c31296e030c67d44298f2e30046138781183e10a43db4bc19af630c46918db88f2f30fc5fd83f107c62f046188db917ea1e1c3be8793199a2fb41d2879697832f6c3c886f90ef62f845fa8bc097c30ebc2788daf17c12f6e1d78dc50f0e1df45e08ccd07424dcc5ed4bc1875e13c45e093630742308a6e2c3af1b8930d661a8ccd17e137166e294cd999a2fd45f04dc589e62f0421280c5182536be9b183a11b2133362798dae96d313cc27784f10af24f74903912316d212845b94bfb987e37dc27983af17f60e846d393730efe1e546668424987f) (ReplayFast.packedGroup 6 0xf3619b843a871b0e340d281b308260f3424f84ef176218b630484a510210f36358819b032613bc35c80ef082618b41c9877d01de1ae4277819303361ac451183cd0c3250ac704477d8bba14dc29783b5077212540258a2305c64e62316c38d034a127e250912a890f0d6c6248628882b1b1c24384d08827104c1e792a088270e340d986cf082a124425286cf071a06cc20a8493087a03bc2e6837708262f8405880ad035a3554699849f0be2007429b852f07f2007c1dc438d871a0e4c86a4623963e2d5224fc5150a4e17c221dc4cf2562385a1c6d205093e0e3424a80ef0bba1ae4277819303361ac41ba84a1094a0e4c21d891b1762288c20e8b090b4e14dc29783b900961e449cc449f871a03bc35c84ef0326066c35885cd08771284252839314462ec470483cd963a0b7486d438d81de0e3495183cd0b9a0f761c988fc879b1b3c1c99248878b0dd43ca43bf86ea14cc9c7438d95321b241c681ab079e4a6420c438d8d9e2042077c62d01de0e34a1883c5071a03bc31683cd077e300427986bf0d7a50e424f8623193a13fc0d081a3098613048df849108760e6c3be8bcf07ba0e8c3c087a08efb23b4609462381de135c1c645398d821afca48439d8a3214741ce899c878b0e3407784f309e20f1429c86ef16ca2dba29cc62d071a50c407743c5871a03bc3168c0109e613c41e285390bc6188c27e912b09b2069454c8b708c47300429c85e3071a03bc27984f10dd61f6a29cc4f309e22d7c24fc38d16ca03ba1e2c38d01de18b43609430871b18b41e68c0109e20e341e2849f0f6614e41c986230bce2e9a311c39309e215c45624539871a300431680ef078a127c5e784f1082e106436781b310222fd45fd449f871a13c429c849f071a18b4278877c893f0e34077862d077e13c41bb8623071a13c429c43c5871a03bc31683bf09e20f1424f853906e213c4311cb85087624044ce449f89e218b41c683cd078a300424f862307461df647e8b848c4713c41dd853987262e1224fc4f309e20e941d893011be6368c6f194c10f3e1df43da838b20be127c29d8ca50c4648a41008d3c878b18b41e68c01078a14e41d88c22878b30041df862d01de0e341e783c5079a1e143d083a3082e106436781b3015a02c4408838d06e203bc1df84f11222169c220838300391e866f9846b19051e161e7837109e200a4075878517c20e4c1cb8911003a19b4961478581d600a426f810e8a73300431680ef071a0f3c1e684f117b60fbc29c87a108a2378c3c28be88f430e3431683cd09e237cc5f687858746512c06088fd136114e6616845118610f161c680ef072a16ac1e78416871b1e8460387850f420e8c27983bf079a18b407784f116d623d447b87b70a722d8c60084ef0cda30d421d852b0aea0f146cd8bed071a36e21e2c4f301de30043db8b6308c60f144d78bf0878b13cc1df83cd0c5a03bc2788b6b11ea23dc3c2853916c63004231866d186a10ec29585750f420e8c2778c3b1b7a367c1c6c033071a1dfc3c483c4987703bc60089af89e613744d78b7e8f4313cc1e6862d01de1e1429c8b63180237cc6e084631bfe0fb426e8e0b16fe16543d04c35898a06ac24683a3184737cc2288de28a7313cc29c8b62983f054c00e45398f0a1edc27988f711ea13c45b580ef0c5a0f341df8c010a7237cc1dd845107360e641ee8de28a730efc27988f711ea13c45b580ef0a7210ec6038c1387aa14aa603c4f30ad62aca29cc3bf01de1e141d184f311ee23d42788b6b0c5a122c1ea853887bb10f421d84b70a560f7400e802918f64eca3c2c4f301de18b46008b630f0a2f3e5e7846708c611446bf84b71aed2f3e6bd845b08da376c25b8dee935f13cc2f48b628f0b13cc6008b630f0a13c42798b6b01de26bc47a88f70c5a1edc1db83bd0a960efc21d8c070a552f16559857116f926be2798c01077e18b407787b7077a0edc2a584f116d62d8c47a88f70cda12f426281ab091e18245be85e3183e2dfa3dbcc01077e0f3431680ef178a13cc47b88f509e22dac2768b630f660eac4d787b7091a122c5e781ab034606d40908539098a0f7489f47b38f6637ca3dbc4f30f6e017c55947b798020efc07784f316c60f343168bc5076a26bc2788b6b195e2c5421d88f711ea304c0d5911b1416308c3db84c307ba14ac2b38b7d184f0b7423b49af89e623dc47a86690cda2dfc2b389ae984713c42798b6b16c6304c60083cd0c5a03bc5e283b5195e10f460f8b7f0bc62df42b385712746137c2798a0b16c618b460084f114d204240808ea918ce31ac65f905e983f13740774c1398020efc1e6862d01de2f141da84f109e62dac47b88f5092246e429c8b7d0bc62dfc603c3d509ba16641fa4bc589e60ec40118df316c6118c23584511bfe320c6f184df223926be2f18b7c933b169c20b841d07b606cca55852a89a306b420884c481df18b427984ef09e203bc2688b9d16e62f1447ec48d091606cc367841c89a318b427784f1180e13444d78ba289a3301c077862d079a300447e899d16d20e4c2684b69a8da1824a3248fd91fa18b4077848f034651b42458c0718020e4c5b448fd8c5a13cc27786bf0d9e44ac0d288fd0e762d8247ec62d01de1afc89581a3091a0dcc30886090c1a301c1df8c0109de2da447e8794980f18b45f94477893a11da077c62d09de)) (q (ReplayFast.packedGroup 6 0x13cc5b18b7d09e22dac2ee86b90326066c35883c705a20f6c58a92e522750e2e2ee85cf14160e2c1e3441589ba17d21acc157183d06d600f8e1080cb0e34279819114d213c45b580ef0bba1ae40c9819b0d6201942e685c91c12122c5b18b15141612945be82dd078d01961c68191073a03bc0da835909e613c45b58b63195e2c5453485dd0d72064c0cd86b1141601941ed8b7d078f040424e896080cb13cc2788b6b195e2c5450583db14d223d42778b730c1246e40908b630202478c6358c5d0c860eec641802326e628fc3bf806507ae1e241e38c6e87b70b4416e82d9082a2df459e86090de2195a1acc4f109e60d645b541b5871a13cc1ce84f116d603bc1ac839d071a13cc2778b7311ee23d40c88a69076a0f6c33683b7009613c45b58caf162a156c0778a0b082a06d43048b7d0f2e12745b141b589e6282c2ad8a6909e22dac2768491034606cc0da8b63020211dc5be8643226a50b462e441585ba2f121edc4f309e22dac6578b150ab6159c5058b7d16c60404613438b85a20b7489d8b1483230e3427984ef16e6137c077838d09e613bc5b984f116d60e740c888f511ee1e5469f852b0c220e0c1cc947f0f2a0d6625285f683230e2c077838d09e613bc5b9839d11ee23d42788b6b09da0ff40c88b2d0cea0d2c3ca8d3f0a5618442fc869b0db23ab46ca419189e213cc1c68b6b11ea03bc2778b730f2a0e7447b8d3f0a5618442c9814f0d6e13b40c39345034e073c4d08b3d06b22dfc34d86690db22dec756819115e10d6607785dd0d6e064c358831f0d16306c40480c30ed60d621c5c38d0716164c1fa823704920f6c8c98cb487b713c42798b6b11ee23d40468095223613bc5b98d3f09da19d49a1843d16c60f6c6af8d4908de318a1edc34b012a0234a2f91d724624c2a1c5c0ef071a13cc2778b730f2a0e7447b88f51a7e14ac1c583eb09c217e21c5c38d1b1214ec27884f316d60df41cc876f1b4e1be41c5439d81de14dc299852f073a382c6c485c5281d0e76077852f0f020e342798b7a871b10941c68539082a0e741ed838d0d7a03bc2ee86b70332064c35884f10ce24afc690869d14f617c45d48b850de22d341e68a1c8ce310941ce838d01de14dc299852f077a1b0435e83cf1a421cec1fc80a9015a02ea212c39d071a03bc31e92bf0d3a17d220acb65073b0e341ce86f3082a109433884a10fb519c61c6839d0de6105421285390fb518ae584913689a3074c1ae439d871a109420a84ef09e22e7416886c10d7e0e4c1ce8a2316121e2a20ac4250c320f6c1c686c101de177435c84ef0326066c35884f1082a2e741c98539083a125451180a90c564e644db877d0ff203142f8876b06b61bb45a84415884a13c41c684ef082a2e7c3798b4b090e03bc26885330a5e1eca268c38d0dd6109430c83db0be203ba243c0ef0bba1ae40c986b10b6a16e42434425871a109427784f1173a1bbc5d04425882a0e3436080ef09de2ec431e9492882b0e3425085388827075427f43db871a1b0435f80ef0bba173c2e683db082a1bbc37586f3084a125420986b909de064c35884f117462d2c5d086710fb6344a212c38d082a1bcc37586ef07b61094268467189de13c419b831f14f2441459944d189e213bc5cf8ba116962e8c07785dd0d721ac450d87db09a2156c31487f90ed64c3a268c4f109de134424e8b8289a303bc2ee86b903261ac46f9862b0b763132212c38d01de173436086bf082510561ed80ef0b9a0e3436086bf09de13c45ce841387260e721edc0ef0b9a0e3436086bd079e105c268873a873b1bf420e438d81de10941ce85cd071a0e4c496438d88260e3427783cf17150e762128413071a1ed41ed839d120210542d383cf0f0d1056209838d0f421ed45c883cf01de14cc29b84c70bba1adc0cc819309be13741fc8a71172a020c19e8784873b1094077839d0a6e14bc948439d884a1ed41ed8413071a13b4480839c87b70ddc1ba83730ce10e762d3839d133a19b429583db0e7606e420a86d88f6b104c1c684ef17151e86277838d08262e2c212879f879e0e4c5f0472385d24542212c41309e20e345c244138826128489581a3034a4802209c38d16ca10921c6c38d0e461e84273879f0f421c8c271838d08261c8c3d087b50f6d1f6e27784f116960b9450d47b7a67a13bc0cd86b109e22d945a5944514351ed627784f1092a127427e84d914351ece2e28e0a8f4303bc6f484128f3f13bc2788b6514f11e562e585cd193d1e1695b918a8e47104c30c80ef0bea13bc278838d173a03bc26e84ef09e22e7433483cf284617345ed449f82b219d4189441388260e342788a1d071a104c5fb84ef09e22e74077849f14f6040c3c28ba919f22f4c5df87228f0b13c4209838d01de2fdc24f8a7b09de2e743c28325166a1e4633a8d208f0b19e42788413071a03bc5fb849f14f613bc5ce87850bf2172c690478581de13c4299852f174a35a43c0c5b90b6a340224fc4f1093e2d341a4810102b6177435b819903261ac4085872308762ea2391c4f11222244c2778b9d09da19a4a5794ad0db22c6c31982d518b9127e080815b09e2244448984ef173a1adc276819903261ac424f8ba90cd252bc08582df177e317431986d888270e3427784f1082613f45b2872309c62e8a24fc5dd08770cf421d441389de13c42538b651741) (q (ReplayFast.packedGroup 6 0x145c1ef4a1d8c160b3a50dc609091d2846132806d28ad27ee2c289fa941f06941324a0986e60e64090848f087e14aa503c5cd077d280e8b88ad293fb044c4fe49fb8236089403c82649397328ca3b49af901a44ea4cfc49b0232450ca0e499da89e018a4b0cfef1fce119c7e24953814e09924a7c5850af1244611f8249048e39da09dc615027524067cc829b1d9123f647e829b1e523b2247ecf99048640d2476c3250502452c99592c69087150c9d04425884a46da385c70b0ac5204629b85f89013173425b84488ff30a7415482ad1d951fc63f8829b054e407a3f8ceed052e3b4a3edc1e904c91ed618e91fe8d9b13349fd42ab8a1e147c2fc42999ab20aac3da8c7905321b3468e47b79456378452742ab8f6a0aac63c47b586960d3496982971a390aae1558dfa8f6717342fc47a5896e4d623d0c7690f1e10842d0809d249e027421087690ece1c4c3f280c7292e020c2c983fa8f2f0144a4f479589f249b23c5c0a7207d1e1e5138787129e09d48c28a028f13174c1494787a88627923c2c10b26f91e0613d8421262d1df6093861522760b3c3b5c1e905f11d4e3d1810c8e9b4b9c189866f0bf10bee7ab8f8b05f63e6a3a1c02129891bf623284631d9116de3708141099a10e2182c09d0e85044e0898a170de2284c0eb82bb894e44aa0cac3d52845044e50981d7142a1b8c08989490dfa273499e921f098e135c50c8a110b2a0c120b6c66b230d044e4ed816d03a6044c10a80a722421b048ac8ecf040245720b6d27b0dfa273419c89eb142a09b40b68a170bea29547e1418f8e9e44ba0b6d33313b5044e0e9811306ca49ec50b85f524f628642f2816d13d6074c50a859504da402c7b1858525d505b6089876d13b5044e089927b1431044e3a98a150dbe27cc0e986fd139a0d244218845067e16543a6826d13b627ac99980a7142e02e430082d70d72179413289fb03c216dc34988050ea20aec0c78195022605b458287a48ea71d4c3798a128e9b1d344ed47598de20d8a3a9c4c723b6284a3a6c6fd139a0cfc33c9333142e17d408ec5e51f85044e089811d141e06f237ec6fd142e1cde37891dc8e47143428c85f88dfb18648f68a19039e17d42f2833b142a3f0c13c826d129247a44f546b9864a063235bc6f10e451ac636486d50d8232ac8ab469d85d2182c32b44b98972110a338d05b1dad18a65848e088b8b1b3ca0882cc8b5b0724601453b87ee51e41fe44ed84ca2a32270c5170a1e15ca243c40104a911de28d85130ae510ee28e85150ae5099e0ee8266884b44dc58943db995e4c8c83143cd869a047ca0082318c160b2a0f2c73703c908be117834b0462464c9b783f8846308bc6c38cdd046232da117ccdd1a8e32541178cb6878f0f1c78e90b708ba438a1e3cef908d2114c85843038392072c4a54163a8ba39240b18e68856f4a941fa4255a3ce0df20cdcd61047e33fa0c6c2d70502198436e85e5078e1ffc345818d0eb208dc181418d8bca198436e828105ae0f1c3ff868b0d1a131c30087f10c524b0424a8255031a1f1c15886190ea20adca138ca703361d4c2d983cd144a07842ad87a7160d0f3656987a713ad063616b828103190f1e3a687551e490e762648144871b4b9c0a691951a3606121c5c1a322b10666304848a8327254c09a4191869e16b436c40ef83a64bba032c4f301de0e34277819100ca13c4a6140ef83221254032838d01de177435c84f30326066c35884f109ae4cf425084a716be2ce45b78a0705ca0f1c4b08a6501f207440a7818483230194077838b0332135c1ce853709fe13f40d086ef26e206420ccc0ef00ca0e3435b84f309de06640c986b107b62d848b88b3b0bba138c27283cd16f10e2e0329171071a03bc2ee86b709e613bc0cc81930d620e2c59d83db084a2de45b084e5079b299c1e68a08884b138c03243db89e60e34277806522e22cec07785dd0d6e064c35884ff193a13f40ea8a0914ce1bbc375899f16ee2dd45bc827b05ca0cdc1ed835a87170194077838b0a261454299852f087611dc0d081a3090e13f40c886bf0d7a130c212843d09220ff41de839b0369121e26b806488ef11dc032443b80ca10ec23bc4d709fd10ee077838b0a5e0e34279806508760ef4025917114ae13c453285dd0d72064c0cd86b10342272c23b913716d20b6c5359399093a298a23bc4f100ca10ec1c684f314ca10f426b80ef071614bc03283b5077a00f429985150a2613f435e84c3036a0ff2212c065073a45c41c680ef0bba1adc279819903261ac42788b3916e2281c1e68b5e87b7121c9e2438b80ca10ec1ce9171071a03bc35b84f30332064c35884f107160f6c59c842514c910ee26d8c9c884b2dc45af85dd079a281a1edc0ef0b9217342e58065091e06aca34438b80ca0e2c1cec6eb09b213f21c5c0ef00ca17c437794308323130435e84fc822313640884065871a03bc279839d032201941c583a7141613cc53483db0ae22aca1c5c4f109e60e345b5838b094a18240c88a6901de177435b819903261ac45b1842529062dfc21d8a0a884b13cc1c68b6309e22dac1c5860900ca0e640c88a69073a23dc47a80ef0bba1adc276819903261ac42958a0b0202042c5df8c8308762dfc8bb857f16f616d4643438b89e213cc1c68b6b032229a41ce80ef0d72064c0cd86b116fa2d8c1c585f687b7) (ReplayFast.packedGroup 6 0xe9401e837313f2007453191f51cca03344af421f843e16a48fa49f9932a0ea4122899d014e270421291b7007a155c8ba807327820d3c1d29313019a4364588858f07f1270612287fb075200f451592c904ca1b3c57485a900da28224cec995007a267400f8062933b0ea41d589951ba645c44cbcda90b762b4a4cac3ab074a01cc100940b047e090ca0242458756502c122427184da2a348b88a8a848b01cc1228a2b000e0ea401e8271132a018c5699171289e0bda4cac787075245c4030920a92ef040c137478780c225ca138c073048a28ac16883a9070a012c311827100c20b9c1758977132e25544cf81c9038e2652138c3a900e60914515862305a200f41c2804b13c62b1c1e38271133e2b62311c13b09db03d489b43c78392280c5554271800e0ba44ce8270848b080499140739382091403089730756091410581e900e613b48284073848a0eac10581e900e627044f88e7d078e188c009824500c227041d483e90176327466943c78c46004c12283ab041607a41e3806100e60e941fc83f5017613946404623848a017c03987fb074a00f41b9801d23ae02e459c4245875209141c98623084a2c4c89d80f5264601cc4e087fb007a0dcc4068dd300ba007410e80b923e9188e122807313820eac1d4803d1456418c003806313f22dd48288ad91636295a122c07313821fec1d583a9007a0dcc1228a2b0416001c0098623248e154c1cf92c91519188e4fc8b7520a24b42122d1b70c46448c12293228c4701cc4e083ab0752188c3c38a5d16764ec456c4787a36e188c991918900fe2c4c01e80730ff60eac1d4837325a24144599801d22320a8c78680e905964e4c03186bf266d188e03983ab048a07a41e384ed20a2188c3c38a1f092e28523c3c49b093a2e1a311ca010f0d13b603989c113e10f1e03989c1075227c459d424580c201cc4e083a9132e25544bb849b05c62cea039c073048a01844e0898c848b188c54c83ab07520e9432a807300be0184a0584ed03c201449bc848913821fec01e837312e607a4651801d017649fc5a886e9078e0e4c0908b6f087a2d7c1fa817d037a09644fb824496bf0aac1ef43c7a36e483c9f483c696a319540f0805126f2122432b949f0c1246dc9078443078f090c1e34b4b8dde263a311ce7d07560ea4a0584ed13822d2c3778622969719540f0805109124634a5689f68c4727041d5807300c2502c276897303d2188a54cc07300be0eac1d484ed091246343fd803d06e6042c086927f002603ac07480e516de08c48db937701661cec8c4858f062608a2039c9c1169613b4589932307560ea432a81e100a2122401e8063014e47d403981cd079a2a62039c4ed26460eac1d48489007a018c053865503c201448c68b13295a1bbc03944ed8756082c1d48489138213b41d589c1041628ac003803d00c6029c546407380e61fee0ed8019145501ce1d483ab091201cc3fd8b5116be0ea41d5848900e627042764b7594ba4e5459d4b6f8242286a5afc3ab075212244e0837326462c4c890858f1ba608a402e8dc7223208c25a8c3a90756122403987fb13822d7c5a84b618cae1ba42fc4b5f8aae13b25a8c3a90756122439d89c109da00f41cf83a906e62c4c212913b01ea00745a5c05d1ba51fee1d28373000a004c515855726461fec59ccca327d6448259ac5cd0891122636786c10cad01ce1d583a90caa082c0f080510aae4de44e0806103b24e948c683a506e6122403986e900ee195c1ec86cf0c16182420d937689130eac1058557274a0ea48c6865506e62cd428782ab0dd2195c305860926ee47e48db40778bda17bc295407380262ce403b807100e60fd427584c509124e7259cc3fd07f20f5c2754b358756082c2ab93a500c2017c1d483a5007a0dcc00e8b350a565264a418a4516724ddc9078b4a966b0dcc01e805f07564e9400e83a90caa082c4e08061074a17bc59a8b38969713ac05d83fc96730dcc8db86092236123c21e84eb19352cd68c6837307262cd41fa912309d64ddc0a99119098a111c1184b358caa078402881d9081e10441e783cd09d64ddc1fe912d224127064e089ef8de20d7a4e0cb39166a0ea48b883ab281627bc5a589c093df27bc4dd4b4b96720ea48b883ab176a27be10589ef19022cea4f7cb2303d209ac17189ee9677090c82e4b39966a00f459c8a2b000e018a59cc3a907562c4c59c869d8de21a7259ccb351672007c59989e3276a39f2599c02107562ccc8284b39807a018a59ac3a922e20d241b9805d00c2074c8de86bf0d821b0c3788b3503b64c8c58980a723b247d4651940d14a92cd603083ab075228ac58e8a5d20a24e4c090848f01d62cce1518f0c963b01845694b1b893a2afa500cbab09322e5a4fbc9f705aa0b4c5004b15a53e2c5477084671dd92c56234846b20e92c461c9913707fa0fe425b93de95e34c4c54cca5501a929e627583fc93ef27dc16f8b1094d73bec2318ef694cf089c111858d0625295e03089e29457090c5158a670b76295c1be87710bd6090411685610a86396c52a8f2c94cf28ac52b83ab04863d4c2a18df90ac209049fc8a551c9929962a98609073d298e52a93ea94af0e94121822d1efe29541208e9294ab077401e8373003e372a515c3ab1b520eac01e8373003e295400e81dd1455295603a8a2b848608b47c44a23873e)))) (q (q (ReplayFast.packedGroup 6 0xdc41ba83f88d9b0cfc3664169809a031c3d384e3111602142638ba70a4a006c3b6828f0866070c47b88cd109e2414279809d068604fc3f1872d02d11f8e1b98377022e04643e0c8b51c12244a3d3d18510511a3e2ca868e8e531bc459c4529894e1e9a063c04d0a52031a389c92f0dc624aa313c6b9116917ee0e793268b83073c1b045298a5247b42e081cf0a4a006c00885130a42146c005859d0bf607f41b285f106ba4c6431345fb802e4cbc0d681cf0036002c59d45298e260b442ee91ed0b822e7c00d80170a420dc4005837306ee529c37882e90bf604342948229265e09840d986cf092620749be88c711fe22c448688ed11f51c4e8f681cf22b21bc4a5345c1839e47b499885c1294e149428991ed039e4cc42f8876d0036002c1478627821a23f22e0d1ed0a2614842ce447f90be382443544338dda516c8d0438790e2133c48240c98f821ca406443678c1250e20f2c37306ee18042ff88ad1c12236a063c01706e2002c1ba809707ed013641180c70099032670b883e818f09e4472404d90460324470804b11062e9c46b88e50b42108404e825106ce0dc41b98bb51e9e0ee424a84a70942156c41f88e711b2236c02686e3023217fc2e087e30fd21eac3f987130f1e11fc99694950c4e031c90d838708662c2c22d806903ca07a47a440c991ca032437186df11c2239c47585bf894e2fca064cba711ae23942d0882308420274292851306e20dcc2df88eb11c22ed406487130fd217042ad83b5094e239c2f888d90bc63fba2dfc82311ca2e9c46b85a1084202741b8837511c22ed427180c90e261fa45bb85be977f18242519438976b071c41f4bb186ea0ddc3348bc0974f16bc5d34bab9182197c5eb88dc974f0dcc1ba80b3083d2e8e0d581a303092e8687090b508b643b25cfc14f25992e761b983750b3e168420f88ee97070dcc1bb811702322d42356c0b30d592de688291dc96ef164c1fa4b7586e20dd41fb4b519162382447d4b3b821a061259cc2e906bd2cce174860b0596068c1b24b1d8baa110a58dc5e3093a519a588cb1325912bc677582ad213d2a6615487f0951f1a7c34c86d894af0f9c39d499f8a6627424b4c1d306c9202ea52844884e30754a36407380e62a34039880b026349ec793407384e2202c374813100e60ea41d5803d06e64b24532837f290614cc34a896924f60d8c03181a5035200240c889d092d301cc1d483ab04e200f409892c91ba6029c52b8264901704c44b4880b133e374a52ec2df151d295e36786c10afe1224574864f0a66087c177499f80e6029c5084969951a202e138813100e60ea41d583490de225a44cf880a94570dcc1cc939b1435202e793874f1422202c8b4499f933e01ca4b4c07312d2267e3a793d692d300f403981d304e21bc44b48a2b06920f1c4cf4a2b8d9e154c1cf80a9244d267e039827107521bc41d589950c9d25a6039827106920ea437883ab09f2202e304864f0a6616741e3c57f0b021b62138c27114560f1c1d4917116390f1e1388aab04e22b641d48a2b13c60f1c56d80730b262c7440581d5098e13fa1e3c3a9026228ac138805d12d2012c1e38a5715190f1e4f183c715b222341c2837303a61bb48de80d5276a0bd49a0899f0c462b1a515c271075228aa501c071251925a601e801f00c604c40658a99151a09c41d48a0284e304c452e896904e12a6605c826484e30ea41384a5d875229748b8919c94c7283c1b14a5d82624d1c52bcdd312d302e44a9421f873218544b44131807a087c031801f238e0ea41d581311457280c6e9413184f22504098810312f5287e29987b294030a94150909293f3096493e811a93a33ab429585852241270651d8101158126be72a810513a11fee14385da843f0dcc01e81db26f2155c8ba805d00c22c4c99180a7043e106e93f81cd037a03540449118843f042c10f807300c22c4c02e83a9075600f43fd841b0c1626763748656883700f41d583a900e60174030821f0ff64c8c589855722ea076c1b980b923ea106c00e811b02a2371c8d0441b96264c8c2ab821d00fe4b1420d89af08491fee589932303b60dcc4ce8655017247d43fd913b226e176407a801d043a0a424ced323132e2656299859c8ff747d42ab917503b60dcc8db841b258a01fc1f58dc7003a446467a8d36843f01cc0309323132e029c589803d0aae45d49bc81db07520eac1b9916724c60b1410f8013132a47d408d8151037a07343fd810b1a6d1fee01e855722ea01849319323014e4de410f807300260dcc1d583a903b62c4c1628997132a47d408d8151037a073406681d503a60e943fd49978afe16148fa47fb80260e4c5899137087a51e416281db141214cc3fd84eb07ed1fee1bf82f8843f018458982c52646017401e855722ea076c03983a907560dcc00e821f132a47d4651807f083647643fd49958d8202e4036945700ee193a3fdc3a900c22c4c89b9323007a155c053917526f247d457881d527e11efe1208e88848b05fc64e4073807a26543fd8e97003e018c3fd8e4d1d2e29544ca8245069e01cc1d480a7019a27040f0855724c61efc0de931302a2257e96284248ff72654122834f00e61fec1d5803d06e6267402e80a71382155c931895f0b5e4b1439d918900fe00740a894b51606265a4afc245133a029c4e0855700e62654931805d0ff6) (ReplayFast.packedGroup 6 0x24ca0a2c1e5065624cc43b81e506560e1c0a286e312750e1e1ba83770cb6198ca198924828b21dc1a181e5065624341c3847f06e60dd41bb814511f22e9c5b288a9127624b444d89250b461c4c48c414583ca0cac49d84f310ee0d0c0f2832b121a0e1c23f835706e60ddc2d087cf0f961c743af93f709ae24940a289191c1222f442b82dd08ee25121c3c37506ee131c26589250e2a24ca195c15b06ea0ddc19584c7070e133426788ff0e2b4b3425e81a10d7a140a195c715065621123a2c37306ea0ddc4828b65125a105c44d859f22010cae38a8601065621dc36e8661027e0d0c3a2889f174e00444778855109613cc3b088250e66029c5ce89068e8b2e0c0e0813f24be1d6c3938d85293a23bc0ce88248e2b0dc419588770bc6149428981e50be20ddc00d815b001604248dd41e597620792389c7bd02891aee17281c92915180643b837306ee18020f2c1e504f30dc41ba84e311760fda0f2c92b123a1c4c1a1887706e60ddc27786630f82241443f87cb0d761ebc3a288dd03ca22d47048913085e4cb442741e589de1c4c43f88770f821ccc3f08715120a0d5c0f2884f05ba045c4a241e5915a21c447b837106ea07941fa88290b2609e4a4b447d885e11f246ecba7033a228c4148217230518062ff860116a1236e3e9936090ef21dc49748d78802235a46ccf1108b63bc246bc37106e63c0422d8eee91830dcc1ba83771e063c242008efc90ef21dc8c2804c90ef2304271893d09ae248c32f8877098e24dc19b81c50b2a09dc92c48c186e20dd41fb93f71177005c00584e7249a025a45cc6ed237920660e081c7103111fe1b983770bfe11fa457ce5f115d22161ba83770e664d3c32f8884915f3d5c11a8e668f830dcc1bb85ff0c021f0244dc4f109de243a42ac2e527fd20ee04e809b107520761ba8377103914061b98377115e3824478447786e60ddc08c811708ed11fe3008476883f0dcc1bb85ff0c0211fa1b3c5a5199d0d5e24a837306ee215424681a306ae50e435f850106ce107a448c45321591e062d0878090ab0d5c24a85250a26148428d8855108e244c448933f122e127447d489190aa21ac290851b0a261494423835700360dc4005837711f6042408090f51dee217e2268ef290ab0d5c24a88552976224242ac85f108a125c42a485f8932217a449c341068e00444514885923a220e5eb88cc90ff16842d1883b91ee2e9c451435786ae22441ab889b112612544584357892a22e41b38357083e221443b441f925e213c24e890486af0dcc24a94390d9e0dd41bb848d036606ac36384c5107617f41b3887f1106213c389892f03820dcc1ba841f068a0b7448e88f7125624cc27781410b42197c955873301421d841ab88a290ff138c427887f120922e648988fb092a149428985210a36211c24e89171163513c44348ad89d221c243bc4e510ed226e24d84971089224e42a8499121122464828499109d221e1b88373076e0ed42b891b0910b1254a1c86bf110a139441a4885893a45944344883892a50e435f837306ee2a9c246435780220ccc1ab483b892a0dcc1bb83671c1220ec45d849d116121fe24a8367093a138c497487582824b62432c65f0dc21a3242fc49b1211212e13a8085087120fe6129236904706c436c472b852e0a6c00d800b0e551f3630582c88f4f0534187475785520a9c78f472b821a3ba2392c29d1ffd1c6e36386bd0ca5079e2a281e68e074854381837c8d6f3c7c22e90e488ef22f47048918809b013447041e59762005c1b884e9012614ea0cec37306ea2b92026c19d009a4934475419d802e002c0ce809711c2013427388ea833b013447588e109c62dd20b4c49528810326194819c809b238402688650cf2031e27293f6809b05a4008889b068e013447381e50dba032447080c708ee1f343ab925e88ef13bc27988dd16ca235a063c0c7038220fa063c16906ee0dd44608bd711ba050402688e70dba0794008889b068e032427787cf018e1cac23b88db28a2236223bc37306ee38244568117107d05a61ba83770cc22eaa064c01111360dcc1ba859f0b4a105c46b40c78022226c1b98375013602844118ae511ad01364708bbf11b6236406388dd009a513c41140c78dde135c57192cc809b05040e18d51067e0322008c0c7009a05a4008886511d60cf45d388d70a2614841b9837511ca16742ca907920fe10048424011a486006c00581070e4a461400880a704ca146c0fe8969174e11dc28985210b3a14942f980110a3607f449586b7125e0dcc1ba88f7126617948cd46b79e1a1c6c15382a3057a262a0b4c04d24f62384926804c818f1e2c026c04d018e05a435b884b09d2144c27287a70a4a14842ce892b0bf209e41b8837710be21d4486817f101d21d60e7827910be224c9988911294e3f0a42fc2790b2a4b6c48248598ff21fc2425c8590f4e21d442582d105da21dc41a86010dc6071c08b90db10d1212e8a388708d6f05a402686b710761db441b46b78d6e47b48c288708d6f1e9c29285130d6e18642f9884b0bca217c3b6833b1f8609e445c485f90fe1b740e3837306ee3824443878d1109212e45e876d11251ade35b876d10be22ec3f4c1cf26611ade42c88910d6e21fa0b4c1690fd11cb608b83450e5a4b6241ec6cf04c120764258bd710791fa60ad80170016025c28985210b3a)) (q (ReplayFast.packedGroup 6 0x1341b983771c12031c1ab8853122a072408c81e51e9e012c1969414837f06fc0f2c017094e24aa0dfc357018e1cac808852500360a441b983771c120d5c063905706ea2f5c490419d8c0611f2063c19d018e213c00b857106e20dcc25383b4833b031c41b4193810a085c72e410f8d921a9a063c2df05a2005c4f7804c8143182c1664017868606fc063887706ae241444987e3176224740508829038e20ec00b82e30325005e0ce8011021e06fc46680c7002e14840f28870833b06fc05088290686071c3f188770f82241437282e521b5064e2778192814306fc06383430fc6043c466887706ae466443880a10dca5112050c1bf018e2ec448e810f119a466443881410686241408081c1033a23dc27787e311260d5c008804d11461bb40e980a122b20b4495a4343837e213a195c5e704f30b846ae41938202064a0dfc279018f0d9c1958879018e0d0c0df85250a2617c400d83710016215c084810111b22302195c32b06cf0e741a188770bc60d9a1cec39d068621dc2f186dd018e13cc0df85250a2617c4087837306ea0ddc46688930f822f5c48e868921861ffc442840721950e761ba8371073a131c5bb439d868621dc2f181bf0a4a144c2f883570492100c1ce84a121b9100e1a188770bc61b7406384f3021e0d5c1ba8377119a224c3e08bd7123a197c34688050ffe1fcc442943f0b4a228c1708010818f031c0df85250a2617c41ab840321ba23dc1b9837506ee24b42544403818e0d0c43b85e31265031e1a18877073a031c202439d868606fc08788770036002c1ba837706ce178c46a891910ae2f5c06389250212473443c4367868606fc29285130be2006c1b8800b06ee42a486b845d08aa236486f84e502110d0e486837706ea043c4638bd711fe13bc1a18904837f06fc48281bf121a01941a1c0c710d20ddc1ba810f118e2f5c47f81410cbe21dc36e860106ae0dc41b98845170607041a188ef06ce227c008833705ca2a1c94293c886cf0d1c1b3434383822e0c1b98375174e106444f8099068e1d120dfc5250a2617c443b8343037e0e7420184c7095e107c22e847f09ae11dc200840509661b8c36e893a8967043c43b837306ea12cc479890f103a2b9440c878c8967149428985210a360dcc1ba842f123223c4435884715ca206419e907a88ef117400d800b06e611da23fc403073a043c1ba837708fd11de0848f00883f100c1ce810f06ea0ddc23f887708ee06fc1b984af0a4a144c2f88377218a0d0c200839d080610141bb801b0016042478c88770dba0dcc86284011bd6131c08784d70a02197c20f84b30f761ffc344837d0ee21e4c21185b91fed140643681011039107e36e806506e60dd40a0865f10ce20d420f886b082e4cb42cf938288ef0dcc25785250a2617c41bb90c5068610041ce810f10ee0dd446a887917ae24940a08476895f0e7443b85e310f20ddc1ba810f11aa2f5c4928141037e11cc22d801b001611dc08488c088ef21e4032837306ea101447c8919174e2b9420c88a9106202641a381c310ae11dc3d84403873a06fc29285130be2006c1b8800b06ee100c25784550212470a257c01b00160ddc874846f02123c62201c01b00160ddc236845b08e6042478a439da7ee529c27283430a4a144c2f8835706e60dd41bb839d21ca431420084a9125a23da1cec4df09ca06fc1a185250a2617c443b845d08060e742178500880713941b8837306ea10046d58f0102fe0fe42c9891d080612bc49980650dba1a243ff87c10e6506fe0df93f709be529c29285130be20dc41bb90b3037e4fdc1ba837321460e7421784e50a0323dc1b9837506ee24b4489439d89ca24720dfc3430a4a144c2f8887706e20dcc1ba8377073a140428286270bc621e40df84cb215a42842178401123224b447c462786e20ddc85e90b3095a21b426781be8a0b149428985f1021e21dc1b888d51192178c26490bc8a03149428985f1021e21dc1b8837306ea0ddc5eb8be111aa230c2f190a2873b149428985f110ee006c1b8800b06ee0e7485985e310f2042442b81011de50e76087837506ee0e7423fc88309d50e761b885250a2617c41ce837506e6428c08788770036002c26b84050a0210bc436810908fe2072280c3710a4a006c28985210a36002c4358109108e11fe0808efa880b0dcc1ba837708f224b428088f910ce1414420439d8686149428985f1021e21dc00d800b06e60dd41bb85e308be23545eb8925085e246449688f90212235a1a1c5250a2617c41b883750686529c85343438a4a144c2f8837506ee0e74a5390cf08aa0d0c26f85250a2617c41bb8375294e433c22a8343073a139429285130be20dd4a53839d06ee433c22a834308ba3c1c0bf8373218237241ab90d106e20fe42c9806510ee0dcc1ba8377095224b449986dd0f82247447b840513021a221cec01b00160dd41bb839d08b611cc0848f02873b149428985f10036002c1ba8377219e11740848f06870f0ecc069434386e20dd41bb90a5219a116c86941e5844e49d20a2c6c70d4d043e0f28343018e0e1c43b814510d2178c292851303ca17c400d837100160ddc087832523750d0e0a28871073a2e7c1a1439d89be0d0e1c388770c4e24141b983771c12226c43b83870dba19841a189130f8224741ce875f0f9621fc495438783ca051443c832b818e) (q (ReplayFast.packedGroup 6 0xf7a00ac26d002a005c8f6811c831b3ee422a8fb0823b063408e809903ba2084937418d823a077c0ee8017239e0264136881f04d6233c0c688bf165211fc7ac81cb0b260fc41f5821b04321e047d882551f6909b600a8093023a11fa134ccf52689094e054873a842f08cc72e411d802a005c8f6811c831b005c8f68014823b0cb40ef81dd002e473c19088be802b005400b924d023a0bf209ec50303460b3a08ec1df03ba005c8e782b4802b00540ef81dd002e473c04c8217119500560ef81dd002e473c09e8015023a22fa00ac1df03ba005c8e78099002a00241298097103e0c941358e5c827b005c09e927b01320634134826d11c506360ee818d064e3d62129d27b002d06360ef81dd002e473c15a809910e609b40ee8f58827b0054004809710de0c9c23f411d83be077400b91cf013209a42dc8f58802f094c09e80170652026408e8217031a218208ec5150a461674129801705fe0ca408e81dd1ef6090c2ca88cf10e6238c92e92f51a71094e17f82730132094c10b81dd05fe04744108f5884a71454291859d0132047400b88bf04d20774594413d8132047400b8253117e09a409e82ff1f7a1394465425385fe02640ee82171eee0acc1298f7a85670774121847c827b005c17f811d0132077409e886310c209a4937413d802e0bfc194811d013204f445f925f0eaa1ffc23b88e2827b0ca404c82691a721d843aa925f027a08dc04c8269065234e43b187ed05660bfc19484070bba1412159c09904d2077459482ff04a70fcc23f413d85fe145429181dd027a16747bd413d802e0ca42ca88ce802f0d140ef81dd06221af4187814d002e0ca409e84c723b60acc437413d83be0774187814d0a26020c04c825304d20ca4370813d0622196c17f8439071611f62c98b28871749640e48832868b077c0ee830f029a0bfc17ec01500120bf2159c4cd1235094e0ee82ff03b6144c1a282b305fe07741298f7b04862ca2129c09903ba094c594434583be0774187811d03420c4435e83f30a06237a17fc329023a077c0ee8335067e16943d38862831b133c462411d823a1454291859d0319047608e888c85673cac11b8f44823b145408e81d30a4e077c0ee933306c61af42f98311056609cc17f43298a2a148c2ce818d127109ce049847e831b02640ee826d1651047604c81df0a2a148c0ee83450716148408e88b7031a1e9c455859d0b2a0ca410b8f7a831b148408e83450716217428a80150a460774004859d012e0cfc590411d823a149c0ef8515202627bc2f9411d868a0bb428a85270be6077c00c81dd0012047454c81070f4e0aca08ec3450a420bb428a85270be616f404c818d04e6077c0ee82ff0f4e04740ef92cb11a10bfe0ef80190012041c3fc847c831b077c00c81dd00120bfc417818d0bca207c23e87a7020d16f641580990136077c0ee8851126a071c35c88cf002e1e9c187891f10e604f427784cd067a1cb21c5c1df03b60b9c1c54521a30a24c2279c1cf24f10d1604c85150a46077440d859d16510c964308085103d0bfe0ef81dd064a0cf440f87a7102d0bf604b847e856b0c8419c886085670cec19088d28503077c0ed813b0f9a2132133c6c1034a456204cc5210502099c47a89270b4213cc0ef81db03ba50bc9a4825f104e16f436786c10d9202640d681a525ba0c5c45988cb05660d8c46f42b3868a077c0ed81dd04f61b9c0e58f911eb63cd417e82ff05660ad488045f1813a47da2dec521104e14841408267084223d21aac5bd0fd60d522dcc31b066621822d2c8e9065222fa292c1cb0f01099e05985af04cd148614093490d824594140942f03b6077412f81a5002a002490f80970a271454291859d03ba4362140c51303ba11fc1409403165111fe0ee847f0a3708b41208e6088ff077497f42818a260a0444c81df0a2a148c0ee8083114a167437382771ee63d647c6889705fa146c42d847f053625fa28dc4e71141144e140832d113114160ef8501a1320a7480d44b38cd21a9a23fc28111320b7c41c441f899a2192140c4b3112a11fc20f889703be07741408f65045a3e32259c4b305ce21ea259c1df03b60e2e16482c70d7e0e2a257c6df0b2a1a2a23fc41f112e0c8c19288a723da216a23bc6df0d1d107e0ef81dd0f4e149c28a91cf061e06840d681b1083e11dc2fc847d83be1fc223bc3490012449a20fc1df0032002408387f8802f056400b44078d261abc34844058a9a08148d4440386260c3c2c693dc873b05343d383150bae1af414782e722a10dde318863d0db10dd62838d8086e7150c2b143719d821bf476143678d9e1b0432743579fde0ab475e43438c0e15620b4cf4b0fea05a435b41e5a2063f0a0dfc46708a242b20b1c46308c2113485940c78996133c5d9404d82c6475200dc1c50386264a00bc1df03ba19d418b401197fa0d4a005c017109e005c0638011009a006c451826d0015031e00d83570dce0cb40e487e31aca040c482404d809a005e00b84a7116101367a78017110e0184445401b868606fc06380170c320d5c292801b06e615c40f28f4f0e560a3c808902920460bb41009361009a3e4c79f87d104d200d4615400b8016006c08680c7002e0dc41bb884f120a203c08186451d650d0e1a1882d002e513c4954343816e46c40f28f4e837f005c0df82eb05d2223c00b81bf05d2) (ReplayFast.packedGroup 6 0x2e3a0d8c6a310c613d411c86c30352215c8ac8b43056e06c242dc56b0a550ade2b882b6836306c494a86a28363215c3518867037606dc27a84f9035206c42f6885b05c2206469a485b8472369242bc6a30a5e190c15b820325ca1b440db82cf0d8606a49dd48478a5e4a5428c85728d9708e49e144cb81fe29c215bc23909ea2af211cc4d5099611642268239056e0eb40858c7c856f132c22c84d502162e3a11cc4cb08aa113422c82390d4606dc3688c691afa379469782b700a20784166910d052a346215bc6a3098e14bc32085f70a3e0adc1fe44cb8d464eb426a84cb1af211bc36544cb8d464eb426a84cb0d97042c63b44cb8d46135426593ad17ba0ebc5f58dcf0d9630bc1f28db708020e846cc46cb837613d40d4808302c20304068895c8473135426586a3275a08e43658d7907e20f8c6178db71b9e10046cc83a3010e0e845ee46cb8d464eb411c8d570a66135436586c3035206c4237846118ee37746f2915910ae216c18990f725ca211c617485b89ea2c9a42bc8670d464eb411c846f18ee355c2cc86cb0362004c0748313045208cc66042398d4613542658459089a115411c885710ba03a442d8d7d1bca322242dc3f110b6021c1d183ad1b7637442008d9c90af116422a8239089a135426586a310ae0fc442d80870746478c6398c71080231b242dcc33075a302242bc45908aa13546a58c69048e43dc6104239a7a20fac1f18cbb1a9608e461046a390ce131c36586c309f213dc27d86a310b651e41f18013088a21a442b8ded08aa363a42bc45710ad219e26a886b10ce4f4a435c4f509ee031c43584c9150521ae27b84f5018e29f242dc4d510d221ac42d886f099721b4265887090b7373422b885a90e313d427b84fb16e521be200886f08ae113422a8db11bfa0e846c7485b9b6e4ebc42d486f90de118c236885b275e37746cc83a11af121be6f693db1b6121b627a84fb14d121ae4358dcf275e376442dc47110b521ae22b8dd890d3131c36586c310ce1a9c9e9486789aa13d453884f509ee3212430c5710be9216e430885a90bb2e3c226845510ba31f2431c641235921865c78c8b08da21761d68c6890b7118c63e485788da35e242ac64d0951211e32080869073193417c44d59072354c26a88550676211a42ac839098e06a40d88185275e373a41cc4d5098e06a40d88185275e4d1427a88391aae215c42a833b1729215e27a84f706762eca42ac4f509f61324429cb7f137e10845db483989ea13e427b84fb10722dcc4ad8b6a907313540d884c7268a13d44298839134d214e42384f509ee13244db884f88422eba423c4f509f213dc5d48bb3085e2e5226ac1b1098e06a40c386cb0d861aa41f883eb030a4ebc27a84f709aa36cc6ba8dcf095a11545c544d582b606c42639345035206149d78679030e1b2c36186a907d60fc435384d5109e21544298d7d08aa211a429c4c7035206c40c286cb0d861a9c35484f5109e13e44294855a75e13d427c8ddd10a7190425444d5898e125426a8847089a11846bc48478d8613d427d8b91108e21462108b6289ab36cc6ba8dcf08c212b426a837a909f1b2c36180f918121a9a426c2ad1bd9212e4258bef1915212e1568bfe86df00c4019836e908f269c99c8956908b11242e686650d4d21061a584f50dd619ac2a7483b8b32166c3c04815800a205241cc421172120de00f929c906b278456a849d157920ce24e8b7c8fc71f8c090848c906314bc32185c2905f187c1bd87750ee21f7c2f58508905b1824329482b82760bca414c49b1f01209e7c8829d1fdd20963779164904715c410648219e3643d477b42bb8dde1cec0d282ba903f3b2414e8eb08e73045c08c8738903b14bc2fc481b8a5a167240cd00d17c62e4a022c04518b1205e2b685670a55201604282751b7d20060ac92608fff01fc2c782268ffb139c56247f9816200723fac5cd27e646823f8c42112d51fae01980c5238a2fe23f1c48b195e1834147472f8e5e0e3a1f4d34307d22f5a3f0c6cf0d8219423e7c08b01a11f2e014935a8e731ce40f3454f8a9e51ba3e4c2e11e424d42005c00b13a1106e005841a8f83002c4cf4077801601da3a1c00b0e8506d600581b48cdb002c336435980160d623dec00b28ed1ec600592808f5f002c93f47978016521a3c9c00b29111e0600594988ebf002c923475b801652ba3aac00b1f091d160058b048b4f002c2d3472d80163242395c00b26811c76005914c8e2b002c75647138016371a383c00b227d1ae600587fc8d6f002c8bb46b18016458a357c00b22791a4e005915e8d23002c892468f80164462344c00b223501560058054803b002c00e452b801614aa331c33727fe4954203465b92fa2612313c22d1cc5181667a80808c07002c02e89cb01a9180614d8f948b7b135c3e445b98392505200bc01707f116de260853a835f06bc41145a583be076c50e441f866e107a0dfc463037d14860548a568a270cdc2db450583f21e5a25cc6d70d6111fe252949285ff1b9417f42b58a4e0ad2139c52704e511f62ea84b888ef19a494544398396522a1c5c4a316d10d16302948280cb019467943298016094404c91d6864b0b4488a42db86a20b6a17fc2e50e0d0bf60e08e16856b183c52242b385ae24a2139c60f100109b6235931084ab0b64928411da3124fba00bc3fd09be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x234446f857111c2018471388e5074e0eb44718f6c91cb389c26888dd1ee9238e05b91a71edd2386121822d1ef6146c4b9865b228e463c1ae835f2966068435e83f307d6238246fc23f0a36235c1098243045a3dec468806107d6237c8a3918f06ba0d7ca5981a10d7a1bc41f9865b11c33ddc26182e31451237e46b878704252376097905291b3152495748d79e4e134454648d5802a00740ff81510506100a468c23f11a11efe11f87be91a703a400e4387870e1efa468c22d048609047b3904525e639ea343c6810d0e3f0a467c03722d91ece29b87b2919b23340818105127d23364a480ff12ad232e33688a291930a0c110801c918f3a5c7b08fec918b0d6426048c39cda091c7db444b801e112a0dcc1a70372035225ec66d097923061568900917f39f445ed31f1f591dfe3ee877e915b4364456919291771a2424648b78116007245ac3d9003922ce2d885d291631b4c36286528c4f48fc0418627046a3d6a456d343279d22ae1568ee691530ab484948a78ba60a3a452c2a9052e409a451c58b07bd228633684c2913f3b0414d8f9291370a9c1548ec89133226415182951d99226676c829b201d225e44788959f36224e1538eb2911f0a8414a8f8c911b054400e488b823e03da0abc01302ae44e4262488782821b7c19f84cd25ae485c8be48858bc6133c20348838ab640c42b0487f808600fc0de487781ea17649444423a0f2426c7e082411d1a21dc3eb8799210a0f94818907f0802108a43bc54117b2421215bd085075242441d2907314aa426c00f8d6710ee3bac1e180e5056e425c8968461048a40c45c8487b80ea007c6b3801505463bac43c801d01d20a5480e48798072015c01b855490ef21dc0fb8f4490ef11a41bd87710bd6156c2a194090ac107de14d901d057a03e49e085510a3200ec10081f71ace2bc414d82f50c7e407442a850725120c2c00391f500c521ce0b981bc90e3123c090810c90df008423a486d90da21bc78c846d1de521be22a84571df521b68e58f2290d719ac353486980f606f20e2c60b245905c60e282df02e1219e0e791e090c706f43d78474856f033406582b70379055630484a50cad014630a8127032e188c00e872b02aa06f2022c05100892176028929c906f014441b454f80a2153a1bbc05106ed215602894a8909701444fc480b80a2280a1e3c051078d200e028880a8ffb0144547441b80a2106a3a9c0510ea51e8e02891288f1301443c4419180a206421e6c05107991e6e0288c0e80e30144038471d80a25292385c051293d1c1e02890fa8db30144a3046d580a252b2368c0511955174e02885d28d87014498646b780a21c72348c0512625174602887068ac70144935455580a2200a283c0510aa9036602880d889f3014435b44f580a244d223dc0510d2111d60289126884f01443d143c980a21b620dec05103790dbe4f093e115790ade0288173224d09ae8919296849b1004019879b084d08e602881db0d2a1a6c2cc85550a55078e28c85d1059e2bfc91441bba3f60dea0dbc507079106c68a086fa835300ec1029222833719042fa40d18a2215ca043c5190bed01463fe81b1033601440d480d1054e2e3c043873101d2042c0bf8c1681a303446b5824319b503460d480d10362066c35081b708ea173c66341b78362066c1f993d480a303440db87fd0362066c0288bd517a20a9c2e78bc701d24dac5e194a3010d01460d4805101a206dc3fe81b1033606ec0438b8f1bca347ca388c32837703440db84f509f20a9c60a8d5a80a306a412680d100a22f243fe81bb01f21b4460481e30ac61f4488f92df056209244ac41e389ea13e480641bb849a0dbc5e484f509f22e3c65e900d0e1506a6068852f036e190c3fe81b1033606a407c92e5056e4da41248d268353078c0db80d10c861b540dd86c309ea13e40d4939304060d8c132897119b60a9c62a41e381a214bc0db86430ffa4b946f28d1e81a303446b6823f1a1903460db84f509f20aa442580d110aa356a068c2a90ffa34541568c6501d21cc411c84510552212c0d8819b037613e40d48bd503c6352c1d183ef1a9e30746a980d108f603044d241e385522f5411c8451109606dc0f18203192e336c018923d1aa5078e1548bd51b161dbc88f823908a21ff468a81b710ba0ac415e8c970062078c9c2826b19b5217666481b690971ff468a82ad18ca03a40d8819b010e4dac60e442d81d24efa11cc2391bda0aa46ab4239885a4eb49d78238836f06dc4258d45055234b242bc0130451212e42581b70ffa34440d8819b01d202f49b58d41049630623fec29704fe11d43fe484d92ee25523fec27f056f0adc0db8d2d09ea13e46f28d5b0da2190c40c46d198ca06c40cd80870786307227dc0210e2106de42b885d00a2218c27c84fb05a21b440db884d059a46dc16585cf054221a443393ad09f2212c6ad8d4f1aae11ec3fe810a90d30b4436881b7109a0b2c42e80510a5e15c4972484d85a22134425485d85a2217442548678d861b442fa881d0cad217616886d1036e0784166884d10af0a941508d6c909b0b448868c889097212c62f82a118c9212e15182a71a591b2e16a8b0e8d47008408342b7856e35b414b8d2889ef145c91444d588f6417a15bc29d0552345211cc4f709f2212c9d4884d18ed06c611c81b109aa13d4365810b0996) (ReplayFast.packedGroup 6 0xfac8918787236d09ae03a83f10772155c12d825903c20ef46e98b130e5214148db83eb04d514169db8dd307e20d3c00a8481090a25ec2aa85e723761f0428286ed0be91ac61bc802d00ea0fc44a78585047e04c400a801f017605341f986b1076a1ef444180590416007439a81cf16f203a40c24735802a007c00e80bb0e6a1674973828905061c54295834305e51cd600a801f003a0fcc05d814d04a201b42998265034a06cc0c2874301d2263418991050d8e459424984a90c321cd414e845b202d220e1a787be8f7b0de4016801f129e01d405d814d07e2161411f8131069e00540f0825904b61ef43df8201231e19c40f685330f82141434d859c8ce3404c07480f5131a19c415291ba8f7f02ec6e981cf106d1ac61f5912307e6253c03a80bb029a0fc42c2801500e60ea452a851b041618842ce92e7051203a438a8a0f0309188601e814d002a14340368d3b04ca188c0d281850e8603a45b78b7905e5146e52a83a9007a01cc00f807501760fc42c2834f002a09642ab91b704021ac48c781790a3614cc3e085c91411146e58a898c86f300b42c283790a5a1674120823f02623a1428d8e7f07460ec41d683e32602386c5f9865b018a268228dc02d0b0a0de4296859d048208fc098834f04a20df43b78779223e1c3428d8e1b018a3b44029803300623a0472c83a70a96212412d87bf025e39ec10180d9225d146e120823f07563a0428d92151cb1146e2a68405040a374c89782e929650de611f82411d1600b42c281311d0a16ec1bc8e7f0a6a16741f191230a36386c1d283af0cb62fcc5bd451b847e090474285bb0fd6031474083a117e626ea1bcce8b0b760de47008e5886f33a2c28d83510b7609446f8837d0a821de43b88e810e9217ac13e8565018a186470d80730eda0de228dcdd303d23a2c2dd837d0ee217ac2b2861928360de61008b231cf500b61bc852d047e146c0988015005a265c8fa86211d9d00b611f851b045a0fc47b68ced06f208b411f851b07d63dc41be876f0df2220c71380c511aa3b448b5854d005a00cc7b783a71eea04bc7b382032632374c8978b331625220e116823f07563dbc37d8f2b080a08142a68dd30e5244ba1bcc23f0a3604c400a8379132e47d4767806d0c4302e4a2b855100ee51ea1bcc23f045a3de428d813106f233b447285bb06a209447008f2b06fa37c43bc87710a821d242f58f6f04fa159406286191c4e01cc100876d16463d9a1bccdd3047e08b428d81312312188410988df041a46dc0f488e506f20ef43c3c4a505e5188611f822d1ef233b42dd8dd30a3604c446b820103d227dc7b342c58e1614aa098c787110618841018207058a04c4121823f11aa1ffc979907f210a38f47a280c511b92356116823f19da389c06288d491071884162878702620d24441945327ba145c287858d01b215ca441c621058a1e1c121822d047e3dec79381d324f60d8c3a78649225d04c61208243047e146c74692ed0b0a14b400982251b8604c4405c2ed05ce02e41a486ed114e10ca3c3c2c5048608fc310878705ce220c405820d26ee237c9798e3d210a426c3f5907891bf08b411f8ced1ef2389c3f58f6e9017220c31082c50f0e0bb405c8349048608fc00a801f00c2080402c88d70ffe4bcc03a912d056e088c00e8b79039e1ebc20b80ed1015235e121822d047e3dec6768f791e560fac2a18f7111be2f62441c2c50c421e1c1738241047e146c7428e8b0ffe3a0c441820d1c364ddc3f58e809107080472c854311ae2f623c3c2c50692090c11f878711d23c9c05b89e902d6074c0388c0b037a029447392f3271638f4842909b1e8a150c01891c51105239e121822d047e3dec71388e726460fc479592351ed923a6121823f00e63c9c06680cb06c61b0420e88e70ffe4bcc83f908520f210048188ab491cf090c116823f1ef633b47bc8f6f07d616ec7b8840115691e1e1208243047e146c74692ed00f23c9c2b0c1d301a90b16121823f0c420b143c38561151a080c4b980b711aa1ffc979907f1c7a42147a288dd8062013c382870d0df21de437d907907460df483948d5848608b411f8f7b19da389c7958031009e1c1438686f90ef20df47b683e307463dc437d8f6e8f0f23742b0c20711aa1c5a162c243045a08fc31085610f0e2a34106897302d60b147bd8e3d210a426c03a87eb044641e420188e3857a4dda162c20d03c207e4116823f0c424bcc6768f791c4e1fac7b7937705d60b1415e80b91eca0a744718f7d0d2a1a6c1e448e587e23db2471c29d0bea3df2470c0310a862f923c3c7871519237e3e887d70df21ddc37d8f6f074a0df47b64561848208fc3108e851d16158446ec0d312e5158611f82410a361ffc74185bb11aa1c5c1008e590a86158446bc7d10fae1be43bb86fb1d020e94468c37d1cfd188631084d111be08fc46888d511ae084c91792f3048638f405b88dd074e0eb483c91a720e5237671e84d111ba424246ac0611519196e7418e8108023a12310cf2711be08fc468824304821884109856f12e6463ca598dc31d1a01d495782a31dd5188612082431e4e237c11f805f0c4215bc4b9918f296644b46e18e8c8c433c9c02c805f0482090c46f823f11a2082c46a8e8b1d1a25cc2c2835f29661bc42ce865b0a66188474748d5a7ba01d428b88d50445237e11f822d11ae)) (q (ReplayFast.packedGroup 6 0x4ddc10641c58de2071246bc4a907752356106937707712346283870691074db40d288829157508c2214883a462145c383487b8c1e0f223f5c7eb0771202e17784888fd70ef42528ae88faf1ba436a41fd8a0e07f23e0d1450fc51efe237886c88e721b423991c28d971b2c4ff47bd8b0219bc29547958f2a184429547998a3e08a23c3cb4313fe12645a64423961e108c5ab4777a58a46da3b9c0770fc10c5e91c83170cea110a126c24d1c4604b4722476b88ba11cc74d47498d22467a3a2ce4b1cae116c7274735a6024f3a394c46908d6119485e460f8c26183c2954713a6fe252a381c35909851ade3748251013218cc0c880768b17162c1e446b18e1617da352c66b085519c6319863f0791196e048801c8b1f166c256457b8c2e0f22130c9fb04c114162c2852a895b094404c834f0b0a096c12a443185e610ae31c864b0791108e16e89fe880701e405a4387a1ea423c2378ee886f300543a28314856f34c43ea427d8f02194205fc0bf1d0909de03a826b8806088a05fc0c3017e38ea12ac2750b39093609781291e39090e37486a4847f06b40d28184845b1b1c35e8650840b081419a833314ed08165a4833f14b107de1f5912322ba05ac4f4808b01220ee41de8047236e007424084a501ee196c87e8212808701d402192ae828f01d42c7919307d20f7a036cdd706660cd451e405388c21dca016d4a106f9009e0988015047e08b41218241005a3a347bd8053028e029c0fb826500da1c5405382650d9201d4673820520e6009c1d8816b01ae0c4c0e685cf0e222bc2102cf45016e094410292351c7907de0988147016e014c121823f045a00b47bd82411d1a07dc8399085076238f48b9915d07ca448c83f83a320f210041268277167907de0fb8e3d210a02dc12a83ff2971095605b8255234e41e212ac075074e424402380b7002a02448b5801d025e04ac8228eeb040603ac212414780a6090c11f822d005a3dec1208e8d0262051c964908504d641cc01383b107ca44b471e907f07de031412a426b9e8a09441028e3d00620314768420587561c0c83c414784b2051c71e834f210a03141029073004e44b41f283ef224641fc12ad08507460eb483c8c9d1a49081606280751da245ac12a8033008641e477583a7025642420a3c01f040a46d2029c02d048608fc0298f450262094411f82432136150c1168f7b04823a3484285bb17b215ec3e88e3d223e485483c887b074a0adc700903680a7014c121823f045a00b47bd813104823a340fb826b20e638f405b909b210a45cc2dd87eb20f20e848488147085652f42b2426b83ee02dc84d908522ba16ec84d825106fa1de43b887490bd609f42b282e10c3241143b582f283ef09641a7803b019a1adc77581f705464112021c0750aaa05e402186b684ab025c95780071dd62bc4151829b208a10c480e4053805a04c411f8243213642142dd822d1ef60904746805320e6009c1f7912d04aa38f406287eb20f20e8464e89ba84ab0e9421140538b760784121823f045a3dec1208e8d04a20df46f887790ee2150438687490bd641e42b2826b1c7a03144b6805304fa07a412a898284d701d405d807303d20804822918f13ed02e682382ad1da900b6098826b014e08fc00a802d1422099403680b90e2a513c2f6947b06f248bc0698387128e0ecc1d58485a3720dba016c26b005a1614098834f002a096c242852d0a9a167413a857300c248bc0f5816b129e01d42824485826209ac1bc848500c2084c0f48061014e03bc2564505a34202442cd801d051214aa256c3f10a0912160168379026209ac24284ac8cb702441f8871316260ee2310c8ab210d12b68ae8075129e005404883f107d60ee41de9123008e46dc589801d094a0a0c3be448580ea253c12d80a7069e005400f80cd0c060544425868f01da4e8c8d0874e86f309ac120823f02623a2c06980611d0a034c2dd807326023a0455a8bf90cb61f5c1f1877711a109d63c084f884d700b41bc894f0b0a09ac296859d0cd60fcc1f8823f02620d3c00a8275095a15c42b580b90a56099428d81ad0d4e468437692b905124f9c1948025090912b66e987290dda298c25c886a84eb00b41bc894f0b0a09ac296859d0cd601d41f8823f02620d3c00a825904b6153400582750ae2080c0f481eb29664f9c28d8671095a009400e451b8d361c2a256d013228a1216a0f898c84eb374c89780d9296509ae1bc802d07e2253c11f813104a209ac83890690b7609d41dc83bd1c7203142bd8f4107e60fac83792072246419c4dc91b7095a1204835427586f200b403a83f1047e09ac83490710b76253c2c28131002a007c05d83eb029a0fcc8919067090a3d04441854300b2082c5ec801d0fa21f5c37c87990df641941d48621193a16748f68b5504ea10aa242c07507e20fac833894f017605341a7851b0f7e41941008401231e268c13a8b3e84d70de401683f1129e161411f81310d6209ac1068dd30e520fcc1be876f223e1212394c35d296606945084485877a12142ce86ed14c621ac32280b8890b01b4299859b14c61bc417a924b056238fc84e92df1e8d09ae1bc802d00ea0fc435883bd0772253c11f8131069e0964135821303d20fac282912305da46dc24285550e52202c6e18d170a220a3c42c472980ea0d3c003884b039e44b2282c3b9077a) (q (ReplayFast.packedGroup 6 0xd145628b9da5da085a57fc02300c600ec1d2858515fd2b9629a8015173a4bb45628ce115c92e7641a891882fb05f41fc4b7b8b1a162433846998a5a45c406885f705f2480c4ef8a1c82fb05f41da852d0d320e2e5f982bb9b86085a0bec69922e200f41d5806300421fdc5bd946d0dde068c27e8cb30d420e2c15d863305de331c28c85cf1a7605f41674b7ba6d20fda3fbc6b324060be41928ac08d671acc377865516721b54177469987ee2dec1da861d173a33c429686990fee0d5a5cecb7b170720545c14b8f9d723aec37d8ea497071a7c3f847f78c5e18ec35088ee8d3f105c98087f7042d1a660c7912f0d321a7c48d86d096f7230c1fb8b7b16ff14cc3508b7d855616725bdc03d00c600843f8839316ef0dbca1d496392c63b125bad1230fe123061a6860b078d207e460881e96d31ba413e4b518dd21a9a43dc34d10f523c637488f096232c44980415f9d3a057c78d455f9f5a3e747d18fab1f3e16d42af48b5807200ec050939491170b1c44588b4805b3eb47ce8fa31f5616d40164a03940611a44fd4b4d87561ee259fc5b527292cee512849917492ce636386bd0c9d0486248848b02422022596c72b0ac12ca6738824b1ff9176e36786c90bb6169a551d14108692a463ff90d881a3146406849d988aa439216cc9d915220b645514b25809a29c2591cf9d1d6611747d242bb8dde00f41d584890cae13f453283e7057526ce4d98b231f9211b47fc499f8dd2267a591c46708c63f2a37ec6fd06e211ac8024b21972221444d34b1b8a221672587c73b14c92c2e1b791a4960b254c91880d5039a01b257fc023075e0f8c031848700721212578c83523492b963f893931fcd2b8e2108b2c864b0c948778fab0c3e3eba559c3bf07ed1fc656987f115652b2e2d3841c958b1c5413248299cea091c7df46e58dca20a255ad35500764d4c0538262954f0fb427e4927924e3e3254cc007235d2a4e991855702392a3e0138e71048e3eea300c6011d892a1e1748d069193068c0c04043a6da010a43cc1dd1191003600688788473166c11c480586662012414c2e510510cae24b832a94c31b74530400b802a002a52ac1c914a920e610388389107096444147cf81461f3a3c9c7970f2529be0138a6e8d73005435c424f804e093a53bc11f245521ae376886a94d7017c02c8a63802a0072283c1e10a0d28ae51591b894c30b7458d474d829a1d3252bc1c91ac9295624b8c02948b054469b421f843e32ba0cbc615032d1b662bf86d89453009c7af4a1d9d660ab47d7417da2464c8a0bbc17d02ee20da243cfd31eba3f9c7ee857d1e6d019e7338f9d1f3e3e8c7ab8fa100ce121a507d13b03ea4ae2504c2a705523b7a492c027124a3eea05ac0b50379280e7e6824b1cd527ee0138ec70496392247dc46111f51ca64fd872914d527ee85a90b908e23bd226acf3b1fae13547fa48fb88ce23ea4fcceb305363e2a4fac8191f4d26867e782ad1d6d245648a9054921f173c4d042cb8596515434742c7921e076c1634605803a1cac30247bf88b21efc85949df95822a9417289da93a32aa456a82e513c11d7ea2a875e93970b8c5a3442385c20b7c50b40fd81fa108a365c6cb05be0b4c4fa48e781e206f2440c8e713b521f643e82d3110126ee943816e93733104774829b20310c7e5ca8b31063e2d0a4d7c689091d11ce8e1847323a621b24d1c60913391e563ca83c8918303e446049a18b9a03da4cfc78111e21a541e4408f8112023c00e4997a1fe262e7cd82a31d69261600a80768f6304943d849838cd6046a4c0c70b2529112633483c883c72c240f1844880a30d34028450783f2141a4bec13b26463822345c6e10d1649549874327964a0c9c52c497b9eb23edc7988fb30afa3ed21acc359097d25de18a8151114e0c424aac67512a925c61a6868f003a06f407882ce92c70ab4804495b93c22aa416c8a9491cf2a9416c8a928eab48648b0916f11cd033e3aa80ce8b5b2b744f38aaf15862b2c17285ac92b33e0c11a8e9c92ab467c26245b9823216e24a2cfcf053a3e3a4a0c34b037924fe4e289e713ae144c4ef455f86fa15042af493d8a1a4792380c027165115f62be806f08021c0437d493b9c6209247154939804e24ae7db82491fd908962c682248f6f24ac3db49379f3609247d64935804e30441258d029267275c17089e49263009c65682371a0524be89d89f092570ccc19f8327165524a69cb80d2924f3f0c14f8eb4924b09247fe49239f860ab475a4233804e08cc6564921804e08cc7ab491f865a0ce419d8a609187009c4614217923e091c01382169237325448d491f804e4bfa48ec0271f36091c7334911804e2444734824b1f81121e2be84869237009c6878cac9233009c8d24055819a015248bc3ad07ed245615182a51e21244e0e3895c921f183c165490d8ffe0fda484c4d72465241e30782ce8ce733845048d428cdf19cc3378816920b14b447749018da2455a47fc057247523f6550866115ad0156065842700a923ee3948f2291f3096c10448878b2a221a47bc6cf0d82194a47ac74318ae1a42479c289003913b6276913a91e31e0432748ef878e16723d8c0890f6123b62998dc291d71bc40aa45238b36166430745158a4614542ce4627a5da189a474c96305aa2502473c045073d23961e9873a91bf39544d78a1491bb) (ReplayFast.packedGroup 6 0xf520cbc07d07560bbc41c83b105f2190c2ad82d100ce20540cb83d9260218749018a89154a2afc4ed89670b4635c40e4821504764e2203ec02700f9065e03988150e2e4c041ec407d85f20bbc30582d100ce012c2a6894700ae01742d2807d24220f4c316801d032e125432283af07521ee4980810b28220b3c07a8283101e2a7c55289db15720c642dc41978a9a251c17c807d0c5a019c17785a5289e0d340cb863f101622620cbc54d05f201f4908944f06ce1ee41d28521157901f617c854d289e0bbc033807d0c8a0ebc2528abd032e004c1eb8731088a203a0cbc3af0c8a192c38781970216137c13441978c0a4df203ec2f90a9a513c177894700ce01f431f819700260f5c03f91a506de2cd450d4197928e1694a27805d00ae019c00e870f032e22644a385a500ba015c00e80670e1e065c1a683a5045a12b41fe4197887a286a03ec2ef05f215344a385a5289e017402b806716720d9c220801d00fe47d4585807d032d110617782f90a9a251ca278067088222641d291b71a764cec07a80e902d22af2220d1b914360e9407584408a9b0be41778067102a2a641ec83cf0fa619141d784a7094a1874222854c8fa70be403387d30dde13f41f389108fa7019c17c82ef102a0f6400a834d0fa618fc4058caf11330ed41f1836f1651202e207839507261c2c1df87fb86de3a7a3e9c3670fa60ed420e802323e51f4e01e83a500c60084220d20315790f663f884a70dde13f426b870e87ab0f543dc930119ae169c0d4801d050f0a1c16743d580ce0be417789470b4a017402b85670c861924305834d07aa004c05183d900fe106c40b84410d460af440f4441869a3b3c45982ce87ab159c2b6860b003a1c3c46583d5102e11043fd472587ce2a42387c8a319261b520f1d30103c6124a34fd3450215189e1f18a908c0b12dc40744bb896e1112256c5a50c160d342c18533145612b416785cf077e51342a7899f057112b62ab91b7077e103c385422d876a288c6ea84bb0a9d041e38583be80cf009c1168067020e12b4151861d1d79041e033822d05a21344083426785460a94764410780ce08b416881070752099c13ed1470fe1099e20c8267082d08b6033822d1f4609f4256d1d90ac2028c31388c684fb041c1d78fc506fa1dbc88f83a91fa209f417a86450c3a0d5a13ec2b104fa079c79a427da38e0af475e829b1f2108b608383af07f2019c116856123b2028c5ce422d80ce461408383a9170505f6453881e82af03a48094067804e041c1d980670e1e041a06ac80f088e207a033c107075e05f40ab86e900ce0b4439287e1045a1f5c2cc859b10fa09f2033c1570c0a05f425681070752251c0dc80570e62042c00980e9039a4b9c06a80a70d3e4dd4033469f839a18e417782cf23021ff413444ad912a181408383a902fa33d4702864513420df43b786f906ae0bbc40f82bd171e248c1968be682af18144a3817d020e055c168869f094e1cc407484ac8d3f1a7c37dc53316f91a7e302810702fa129c252815705a2251c55e880f088e12b6118895a82af18140be891d05de055c0838021128e169431c81b900ae1cc408580e908360b3c053874f2451055e083817d094e18140be8107094a06e448e864b0c8a0ea44a382ef0c720fdc0ab880f08fa111c16784ad042d055e0dc864b0c720f1c2ce851107ee01742528057128e16943228cf502ae004c34f80f7057a0a0c08d910f12f51a7e07a881e82af0074395919f083613ac4aa8157221e0792302c17d020e129c1d4861d0c0a1a7c37d87258d420fda34fc1070c3a1a7c32288948d3f041c30e83570752129c2528a99102a0fdc26e8445101e1a7c5904605820e05f430e84a70c0a0b443928cc70b9e2264168810707521fc420c8417260206cc2e2895a8e4b05f408384a70752187430286fb85a21f841ab84170fe1188e28f8b1a8c0b2474083817d0c3a0ea425384a50c72191417783570fe2106420b93010366504416784470a9b203c55e417d82ba0be448e415d92660b7c1718aac820f2444083817d02ba028c0538b9c895b00eca2c81fd8daa07f2242cfe71fba3cdc7fd8fd30df61f4c1b941b18e4a3e4a083c10702fa251c40583a523720dbc5474107804e12b40838485036114860859202890b202c0be8107128e1212110c01509f1041e1d583b507f20fdc405817d19ea041c29092110d920d9c3508cb327d9041e0be880b007a12b402e854d020e34ec28b81b907ee2ba43fe850d0b39041e1fb8947143632cc32a83670c9e0dfc4a986f105de16940288623032e0734302801d020e088458289228a9b1b3c1298a64895b233c0d4854d101615b41fc84ad042d233e1da803b03b6202c0be894703722c4c991855700ba0eac30580a722463754247841b119e076c0dc803b00ba2c4c99180a70836251c1d591230aae3754305848f12d20fe41fb8cb30caa0dfc15e891f124d233e07586a2901720d4547405180a2077c09d41b19fce3f247e98fdd1e6e06c41be417d804e05f2359c6f10c162a1a0bec01502fa0ec40118063119e2b948b8861d122a51b437781a70d6614dc5f982ab0bf21e042e7870b2506202a553c6ef154d24568b882f917e617d4192896f15b22adc210891495cb24440be8023102a2a64031803b006e233c57285350046018c01b803b0762205400a8aff0b3a)))) (q (q (ReplayFast.packedGroup 6 0x8c031803b006e00e41d7815d116a1224050841d05b21084474402d80a60ecc016405d89ae4e7a016c02700a200b402e805303c60ea403989ef153201f413394b30be901f68c786a280e74c040f183ff1f3a3e7c1be876f0df210d479791c724524d4ca08850d0a2e10740d281b322b20d9416386ed0b86287202ec051005a1344028827c805b009c039802d00a6014402e815d0372251c67a8c0b039a2c0c03383a926021ee408585870b561f842e2887d079e0f4c0b283fc80bb01cc016805300a20ea41ff93010f725044224402d80a601cc016805d00a20ff403e87310216004c07484e920260aac00b407d85460a8475a405d82ba251c67a81b900a2019c25384a507ce038c02e8269021501760ed83e7157a017402b937d0a66048403e801312b607d413983be81c70e440ae407d802a029c00e83d700fe11148fa8ecf0e2a098c2e7888a805b01cc05b805100ce3e741be876f0f3a22bc01693cf095601fc0ee8f9d112a0f9c0108fa900ae00743a180e91f4a038c7c5407380a62a6402883a900e601f498081070e621864033817d0abe0a8c4fd417d95320ea40838731002a160c44a8267024205942d5834282cb11041334121a6aa48a428c8239198d041e0ae891c80e7374c0298073094e1fc2039c05102ba3e74733837d0eea1f1440a80670c3a12b4759947907ce12ac7d4846f298d014e029805113de01440298073020e0eac9808067152203441d580150e5a10740d2835c820f01cc0298067020e048434e8b111521041e029806700e60ed400a8395081e0d2402881210de2041c32a4121876a014c116807380a60144268805322e21fc2029c16500a601cc9808a8c80a7014c0908165128e06e467a8c0b039a2c0c0288067037605f41e883cf07fa10942b383de884b0ed41ca83df91120f4e03b84ea837704840b280a9128e480458180510375014e090805d00ae06e44a38cf502ca302c0e6805100ce014c03980150f720ed439686cf0d8216ac06883d30ca6281c00e85cf12f1014e0338583024205940dc83ff016e0144029817d0a6616740d4c5330bda005440b85a7133d05f632a88f71699014e0ae8fa71f3a0f9c0298fa882cb009c090894700a2019c02b817d289e059445f83fd03520eac8dc87fa83530ed432a8a65133a06a421283908353202425b801316bd0596090817d289e015c4a3805100ce160c0b283e7035214b42b3843d111210ea0d4c3b50caa29944ce81a9236e0e46050895a8353287c50d41659f4e05947ce417d80a2019c0ae8fa71f3a22f40b2ce6706fa1dd43e288af279e0f9c2558fa908c2134c0b28f9a824301440be83ff00fa0f7c1c883ab260206a4224815d1d3e048430e946d034602845018880824301440be807d07be0e441d5930103523a7c1ff844902ba15b400a806707a20ff43c0861d132e04841b7439187be05f403e8a9900a2019c1da803d081e0e4c0318021072212b48c6946d0dde069c36a88a713f227dc14a8f96895b057445f439187fa12ec1c8836f05463b021c8cfab1f5a2c8c1c843df82fa01441ef80670b06005429683ff00fa0eac98081a9089205742b3843b07fe01f41d59301035211240ae8a99102a005445888f7083a06b40d285d104cd11267ce8f9f1e5e2a8c1be43df80ce01440be83e700fa0ed401e83950726018c01083df0b0600540dd8655088314cc21dc0770b3906ee0ae89f482fb374c21d8a99102a014403381bb0fe218745f9844107fa51b4377890909ae069c2c382ab0e1e05f2220c15d01a24a5450e41bb8876019c1f381bb0c3a13f437786988377019c40a83e728f212ac2c1801500a210f40dd88170b9e187444b41bb82ba03447d38f9d1f5247ac2308679037510f64d98abc887720540288067076a00f40398063004210ec3f883fd17e6242415587f688770f9c3f883df89fa2fcc377815d0bea287211dc6ed089101f603993010e2d014611d807d03a61d6402843d9a8d61c2a1eac5870b1508ee03e80512842009c54c807d00a20ba403387f107fe2c449a9823b0c8a0ebc1d484a507aa0f3c222880f0226207c4d0828b06fa219c3b786f914e203fc75c84351d4908ee03e805105d21fc458893531532019c30e83d90c860eac2b683b1103e0a2c8a283d113420df43b786f907be50ec26a87ff04750f7e1f3886b0b390f6603e805105d21fc458880670c4e187403e805105d21fc454c80150de20d2403383b5081e0e5445383d1079e207c338870b130a19dc1df8b7914f1014601382f500fa014421d83b3075603448b88caf07be251c02e91d903a62cb40d483d901d20b3c35f836287bf0ecc17a8caf00fa0ecc30e917101a20f6640c92952875065e8ab86ed0d2a1b42028c07d032e01440f1c0a90ac1014602883a9032e4c0403e806703c61c9499e41e39532065c02883a905ea019c1e784a9024e18540f143d5953200843518063006e4fd420e419780fa461402883a905ea01f403387f100ba12a42b080a323b2251c30a8493032e10f407a83df09ee04ea0cbc0151659014617a807d00ce45c40288197045b45c41c99393151d01468b880670fe247640e98561014601440cbc835032e0ed2028c05d00ae251c03383a52646014469d851d26760074141938715e1065e1f18e9e80fb009c17782f9032e251c2d2805d00ae01f42b683ab0c16) (ReplayFast.packedGroup 6 0x934a2a84870c5e515414c856d0de223bc59985cf102e11262c4883e849b11241268295221a40aa140c473046f08dc14084ad93c20b7c55442818de20d2411b84b706de0a044f082d5152908de25685dd004e156c4f08ad3046e2aa419681c923221d943a584bb15ae0dbc55e8103055e09fc89d8a9516da2a84973810b1d6512ee0e4832d004e165434586b5271108de44489e1095a18ec31785670ada0d2425d85c100ee13e455e810b078e16240818e25046e3b7225dc34915a62784256863b0c5e15b44778ad70b2a38dc0958edd22a2042a256c4ad0de212da256c9e1095a1ba425bc6530c120dba256c0270ab62aa45698ad7065a07248c885950ec64e243f686b5095e17a455e43db8b4e094a140c56d0502418c1ed913b09da44dc50793cb0b5219bc27a44878c7618bc27c870b1039121619d8a6f0d6a12ba239c0271f4d112622482d52651112654b8595153511160539230888303c418a443b81da0a4221ac027126d10be87f8f9a884b0a3c8a28b6e880b169c20b43df86220c4c10e888c863b29c45a1831d16610f5e1988b94879b43d41e6846510bd0f3687a889110410e1e1c3906c878b23ec39443bf885e221a1d9d3010a750a6e80a829b1dcd0bc61548d4c85b326944a4849b135509f624e89dc84ab165496b41fd894a46e20bbc52d0ace09520a8ceaf1d4e3b8c2be8ee480e31a6c34a887a80c716bc5744057872a0f1201cc1ab119100de89191b6805b0b647d5400d801a00b41d58039002a00da01cc349069e07e49b78a8d19e2338c65689310afa0fac6744037801a0efc016801f006e068c06688151532018c05d802704fa00ec01c864301422b9c44b4039805a00dc06683bf102a02ec412827d001a009c1d583b3034646e45bb4037801a0efc01683ab0766007ca3680370072190c317805707ae004c07683cd147e1014013815100e20fac38041518026339c337947c80e30dbc2434057801a0efc01c8643005a007c40a8a990176009c42e827d029a4f2c44b4039805a00dc00f803900ae01c4045801d01da216201cc02d006e00341d983bf0762007c40a8063017607f4013827d00721b0c901910f124500de0d680cb106d0036016800d077e03343ac8027006d00f63058970806f003402b802d010600dc01e807105e2334414a8cd480e3032c06683de807b00dc1df800d289e00b406580cd00ae007c0418c570116298c1e680ed12b627e201bc3bf001a00b406580cd00ae01c400f82ef0c16022c00a8970801b00b400f8063006e00f440a8071077e02ec41281fd1ba605440bb800d0dae33c420e87f082ef00b400f8063007202840fe8dd31532225c573899682a30efc0fe8151075e00b440a80bb104a0bbc322802d003e018c01b81fd1ba6205405d8039069a15540bb83e9a6fa2af20fec815005a1cdc05d4151805a205405d83bf003e209403180711ba600f401c91b90c320ed41f2836f090901c61df802d003e00ec03180cd0eb2009c1df802d003e00ec031944f019603349aa81db00e20ebc25283a903fa4d4c55a91a9260201d428685170a320074114874901da05441f48147012609cc1fa91a109d509ce8d08dc283fb07f4016801f007610d20fec02d003e00ec03180cb019a4d5432282ef057a09cc40f4071877e00b400f803b00c6513c06580cd26aa01c41da84250caa12248c6853703fa1ba421d9353156a180c6e1869116de0dbc7d38fe71ff62cfc7fe443b877e00ec212802d003e10d603180cb019a076c1e688b6884b00b400f803b00c60efc03880cb019a4d5417783b5289e32bc15e827307e2227c3c381bb065a047e818893880e3032c066803b26aa007c589932300e20b0c08f84890c0501c699181db00e206f400e815101e6257a1dfc425077e10d417a84d0886b009c0ae802d084a0efc17a8cd50196033402b801f1f3610d44378892886b005466a87af011e06f407280ed112d10961df82f5084a2054016918f017510966e9815d077e0bd466a802d003e018c0068894883718a425443ff9d7a0f4e1538fb6877f009c1df83d300ae134400a802d02ba032c066834d003e106c437889487a70efc016834d003e018c1e9800d02ba22521dfc02705f20d3401683d300ae033406583bf07bf109c4378015011d0efe00a802d05f20f4c06580cd00ae0d340419185077e004c47a80ed053e2064254889e87af015c1df43d3805a0d3400f8015102a2a6403180bb0d1e00dc006918523ba073c36186bf25064f2c406934d103212a4a1d43bf805a007c45b43918d12123c1d4849281db03b447342d98b6a3eb214fd1370752382213ec01f02e605e442e427383b60b0c43142698da61b1432b426788e621b423887be84c719ac368422d93aa0b4c4eb41e38a660f1c34a859c83772cec5c841b99d6e115475f417da40e20320b2cae70b9e055607880ed12820a32090c15506dd038e9b085431e6501f67598faf053e3e2a033c2a700a70a6c7c640518dd21942016c8c3004e0144029807d005a451ca27815c805b01f40298947037200b4028806701c6476431340e387620574071803b075e0e042448655231a07f437485f90a32173c11891a880fb00b4028806707c622f2039c7b30981014e0168023074a0ec4028806700c60ebc01b83e3117a2ca40299147106a1fc4244841c80a700b402883a50762)) (q (ReplayFast.packedGroup 6 0x93a45ac34d20261874254879d0efa185409388b39bea02d2458c1e920c502e644b8a090171181635f8604915312a41c9841a914f1ef418a48a5875a0ebc109489785460a841528eec8c43188489d47578ad607c410744978eae225a13ec27d159212644f2427d892e09f2451c3990915227e46682ad25a916a620b84190d8216a22d5c3950b56105a44cc34d05820f1a44bc8a91dd11bf62ec80f5112d0816102892286e31bf41b88fff08e23fe2058d123264602c244bc0ad112b169c39d4133882e106401f8132912743f440f446b88a611ac8464891855a3a92446cf1b21da117c87047bfa756053c3df405380a63ad2445c201282116e62a18c428483203c12085b891130bcc3ce8f0b0951221e056841c910307741a193ce90ff152488e89ae8687007405688e484430d0c110483d990220f44a6487d834a44aa030c061001921be37591da90db268402d894487670e9c1d94869977610845c045a9834a140a2afc55f139902fe05f85a88d8b1b1417a48638346124a42fc49d0e5121762fa861c90af12a478b82f28cdf19bc189483f8d2a1a6c480483d860643e241ccfb705523fba142c60f050a50a48d0429b85360a9c14b8ecc906f0ef41dc84a907261fc20bece0902fa106a41ad1b7041920ae4d389bf099226da410c2e711b920768b381e4902f28544a4827b13f90c46188880e902313940c4480b82162c52404cfc71f9e115c7e54037806e0ee23fdc07105ed1fe618387f788b24d2a3e9c20d05d64dda3e2c3d90bed0c6618c8a308163106420b80b125c51efe8d193ab0a32228205ac87f058602d235cca930d72146408e479d85d61e6a116cfc51fd608b479a479b905612a23c4cfbf1f6208b4798428783d20a1a3b5c1e9041907ee0ff82eb03f506060d681a503010a1e41e82868eb3083417587068e8b11347e34329841a0be2186cbbd021a1a3c07482ce850f1ae412f81b3050e0ca20d7c2bf05820c340d781bc8e87108459e47299296282c2108a248e4b214c2f29302815b02b43fc471f850a473a38bc2f1187a189a087c6c1021d051635f8144870f0f341c3470f8c0a123a313c62713d9188631091368d8b12a409d86211c11152e2a583bc8d870e4c25446b58da244ba2ebd2d300b6175c985430d837a0c3421d46a38d1e0b3a34cc481025d1a4614688588cd319a458e468b88422d022a5d12f0a960eda204c409283906fe875868a82c7058c0df468ba15e115c85f4603a1e242ec22d90e682c7058c345846d0c051a2e0b189d9217119b65a1866d063249d459846598d7e19621ebc3d71685175689b881886234e9c5848310837f2e840df90bd089e43a2188c311061e17549f944bf829e12fa33bca83099229f2336cb43065e29c232cc6c70d9e1e52310c6211611195e0c491951879103e1fb840f0a7518869d3880c8a0318842804651852e22941548455204118b6316828d28d62152316c31512ee06b4a3585208abf157c53a462785522bb2310c2a9052e40ba30ec61d05520a5c816461da1260a7480c461794fe25742108a688c0b1b1c36786d30f2905560aa828e8c07115c85545f98a9e14aa178c2f10c4117465388085134d17162c6830b10ae1e222e1c20f00e5131633684c485af0b5c17082d316311706013842e8b7316e43a242d7961a0b5c5a345b98ed63a4474a40c5899e28da061cd3f193214aa05fc0bf0186031470d45a99cd23edc0608e2a8b4b01e4434458b800e445a2bec0e90f3515b650b82e113f90b767e18fc10d023ef216dc2db148e272416e8a5e8ac30cec1968aae89ef158427b89fe8ac30b8c16f8b568a3b10441fa44f785c2289a1bac37d06ea37c2269c1c312950d5655c89db09362b02097c71d088501ce039812f06aa2a9c1de812f00e60d5400a946d034e134c10b83f329750d560978073289e2444097807329762d2c8a38435004e020c27b89250a3a135c1aa893e8abf126c536455592423e6a2a6c3ef07791486076828e825f01cc906812e89ef1bac27186a90cce19ac2bc8700825f04bc5f98072825f01cc8a384f7004e01b47df8fbb1c563e6c312812f13c913de0c784f68a3b1c04959891089ef01cc8a384ed82ba10d226aca010cb1134e29685851b861e04374865303c61b4403b442fa1fe10bc1528fc289770f2436885b0896f024445b44ad8792153c30b448783460d82224c71f00390d56097812d1c390a062cc852a84d30e0c048802a849b0cd41aa4237804e526a090c3e5082d01ce039812108e601cc41a422d8a864bc2090cad505c62782039c073046e46342448121049a1f5c11685c1021609a44ed89c50672041477442698fae08b42e0810b05aa29241508ee8849b048425682370caa09a424486f10e1620441de4121804e3e9c039c237024201cc12684ac82431ba4090407393c20a0411b8655231a01ca0acc0271f5901ce01385dd15a62aa456b8595065a07248c8868b0ec623f432f87ed159a36840ac84c700e60ef2140c237049b1bc40904237850208dc14c85670ada0934116860b28aa12dc31d84870bda13e403b872d0891121e14c88ef13c2009c16f8aab090e2aba25bc281046e2802116ca5d045909361408237049a170408582a105463ba2126c2370502280431786f10532009c2b688ef049a278c4f384878b2a3ff2126c2990c5e15b437888ef0ace) (q (ReplayFast.packedGroup 6 0x1d4c0c44261a4b621ac6e142478a5a216a11dc23b0685087e53583bc82271efc28891a2816b000c10f83f3151e009c8b883ed085e22f417380b509d2042c08940b5804e085c2c280b50c46206c436882908ce187c621882f0a860cec798421f87e60fb4001824705e6087c90684d709c6042c48f849710b2202c584898d226e39a42af808505b1087e12382f300060fb445e83f304c216642cd821f063720645474261848e0bcc1f98003151e230c05a8819288e1c92123c0030636054400184e90e9e091c2968261116d0d360ab80b8863748340a8429f81721c4480942479b86005412384d484c30f9c89183ed00061d3c3118dd5116202e402d9012848f091c40c80b90c424be2123c7bd261509062b583b90aae083211dc397110d07c61fb83a1082d069e18d8a5082fb043ca2b41758c2e133c429412f9ca63a8422f8e98824f099413081ad234102d6013824680171d3c311800a816316441044003825e4614001817505ea04bc1a48015024e0fcc058858b0952185405a859b021e1bb411d86a7108a1a4c1cc8e08816b12a405881270b1643dc0018f6907e2063c1dc83930fe20bc2058c12707d6000c0ba82f5025e0d2400a8095011a073c34784a90c2a05f40b993bd061a043405880b510961e9c8f6862311f61c5a0bec4a9012a0fc41f98185029a1ebc4a7839b0d8a204c01d8914824f000c0ba82f5025e0d2400a81270952042c30a81a702fa166c08786ed04761a9c3498399083621620bec1a7024e042c001817505ea063c0be83a107c6239a0d3c00302ea0bd4093810b034e137442c82f111521fc20d3c3ed031e05f608582f1001a20da093c00302ea0bd40978349039e12a4093861502fa062488484f3177a109c9df81a71bea14ea0d3d1b30c461bb4422417d8c2a049c27484df0c4605f48d98df511f6009c41c417d839e219c98a829110b105d6097918f02a3042c05c412f80060be46e9842e8007000c8c28003002a04bc29a83ed07e20ebc1d083ad07c605d4984834d02fa05442cc810f028a1bac43d869303e215620a8cdc30216247c42c82f1113e43f40a8417d83a220448848427277d05d6452812e82931ebc0c3412f8006128400a812f26120524271921f0b32166c08781450dd612cc27381a310f619ac332869303e24cec14880130b160a7a0a4c003094204bc98480150292042c5de81d109ca459435f8175004a4ef41869105051a0e720bad1950236085a0a4c623000612840979309002a05240ba83f30b16467c133817c82eb000c250812f2612069c1fb801510b2111c10b919300fe0a0c535802b02e9069e00a8003094204bc98486230292135c221824102fb247c4c6892282930744272916510222e8c0c286bf012a05240a687af052207bc167412f82fa138c90f810f0dd612cc27381a7025e042c133898d132d05f631180b902160744272817d004a055e0ab810c82fb195c809400382fa000c1f683f107424efc3e584a90216442c07384931c12061c36386cf0da6073c21888a4800705f4001810a853f15ac29d8395077208042ac40af86720cb41908a4e8007000c8f6817d076605e40468173004a0a7c00183b302fa05e4046802509d2043c057838d129d02be93a9013116e4be43f380af260d0ece00191ed000613a4884810f02fa0ecc17982170fb624321d9c4e92216051480980e9116e40cc97c85d7100208741d9844194d6084a001c17d0006042a1cec1e912e6079214fc01505e60d34347829f09524ef49ad861511661e7214fc2f303d24ef43cd400382fa0a7c04680250006188c00a844105ce016c31384a926b61a241ce839311f511060bc8173004a125417993bd26b622d214fc0030c4605f410b829f05ce016c5de8b7902350a7e10b85851036000c311817d05e60a7c1fb919300fe1ffc0a681e909521e74a4280e906161cc457585b6853f137c2548bbd23664bb414f876a873b124c147c6bf23b90a36196832106762caa0bad19300fe1ffc9a19479003a0e5c98040038c4605f480980e900b6383c001817509f643dc10983f702f7160c40d417582fa404c311805b1c1e000c61e80e902ea1bd425487310c2a241410941758eda0e749799266800703a408584a9021a05d40bd84df1162049c0de88a9000505f629083ed07420f8c146810f114a21640be82f306921bb44358854851b148425485350c46515c15c8dc311d222941738859051e110414648e98dea2294179834d24491486474834901720b9c2908909021e1bb4435885510b124560c48095030a1ebc1cd83b89213188c29088e901720b9c47e89018692073c0c281ad029a10ec42c4521895223a405c82e70a4223f6013811390b24514407811314e203fc76482a91d6914861f983e7069213a40c081cf0c4648142908c2911f7214c39288f5804e0cec7e148e991d202e417988f507d621640be90fd075250d247ac02703124df459248e9804e12a447a88e9124523d61ab83f307ce13a40c0920512460cec42948e986720cb452d48e790b205f60be84a891cb039424948dd87520e9c10948cfa20e413a465c331208d23268c98216917f16147b9925a917b080c10083bc8b8b17141e448b792e610ba123cfc3048e39e2448c8911e7913662c2925b246214847b940f1851e0a34078919689671bac26c84b284bb0974918473f8e7e) (ReplayFast.packedGroup 6 0x480c07340d5808202d430c803700be080410383a90c72129c322802701c604f410f80d502164ef49ad84e9037e251210fcb212602335c976859b0532085ca3d8220827b209c9de835681c7010401b8201016a0bac17684a7004e19141d48619040e188c071886c81cf22442dc896281c7188c02f8839027a4c0466b8a6b25da038c10f93bd01ce0c3c14681e4843f0c4434840e386f61dc451485eb01c6310a09ecb2110a617a447a40b5808200dc09e83a9043e13ec37584fd0d4202d210fc037027a0ea4020805f1032009c0d8853325ca3eec14b8f92827b010401b8201040e0ed4254821f0a66345c34d86a125ca46142fb93090b9204f210fc041006e081c00183b483f322fc10b41b19ffe06c415693bd1d8104762b883bd094a0ee4175820d0fa64de4154804700c61a9201bc041043e15c41dc83bd094a18e4325864505d60bb4984820d0fa600dc08e9379008e46dc03183e7079e171434c802709c207e210fc041002a003c2998d170d360a4c45e821f0bee4b94142c51f0b9a04ec38781a3277508ce1198cd8843f003c68b869b002a010414983bd076e4da427e829b0a6617dc01385cd0a3e22f42c982d105e6087c142429b9a2e1a5434d834905ce47b414d85cf10320da608589b885371cb42564293801e345c34d93690a660a4c273933d0a0617dc972810b0342173401391a105360c1c0c687f706970a5c758429ba21e014a149c00f1a2e1a5434d8533002a12a42fb92e50a3e17242e6829b05e60a4c3be875d10f50a6e0078533095217dc2e685c925ca345c34d9369004e47b4117810b07260a6c5908617060e0ce40c642c3804e224c10642a984060ee43bb88d4853333641548d08837f0df43b885eb053206fc22a837326c23d3214cc60306e64d847a842859f923eec7fc8ff1050a1154887429390ae12a417982c3092508be1b18863095107e65a1832d03c9063e1c9840481b7264c3a18b54806f235401b820c80df005400e83b3012d0106006818f0082193432186370c9201bc06d8dd30b7e10f40c780410c921934321863700de4f1c0c7804101b6374c321864d0c6e192403792030b7e2af206dc18f002a010432686430c6e192403787970b7e036c08584e916a1036e17484b880df14b440d862311de370c2c188c106920d3c1a581f9045e0a644b983691a122f346568ce90062362c037876f0dee036c149829d19a10dfe1e385f88083063c0208645001a0ef20cbc34506fe181c2cd8196808300340c78041077a129425385210a96042c55e8dd309d214122a5cabd0a96111c42c454b804e203a290c041284a063c17483bd094e010425cd1ed11f901060068040845b11b422a8ff6808301040c783b90c32374c25c4041831e0ef432591df031e0ba41de864b094e12941dc86190a422c4c0208b111e4e0fa2020c74f0fe20e7c116804114223c9a290d1dd07e625ac05f8339146d14169be86e916a23aac332866b163a30f4270c5010ca2079225cc561103a1e220c7c00d09f6003c29980150a0a138425c818f0ff5141627d8505284a0be2282c3b9001e152c29982f9230a4b9425483930fe20a6a27dcd17001d13ce590835685030ce419d8a3c8323184c0c84197802a0a020c7c349032e063a1aac8530bc62c8208ec241023a0ee213ec27d06a903160628ad689ab01dc3c0819083ff141c0ff44b387421062233cae3166d117e7d88eb508de3ef2218cfbd210616ec84a411d823a2352213c10d26b623921c8cbbd26b60e4220dcff308b64012201c25908050f36849908908be3ba20bac175164104f609e879c878b15c432a43b38f5e03da1cec0b9187a404a099c6ad02650e2e24a83cc869b0054562414b888e052a1a1c2e514a90c5e30888a2846f1b8411b42f7923624d2178c1ad110509762c4825c85b3077c469426183ba14120fbc3f103ed0816288867283270dac3974157804e064a064c0270191052e0798316829319dc538400f8006003c006814907e2152a0a4c003002a052c29a83ed07060f8c0ab91710292009c54788c3042e20646e18261028a448c43f83711641055e0a58535001e000c006807305a2164c17b8dd30716087c547414b8006003c006854a82930d240e782d8801f003c0a583f10a6a02d400185930716042c05c82f1092e21640a482e71032451401387e306e20e720a4c0b9112e125c1798027043d003e0a583f1016a06240018c9d070600543e5810d001e03a40a481cf02ae0bcc89b83b282af055c0c4414b829602d400185930686162c87b820522e202e417388fc840b02e444b849705e60f144c6821f17e608121a1c14b016a000c2c98c9d012a0d0c8ee91ed231e1afc31182e7069a4d6c02d88710767206430e434d8b26000c05a814b068647b431189008687025464e834d05a20bcc013821f1f760aa47ff421f9032511c1a1414b8006052c10f91710b820b9c08588fc843f02d41fb80030b8222f410f84fd09fe1b040d282650ffe085a10fc5c105e6000c45e814b016a0fdc00a8a8f043e081c1da810b10320f14178839d87262c8210fc583077a14b4123881b050a23220a5c0b507ee160c001910903120e741a481cf23da061c213881b0296087a1cec0b5221644240018c9d0b2617041688a8f10324804013834386864c0c42f8b208687320441e85a116c620cc50542d9a212))))) (q (q (q (ReplayFast.packedGroup 6 0x161440d8dc30a6a194424a802f055b0fcc1a4402f869e02dc7e5900506fa1de438680610bae45747168ad322d6013c156802f00da120c5544657929e50f2328c585103612ec1a7864b041e01842eb80c486231204188464fa5e6034a325c78b09774bcc1a4420f80c223b434d86950976083c299858503ba3254368852b00ee034428d85cf11f222fa25dc5331b86083c93d869b0d2a190c299858503ba325441f86d1040614ac91785cf0b92022c04886a305e5083e2998dc303ba083c06992f3129e05aca318714841f14cc6e1820f0d361a549268c950b0a077428d83c90f2a09842a988d6869b029c1a6420f83ba14cc37485850d2a135403b850700c24bcc0d8822700262b9c10782eb0975083e10784ba8af71bac250857a81931b7c064417183920cbc8e4817089932c8442984c91056213c5b941b784da2232060c069018206dc78740d98f460364039443d804e3b221d9c03326f64d8a1c7c02705ee174c40f4183835a06940c141b78ef61be40198401036e0e3a1c8c5cd08790b26344821e835f46dc1644045803a01143448c8d035d0b7616e83b30721192606d833510a5116e22d88cf20c1116e324905908b64132324d10708ae4122323cb5b172118e631c87451f9118e622a84611fe118de0bf86aa8c6b49c4a0384f88c571afc36386cf0acd130e26191b28c530fc40204233804e4dbc11946218dae1b0436789048c2b02d422346138c2611bc2348ff88c273b042308ec28477005411d87f08c23131c4328ace80f301e412e811d01b1181e20b825d0831180e3238635120917e629a83bc8baf03d410945c5a4f60be20aac5d302a903262d18595019116ee32c848a8b7314cc15c94570ce2345a2d9c0c12469164630580508b1b226c491456d812612ea2b3c3c906ee4a4c35744238ada108c4e5422b8e2a08aa181c30306b5090e00a8242883719ac354407d93e201f2116c809045a106a2afc20b0019155e11482230a2e16241a784f88a9b00543d8910a8923191497241af8922123435f86c70986200a0aac1af02a914e6109807289c3138429c44dd8bba1952258c1d30603029c26e41398392126c2ff82e518a103861e2806b801a01ca000c2e50dc617fc24d85a30136071c1a3811909e21aec6b887650ed21d8438c87ab033e1ccc09c932d00d612c407083010001152e26394808a8b128c8b8453989420e4c29c887d0839148646d936289c30e4c36086cf09422c021e1c3c500e50d2691784ba803300640e983490ea606b41e1869e89bb003406b44bb801a034a1e1c3c3001a454a00cc0250042034a004c009003204321eac3d50975090e3cb8242818b031455e4493840200321dbc4db26710d5e1e482c110a9010e12c804284c714ac1318578858713a40c4429987da05f2117c357137a431a071c1ad01c5058627486aa8277024c08540f5a45e024c08580f4823b163411340f5823a15c408e80f5245e14b410183f307e205f40b5895325e615ac117813b05ce49ec3118690827702dc42c880d04ce009c887829881eb48bc08e80150406022c04881610ad627a4161813b03a60d8c8a786bf0e56124c1db9155135e03d442c449387461244249413b81260bcc2708521123e1aac26e813b092d148605b8027053113861d18caf0927206449242c393d205ac0b080910116005410183a7150a007416181d306c6457435f84a9092603d413b870085870bcc44482830f350a667d88f31246a38aa0b0c09103aa461406b915b02d60a64179415f82c239440af41619dd23a240b0908e82771254179813b103109c642084d2823b0474069413b8c5604ea0a6c277029a4d9208ec09304e20b0c270811c85870b0c13844e187e20fbc35542c3841a49ec87e885884e3216413881d305ce0d8c8ae914f041a05ac35e939105e20c52138c8590586247c10689e910ee43f450d8271077a0fc408f81bb092d0b0e16186390c960bac42c85210a8a235410681eb09c216bc3f54545923e0fc41f7811f1b25148616182eb261114162a680d289e71d3c6e1822e89c317148fa44d389420e7a25cc2bd02a9120e3738a5680f70afc03d81bc88ef11dc3a788a088bb009c75a444b95d612a221ec4830e910ece342868720150e46801868320090d5e2a085451ea90c46225839e861f1904423430996c21952162c5370c7e2dec16242b78ace293406c42a99d6a3ee422e8fb0853718a489d4299802a1c04395827705064d92149c5b5056e3032142d03d208e116c81b41db83b6011c00e422f802a229a043c50d010d088600a869316a101ee03d83090f3210ea10fc605092506fe2e780f0836322fc6e141978d8e1af40f1413d8b6619ea073c7190f564884709941c80b70c0c02d81c71325038e0d980f7015903560e084d280b70c0c4ff4041802a010401b82070402016c06a80e301ce0ed41cc86fb0b3201da073c5331a2e4b942fb869b0509038e06a802700b6010401b805f040e0054007860906ce193c377847f0722480c27940d580b6010401b82010752129425080d500b6129400140d58a66345c97285f70d361e6c2e485cd045d02d665787c080b7010401b805f0402081c05a861905d60bb406a83b5004e016c5a58bf3123e1e2202dc027002a016c1a286e9032e14cc319869506fe3254119405b8c32188c663886d03621e1c19681e500b6) (ReplayFast.packedGroup 6 0x2442145d2710ab20a2a001c4e30dd6000c22b86a90cce19ac2bc919307f5115e27186eb00560ebc27e400389c61bac22b8003032e1c0222bc6a907e2085a0dbc457036e3b6c21e4003a49a138c37585d909fa16fc00145e581fe0504042897e8bb3138c35540379c8210f401b8e2088af06dc446843d08ae3c4a1a7c10b08b908ce119834e81db08cc076428b84660a2a1c8c2330721175e119862a8ba708cc3014045846601122ddc2330ea516e611986348acf08cc2b345b7846616e22d6c2330b750f5611983d48a9b08cc2a640f5846603d2131c23304c50d5e119835680f708cc03d415584660552162c23305890dfe119837e89b308cc26c45a584661ad22bec233107d15ee119862c84e708cc1394575846615f22b9c233130107ce11981f2895b08cc256443b846610ea2b4c23311dd06a611981a8832f08cc0cb456384662dea1ecc23307b105de11981768ac308cc4cf454f8466234228dc2330ce110ae119842a8a2f08cc28d4275846609d2289c2330a9d0dde11983768a0f08cc42a44f984661ff227ac2330e1512ee1198706896708cc36c449f84661b42241c23309f111ee11984f488eb08cc23d4449846611d21e4c233079106f611981bc878f024c1f58dd31f363e8c49092f32246158427387f086db084c0a4c86102910c065c68b99168a144c5394149833601ca063c149264a031c5c542f18c3604f2165d19f046651ac38e42b781e2473a11cc23304710a0e38a91f484d738c40948ec681b308cc06c405580aa003212ec06111f1001e00382830595015e02b889484b708cc296863b0c5e15a41e3807711dd088e98087ff0c0d04760308ca0821300a438840bf846602fa008c15b05be03fc4dd8010814b0d041a38ae0814700a401283fc80f3021451c404f8e5a1f82018c23300621c0422280a7019602a412e80a3023a042403c80a70e02028c02781ad04d5013e0538701088a028c1788223014a013a03cc51f00f20822084c2330a1e145c2b982b7021101e603c929501e9013e04888788063009c065893b04661c042228517004e032c05380a3034a06b421f8449009e00cc0188fd71e760c04109827304b643f4533404f804e1c0421f84491fda02dc027836d0e09112601380cb04923edc12484450a2e009c05380a3034a06b405b85b511c2505c5338fb31e620c044718212887f009c80382491f7d0db611986f90e02111428f850f0a2e15d405387ff004e029406580a9034a06b405b804f0e121c343ee87790fb20db421f8fe118723f5c1cf83a11ffa11241b98f3b06020bc42eb8273285644da224c6190c3e4a4c805443f888a147c2878575014e029406580a3016e16d447085650b2e08cc30c80270cf217942f985d727163cf21b6c37d1f9a16d42cb85650cf2179430c85f31f9d0bde1b6806926cd08ce11982f6881f17349af440389024e72056c0ad08310f7e30289ae87af009c7df426d9c5604ac7dd41b7836e09b4238845921c90e5e8c987ff093e1cd20c9c4010aee064a1c7c4e709510afe7cd842f111e0a8c9e68eb4818300cc06042938aee0a4a145c52b0d260f1c35440ed8356068c0d980ed057e465c1454055846601520f1c51f03c50c061808b5284570774115430d80c20ef2144c2eb001900fe01f840284fb01843e74097804a025c0bc823310e509ce3ac821284e309f42d6425b9042084a123c66d07ad0026004830c840b1f4c10941f38a6e1ac20f1c527040904be00a866e8237077c37e4111802a0f7a038c53300e104263d18072817f1694113407f8052447203ec56f10b500ae3758247192a00bc253802b0d8e078c001402b89c600ac08d84e70a92253c99e802f015e02fc466845c809304bc024843d08b23a6a024c45708e2393a01bc4571c3d00ae90f81a309c64cf43758247094e096c2cd84e7192a00bc2c281dd00920f8c01b83b90a9e098403e859b192a1bac12d804907c60ee42a7826107d601fc90f81a30342138c27381110b6e103c1cb85d3021603dc01588808093487c0d284e30dd6091c253825b0b363254017827107ee12cc02487c50d4d012612384e3005e096c13883f707420e0c90f81a50966068c37584a709ce32540ee821d04e6042400e804903e6381c28383c90af617241c74273848e487c0d084a70b36468401782890bee000a138c4e725e601d44038783224609c41dc425b89c61bac2cd8247192a00bc253921f075a01040d086570cd61b4435a826104b6245c97988f90ac5096e2cd8c950dd6138c1d686570cd61b44130921f0346068499e83a7094e139c2c281dd0ffe01fc1f593010b6e01f650385d9004e0b1c085807c848f2fcc2c2881b048d00be030802e841f14b42fc402f84b649ec12d859b0c9e16142228273192a00bc10781dd069e01cc06b81a1041207ac0f68261245e253c03a809111e646821a7c0f505dd09ce12d80d70342034c0ee859b041e4bcc4a78075012251ec13982830891096e2c2881b005e091e2fc8dc2805f00bc25d81f780c245ca017c02709760d3c107858503ba0d2403a806113d200bc07a80b111ba084c0f5852d0ae2091c04884a9003a10fc10f402f83ba12ec1a7802f0692253c03a83f100c205ac33584830122192c12d8651077207dc02382d904e519463d188128c9712ec1a4820f005e51ec4a944838b3600be25d864b041e)) (q (ReplayFast.packedGroup 6 0x47b40838dd3125647b4037800d021e01cc17c86e9020e09a401e863309ce07b41e487f1258a089438041ed820e4ba2087c02723da00f40379321020e13b408386e9021e13a420d410f80de47b401e932109ce444415f4107807a1a5434d86a100de00548f681ed0312442c08382ef05f21f5c46086b700ee34ac08792e3279a4cea083c03d0d4207b40c4806f001a14cc34a869b002a01cc2b38bbd0afe041c26a8b9c820f07b403791ed020d07b603791ed060e07b40ae83c683db01bc006830700e600f429986950d3600542f686310c820fc41bf83b8833f1a5434d85a483233b1c124845c82c306e416b8fa905f63e845978fa48247082c109803b03fd01be01e81230a661a84134801500de062488582170b0a05842e7910d01d20984038860f277e154402082cc82c3048c2c292e7177a08a2037c03d02461a5434d826923da139c0b0806f032205e40b9819f0a9e0fc400a8041083e082c12d80fc832306440cfc03d024609a400a83f10a46023404a8041033d07ae2e78052833f1d7c15a8238832300f40b09275004e02ae647805280df058493a803d02461a84134806f02c200f40918533004a0a1c0c8406f8a6600545d1823f224202ac38a81eb011a02542e685cf00dd064601e91ed03220bcc4f8841e832314cc34a869b002a166426a4161807a048c29986950d3600548f692f3129e161426a92e70b9e098413181ed03222c1a032c06524ed0516032819e824f019437f4123824e13a4091814500ea06220a2c08d21b1048e3808123004e049c974803d23da139c11486672526158c37486d50a0e1b2c4fc412389d24ba401e91ed24ea106c1c6891100ea1ba4949822702464aa44f88434824f13a4974803d23da2ef4093814525261c04114822702460e320a2c03d002a1ba42f786330836155c3804127824e13a4488870102f20e349474127977a13a400a84e70f9600a445292fb1176249440c86e90ae20f349388ca880cf11ec2b9405380a6019c1a5410fa4ea2ef4976405183f2244201ec10f09d200f413486ab028a003c2b880508247069498d8264821f048c08782c282470c1c0b0410f82c2043c13483ed07e2085c0078b51177a260a087c269008100f62e0803d09d2043a01ed1ed05f21ba421c82ef0fae19ac2ba81610c1600f40d18179059e085c0fc81f50b1d00f60b0859b23da0be4374843905de1f5c335857502c2182c27c8269002a08842518127059e07e40d98123004a023401e44a383ea11ae31481f88873163413491ed1ba5107e0138554860f09a431441b98ff206e418343cd80e615c429c435b8a823cca19ac44f1f71023e0758025223a00540b98179011e1cac09281bc85e314cc34d85990a2614aa162c19728ae0ddc68b42b389461bbc4164065804e0192141c45d08d60f3213ac1cb289104e635f898e814b009c05289eb0bf204e209ec10b0ad504e616f8ae0814b2bdc09c8ae12842029209cc0a515ee00cc4ba89eb038e0cb41a987690a9627ac09c8a41014a129c39394bb09ae21d457a4139904a0292073c3ed008102964f580a5006609d45708afb15ee139c57e826f241a12845798ea30271029657b8a41050627ac0528afd15f209d4570803312ea10e43b281cb0566156c57d800317e6125425080e715e5029657c827515c200cc4ba84390ec61fb43b081cb04de029457d86e3066e2bdc15982c50f422bbc2708b6515e62bd427885ff0272133409e9256858b00cc4ba8af7066e072c37184d70a162bd427782f1083d0ace57c827515c200cc4ba84390eca1fcc57d86e323e2525457784e115e50a0e13a8ae105c22bea13ac9eb15ee2bec379914715120b9c56f91712426459424a8afd056629020fbc4cb142500ce0198abd006607dc544426980c24c1212fc03101ad097672a834e80bb018413440338af20264019825d004e097c02e827504060a0c322830c850707a4a09427580ba097c0f6853704ea0a0c38a852b058a4a4a13ac53700ba097c0f481ed06a209d48fa82c505e509d62e5851f00ba097c0f483510d8216bc70382f309aa1bec380425f80ba0184106852f0c864b9405389530d9248bc055816b0625095635485f480bb181c168825503d2017212ec57900660184013878b02160cb407a898a84ab0b7c16989f2834f0ccc0d3424d8ee609d202ec0a712a6097412f4033804e00cc2bc8af90dce27ac0e4824d23fa2bdc3b187ed273e017492684c715ea095457e424d865a15e2019c60315f22bec126855d004e2bdc2bc8af90dce27ac0e482e506b61d9444e80b703aa493457e8595066a142c8ed84ff0d8212542508af309e2039c01983a10b421ee4577450b898e135c92b8af480670724172835b0eca1eac38c87610682126c2ff81392442507439985df00661974285424d93d615e457d82e515f21b9c0e4802706b61d943f9949515ee14c492685a115fa2be42bc80270b2a0932301c6030af227ac16f80270c0f0cb47cd46038af201841a88099040603d432192930a5e4b94179857d93d2241a2bcc57d0af217e68c28af68afb15e40e9806122b5037606e8b968af32b843c58a5902162f9c2b5c33908b914c629884e11562510c57745319572510c579448b89424cda22bc4570ad6190c29883a30006122a2acd0d9044622b2245c0151222166429585c90b9a122c18d44578afa) (q (ReplayFast.packedGroup 6 0x996085823b807a0aaa117c6310c7a15a20fec23b03bd0746252839e8327158c03b418583a213940c2418983123eea056c417015a03a42ed41899f3618947df412d804e077a01cc039006a009c7cd842d111d00e601a8039017214dc972803503cd02d620284190b9a173c071403988ba00d41d283af0762122401c94bb045e02d41f883e3082e062205ac3b1074a00d422e822f075e00e4a5d80230caa14dc8c6848900c202d41f28417032600f490e872909924104096908e816b1224a5d8655002a0fec05a8189083a221c1e881ad03661e0448783088313062422e819380c2185c14b8b20816b08bc22e4039875e0ec401a8655091211741d2806107da0fbc1f08417016a2d2c26f803903fa4fa414a8193045f0a8c81d41939642114c4e940b588ba0ec40c94035876200d4085845d016a064e1f68192816b0ec401a80b5075e11740c983f1045d07ae01381ea845f0184a5d822f05da237c18a8431151e39a423285d0845f009c7dd8fbd08ca2af20c9c11f11bd06062b0859c806b124c01e8181006a0fc409d8188806b06041d880b5075e2d2c1d2811f006a2e8c0fe81bb124900d61d8811f016a0e941d78023277a4d740cc81bb210241dc80c909113a63d0c11790890b8e00d40c983e520f906061d8803d016a0ebc5a583a500c20fb408f800d05da0a0c0c0935d02fe0992141c7b307de09960cc81bb13a5060622e858d06ce213413283ef030104e62108ba4816b0e941d783b1004604e414193bd016a206493984968507008c1d883af074a04e400a828326ba2ef408588bb06e72064158c03d10b90a0e01183b1075e0e9409c801510b214dc949942b0b5a20644dc413980c2012c073917105e6047c2498caf0272117446f803d0bea0a0c42c4139821604e40044283a77a18542c68283102e2e5c5c386e516890a9630b829782021ca214ace870496422a0f3c45d05462d3a0efc3ff00ca00a40f3841a817b00f40854065925602f47f48fc506fa0f2c1e9837b0ee217ac3ba87df1fd63f9c677859303be3fbc1bf861f0a7a14fc28485650cfe19f403241df83be3e440f3c2971f6d077e1c6853306fa3f141e58feb06f61dc42f5876f223e077c2e783c1221a3cd4158837303ce18647e885f3032e0bc205ec92b08723e8c15282951fde02f47c8443987963fac1e98fc506fa0dec3b885eb125610e479a8493077910e61e9854306e60dfc30c93691fdd0df61e98fe708723f144b08461089e3fa47f2837d07a610e44b08fe71f8a113c7f2846119663fa221cc3d31fce10e47f7846308a23fa47f283ed1796231a21cc4391fca01fc3d9443987a63f9c2268fe907da0fbc46343cb90720e347db82971f2203a4418803d21ee230a03fc03d00fd0df63d28fdb1fda15dc9ac84ab06fa1dbc3bd83cb00d22f2c73644138a6e50aa1e9c83907a6104c75e441ba77a3e42209c38d078f042c01e8cb0871b3e8c1508fb686ff17747e28fe712c20dec30f92a686f31a8412d8d16858f4df48d9822c8267166c00a813306f20b1c2024379a60204cc2e7846a858f0f8c0204133a96616640c685ed026506362cd818b8b3200542d3852b0316098a099d30112e61a84111859b0b9e390c0c685a9083206cc1638133222225ea0c6c223260225cc34d86a10b360f8c1f58e430b9a00f4020837922b202bc7de8f9b031a108a1bcc5cf0082068c163837913e222ba1bcc0412965098e34a826286af3014421413b8276010429a8dc3042e18a409dc13b06910d362b88590869723fc26943298c2e0ccc06d432782162f9c143431989d21a840a84315919a2f9c13d88de85f70ec41d6807281e703cc96741a7834e0c9a170c1970d3613d417840e785c20bec07384fd0dd60b32073c2fb01ce0b865f982fb05c20c5432a84fa862b0b8418a85c3062a0b842af431597e60b8429c803b0c460c5437792e0862b26542c1853328ae0b8427e912b0ad20fb40d28d17161e0ed2183c6eb0d4213f2170c2e105f70ab420942e185c20bec1f680410ae201aa170cbf305c10bee5f9948105c3188c8f5800e859f14b410942cd80820fb4a4084fa858710845b342c19642127498142bd804e38a2148c57100e50a1e0138eb284c71a6c1e442618bea492c085843c847f17a421e419d89320672055c0ab0b1906be89d839f0aa606ba11ac03d0be9089e4f382e5155d089612b81e10d6508862cd8599049907fe7c382351d41059607a8208815302a4053847482ab184c75b84651f9103c624084bc81db01d405d40cd819a28cc1918a9c819b0cbc18c407ba4f601ec29785ef01d901ee03d80cd0b9e19ac9ec834d0522004c932870081db018406540cd83fe01ec2e786a900c2528c2488504819743f4194407b80f606842e781df0d361a5401780f1062a0b0415e835706fe1cb493d8349019a089203dd27b0b9e077c110807b0d361a5401781550af603b416082bd11320dfc1e4854702ca06f41a480cb044b083499083ba82cb00bc0d6843b01ae0de4006407b8b9e1c0403d84450ac617da03dc07b02c908861a680a7097107fe37492e482ab077c2d380a902a9043e2fb860b05d6043c18441f9804e06e20fac3d1080907b698182e101b5043e2b89294813312542ea406f84a2026438a4005800a30da01ed1ed00de0034087807305f200f40fa866b03da146a0fac06f04d2) (ReplayFast.packedGroup 6 0xbe01780150dd216642cd805d00aa01845b4824d032e144c494402f807a017445c8055005e033a054c38303c63832017c2ad10de12a400a80a9005e031405b83a10216099c21140c5802a12a402e80c5125d00be06880a9002a0174156886f095216642cd802f2276031405b83a10732116c295871f034e009c7cd40c580aa018422580c516110346156886f00aa01840688ca10895034602e82ad10de12a4054801500aa018405b83a108b600cc128937704222af205bc5990b36015403083b9043e0fc44a340a980ba0ab443784a90b32166c00a860508f20154030802f04c6042c2fb85cd0b9e390c057913b08ba27c482090431c6a40f47b3845901be00cc12882190eba0dac81c407b894a195202ec0a900f6018402e80f5004e49341a483f307e21e1455e40a9807a01ee030805d01ea15b402a806100ba0d241f883bd07720fac04180f5055a04ec054807b004e02dc08980d104a24c8c7e58e2d246a3ce2089c5150c461d3c2c982b928ae0f6c215831102ba099c077cabf146a2b0c4ed8abb0dc6070436640d18276188c02e805500c214d410783b919fa0efa054c061286e0154030805d0a2a03141dc80f5004e04ec05483e8818b14d41f883e307da034203dc51500aa0184263807b018a0ee429a83f107c6034690c8476818b01ec030805d01ea0314054c74f01ce07545b2834a80f7131c3a7806100aa031c07381d523b60d2436083eb07e2094c1a583b880bb0344322805d0b6e0054350886f00f61a5434d853300aa01842cc811d0772144c17882e10b9212a4054875d01de10c2068c055019f0184a3a405d80aa0184a3a85b70d4221bc03d80610c8a017411c85cd05f20bd4254915d12f901762db80610c8a005403d85330b3215f417a4055802a017408986430bea034403d927b05e601740308599019e0152089c05d00c203d4259881b00ba018407a80d1096600540bb947b069103462e2805d869201740498091053d01761a483eb022622e400a82ad005e1a6c01e8695093e019c08583f123561cb4013807700ba022c06885cd0b9e390c15a938d02c1044e030852d022605ac27941138c42206c08986230739044e2c0851f08f64b8206cc125128e09f432d40718a6601c42ce405780ae2b2a056c5710d7a1b0400680d8814f1284906404f8046160c01d881b076a0ee420c803b008202e201dc3e30047105c01185350531008e00a80410046013c00740238a22188c18c817c803b2a6440a802300760072047d3fd09690236013858c8113467c2238a4480cb278c5558a3912862b6a02ac2030ade241a01ac03d0e45006603287370032019400a8025006a02349ad8a1a806b015401a8025277a0064122836f0c3901560bc8035001a019400c8025007a1c8c321863326b616ec69582ef10e200240fd825915260eea01ac065003205fc0bc802526b616ec5de810d16de022401e87230c8601540478629006a0ed428e8dd4806b00949de8537006a1d34146408f80ca05e401285bb011200f4391864300324d6c0868b6f011e45a41dd408f80ca05e4044803d0e46190c0b9827280ab00540b9817900aa029c1394089977a0054044805501e9022600c8065004a4d6c0868b6f02f216ec17593bd048a05cc168805b0112023c590861d016606ec3c3826f23222c5c5c287650ae21d4459c87ad06262cc2047c08900320194012935b02f216ec9de824502fe05cc0b183f10c6e02b42b88b39193e023c059820506ce0482056c207006a2ce4189828c811300949de862680cb00949ad8025277a0064122806505e6026415840658032091401293bd06e6009414788708033006404484a902f200942dd8065277a459435f86f3220a0bcc00491130e0102260bf8173268a006403286450c6e00949de801502fe209404483e507420e04089841b015a009c0ef808f89921402044c06502fe0fd43268025277a05e404485bb1a56023c1d483970e01023e1dc824108220742044c17900ca05fc1fa88250c8a18dc3268025004e003416e83d30772214c20885ba80cb05fc0b993450c5100661e3801502fe05cc0bc8025277a01941ec808f011201540de80f5014e00644be823280cb05cc01293bd00ca09dc314870080cb00949de84a5086218a4250803d078e05fc0bc802506c6009c35f82dd290a109c42983a100c90236046868888631df4179441d80a620c42c6441b822612fa14bcb9116c647c45a141dd8dd20a5a0c9c1dd03250d36175834c87b3068c20d41e38c1a078a003c013000d0ece1ec852a86d70dac1d9417185be05c220dc1b30a990e460d983908833042c01e802108324ef437d901288330ebc02043bf84ce00ca19bc6230e9e2aca197d17b1ccd057656a815d066e2b540ae86f3065e25bc2458ac915822b648b285bd14760efc568432f95b22b540ae832f066f484c56e432f816e19e42ca8ad502ba1bcc8a3802722ca2b0408589e514760b340808ec682bb2ab456a832f09ce057417c8add0bea492c465432f955a28ec197810b08ba27044f242fd9a720cdc94382fc880b097c06943ff894e039a127c333010a093a1f0c4a101cd0f0603a8806871b14dc248437f88e611a4143437d85460dee150845c862b18e47f98ff9089e3f2a155c571077909ee5c8827b16850a5e2f784d4852b1ba441d83c885070fdc1fc831909d5)))) (q (q (ReplayFast.packedGroup 6 0x2e1c24d8d628103023c03287e905da020416891471721023e04792131721023e5cc80dd0bea23d2040c10b11be0a1a019c057010207340498033029e137c0c34081968a29cc199825d142900ce1348033249a2e42019cb8d14e605045a283330066009c50a81c9068e2e641808237011e13343b4876124ae1c9c3a0823d23a249a407d82f7022a027c0a2405783a600bc028c061080901160e98404808315c417688ea800b04b4020802f07c614d400a81210226001402283ed0706014431182b90b6e04ec45581b71642013c891805701c6238c97e4051808a01040178535002a0484089859900a20bac1768571007a0d1447880ef0216076401384d9024901fe099803a80a300bc3148045000a048418d404580820e8424a8005005e0f8c0908113008a008c59084a9004e0b4417582ed0e52016c06d8103065a0d4c3b2871927ca04d2022c00502423052002c041005e0f8c29a8015024201fc0028045074224b439493031642040c1c185e700a217d42eb803d084e15ac30b4051887a02f409d404580fe010401783e30a6a0054090804502a22c841f68383036e04ec43885990c090116017862900fe44dc00280410a6a04842fa83ed007a042c179802700a1001603f8041005e0f8c29a8015024212945b7819914360c5c1c981ab034606cc59083ed07060fc40228005089202040db81931b8501fe020802f07c614d409081130f96037c176807f0b6e173401e813880ff010406f84a5005e0fb4090802707c6054403f8b2081bf01043e5802f07c60484209815126062c842f3843d02061ca203fc04106e201fc06f41518726008a09cc015031e04b439483290c2e2c84080845c824b163402981bf0b6d0486017804100060b3208ec0e7094e003a05fc585017d044e08980e7094e01041f6933d05f1044e0968113005e009c0208535002a0fc41c183ed042e4bb40d8801303fa1fc42d385cf02f9044e017804107c62dd2078c0af0cd6247a06ac0d5122503be34a81dc81a306d47b5400b80160344176802f22e201041f6802703be1fc455e80df007a16640d4810b06e1037e09d85b706e1034600580d10b3645c402083f107da00f4085802f004e077c0208a8f103201441b88b21072600ea028c1df007a00bc972804d08660144962861681a3002c8b8802f00820fc429a83ed1a2e04ec0138dc306e2077c5908b93009e0e4c806891880170d7400581cf0215002e03581a5296602e403c85331a2e065c00586f10d3a048a067c72d091102de30981551f9501e62b88d17002a0de403c94b3016e033c068872d004e17342e781b9084627e2068c5711a2e1a6c2b940cf8ae202f468b40b78ae200bc68b807929661a6c1d183ad07620c1c10480b7004e07cc09983cb1c0e07b420f40b79a2e1a6c00a857303d61cb203cc0b700810196032896d157e278c0e380cf0206037c54b8a6102ba2b4c3778079067a0cc451c91dd155501e656980d1155601e451c84e501a22aac06789e3157e037c54b8ad300ca25b40e3810314c214a40ae40d1819e278c55f80df152e045c16a8ad300ca25b40e3810314c205741a886e10226295c1778a39092a4cfc26380d081bf033c55f85e913c6040c032896d038e037c0778aab0dc24c3c16f87650e960abc13f80f102ba0be43c6913b158d03c655f89e3019e037c0778aab022628e456984a701e1044e16f85e9261e1da439384cf0cc6092c4b240f195a61bbc4f180cf01de2aac98787630fda037c55f85e9267e0edc30840ef95a6075c1b2806513c62afc06785e90cf217d44b681c702ba1b743c68ac7093a037c56984a12125037e19d80ce81a3033c4f18abf00ca25b40e387c715a61d8c3f687650f56410426d8acf10ca1774159819d158d033e56d803d1472278c19c825c80f3484c4f180cf242614a456d8abf099e0cfc0ad806512da01e4082816f0e421eec26b8acf1aa2151456340cf81fe056c130406580ca2aac0e9800d005e1012032cabf06a22b4c067815d00ca139c56d82f90bea261a032cad3019e05741a8924d00c9033e55f81d50dde278c2819165004e487c26b8a3915b62b3c0a082fc819307242048bde811f023c69c40c5a48238ba05bc643075a345c1f88456808300bc020405d82722daa02acfbb066a3ec2017c05500c200bc02e8212805f00bc05b8d170e9e017402a806100e6034415c8535077203141f383f3019e112c06f84df0cea032412884b100661edc4e882848193131c5698ad71516032455040df84d20a0a062c02f01a20ae429a8061016e345c3118593018a0154030802f01a20ae429a83b900ba01cc05b86bd23b612a41cd844b0a2a1f0c1fb809106b10346030805d00e602dc01785150c461d3c02a80d10a6a0ee415680df01de0fac048942307361c0a077c05500c20ee490c80cf0896130206fc2ad00c2034429a802f016e345c3118593018b1f0c06240d180c2017403980b7005e1454311874f0b3a160c08e80d100aa01841dc80df01e2508a06fc05500c20fcc26b921908961312068c061023a00bc2ce8583016e345c3118593286e0312067c06107c207543aa40c5804e0fdc0418093058e03bc0ae40b7805e017403080b700e60314299822e818b01741348150816f017403082cf00c20154494802f0a2a188c2ce858307b6017403080b700aa01ec41a40b78df6) (q (ReplayFast.packedGroup 6 0x1840228065005a0b4405783490106014410a89910cf201b433c8aa901be1cfc3e34051805a0014380403180c20ee2017c8df069d00b6134807300a200c405784d109ee00bc016801500c2182c2b8834d188e17bc05c824d0906027c2dc87eb0b120fbc86c40b9805a01843ab407389a200c405786ca80a301cc09680b900a200bc085845d2062237a028c02d00c2034c048808b056a01448f585c0817301cc01684d1006202bc07e8571005e047c4fb407389a2247a028c571005900c60178434805b00b4030807300fa1702016c06101a600bc01681d300a100b601780610062035c09680af005e02442b6806500c2009c0d180c5005a256c4e882310e22278413581290b6a3b12057c34900c200bc0ea825e81370ccc8124087807211747988fbf1f363eec7d8846906ad01fe80390090d02400203dc0271f3901e621b8c38805300bc0144077802a1c0c90e878280bf00bc20c403b877229ac01d404d8b32012400a8695007a1a840178133009a0ee401d805f00b204b403c807707fe1ca430b8b21020215aa03bc02f026601342cc804900760ee402f8059025a021c03b4079a23a152446c88c50a7501de01780150d2a00f4350869b000a14ac1d985cf0216026c088933d015e079a026c02f005204b2024c0150d2a1a6c03c849f00ee067a01dc00d077100de00280b8805300a40018005006e0eb417d83a30ae201fc0244037805200dc03f83a1005200dc03f83a5000a01cc0028029006e4bec03f403780761b0436780290006001401b83af195201269818729058211cc17294b301b500de0028036807703fc216802907da0fc41f1800300761cec013803d009a185a01dc0ff005216641f683f107c6000c00a8535035a06cc0c191ef161200ec1d283af082e12340c086171032057a01dc599002a001401d85190a2e0884007403b800a005429585ab006f084c3f8402980520ffc27d40298df60f8c29a82b907da00dc90e83f11b86515c01d873b030600a49de80fe80772c8442984c90bd207fa01bc3f107da00dc1d1803a806f0fb429a82b928ae0f8c01b80c7257a05d201bc53507c6370c1f683f101fe0424a2b800503fe0e0c01b8b2102a207c432a881912b100de1f883ed0c4614d415c945707c6001401b81f1023606da01bc3552606195403d83af074222ac15280371dfe01240608f0480770f8c00282fb076200ec59088530c2e15c4267930306aa3a8472390c90182434a07fc00501de03ec05e86fa81f7001480940ef83ce0a841538286816702cc10640eb812607da071c08f01e9037e2ca8ad681bb03ac16540d984260572059c06102ca023c10440ad820608fa040c6e90101001e4f786f122f202b405980d90c9a0ba442c914502d2001a06cc6f123bd02ce04789ee815b27bc0028643048602b417680270de24774140810903c902b64f780050c86090c4f780270839029e00c810a8147028c4e482d3138d028e16f82d5148d027e3ad84828127040c3d4408f80fa024c04786430a5e4b941b4409d8a3e0f440c74093802a190c03e852f252a17d494986af0b9a2fcc04c881905e6123c0d1917e811f190c11a407d8c8202742fa852f011e005418783a7012601f428f8cd718c20eb403c809f07fa028c95782c9071d027e320809d278e17d203ec1f500f9024e049830f00f21c0204dd3030c2e1ca407f82e3050d024e049830f00f20eb404d83f900ea023ca65809d8c8214bc0f585f68137024c3208415279d024e63083ad061e0e9c03c83f507fa088c0a3408f833649341d386410a5e17dc94984a90a4e17346a1821f03460362008c011007a01a2008c0071686004418f8b951662269c01992f70b2a029429292c516c501a601989a7000e00445988a71063a09ec2e88b430f6a1da4393813f134e072c0b380ff1425010600283188023284c019800716861b9c4d381cb04f6240c30c82df06061d843b187670e821fb43f28069014a168c04d825723060854123821b002200f45ca87ef0b2a21449c485430f222e2c32f84af0bc24e02008c6e7134e29c42e88805008200444288b8b098e4822034c00716860cb40478033000e2d0c37389a704f6284c16f83030ed21e3c3b081cb0682240c30c80930232027c590829716c616842928305013a1034205838900d2049c9b087d10ef61bdc0a194b0813f023c30580b30b5e2af498381e905d6027c3e6830b0791027e10e80ad157a07a41758a770881024e5c28093094a511a047c0071686284c16f808f170a5214049c033000e2d0c37389a704f60c0c3b4878f0c322c8414b8b630be21484206408f94262c5c08b8033000e2d0c37389a704f60b7c18187670fca1d8c3f687650ea24b1c99a81e1011e024c53881710096208c55e409384fe4b9c5ca829d0909023e01989a725922142020c2df0bc9001ea10808f06a227f406a80930082042c1a889fd006629c407f809f050e0b5455e8b170eda029432385a3044a042c538835113fa03fc04f8287157a0b5458b876d014a026c1a3860b170a04643788747028a04fc0a08b311716001c8a48571038a4e745eb94b30b0e1c8c1e785b0808350840208abc813f0bb455e4093811e255c08588cd0ad5023ea1087e91579020647b86530e360a548e04033806629cc09e8a151caa00ce5c8803d173202045a28033135228544128b97014e) (ReplayFast.packedGroup 6 0x40c003803d0216011401383390642021c16a82870c8a3b02043c5ed0bde021c060803d14a6292c0488e0705d2121c0504045808a022401e85ed0bde021c03780c10b3e0ce406a80ff004e296c5218dad14fe0b7c3738d7121f208f413a4045807a0ce402240918bda0adc8cb82e903420d82044c4e3007a0ce44e740078672001c01e85ed0bde021c037808909c629fc048832d1391024624a8a5b164e011452182df021e35c410a82b68113138c51b4007892a17b42f780870d9e00f4003830905da02248c28a36811346141918087000e125434e85ed0bde1b3c18482ed0112109455087f529924682044c087000e12542f685ef0d9e0c24176836e810f1a5c28d80870dd20d7a043c32d0d2e1ba428d86d5007a0ce40518326810b005437486a8802316fc00840818c120654065406ba3460222028c86900a101a617280c880c3068c1c8405787fe002a02ac00b075e039a027c3e1001500ae015800a8077009c0c84037807a09942fa82291eb21cdc146402388ce0242007c023025a188c01b8cc7001e0ffc08080f7022a042c05640378046188c663874f025a00a400a800f0ba6209408080f7022a02b45de8d2b03a200ec07480fa801f003c011c00b09ce042c01b800b000a139c00a8695021603bc2e78022809b04740054023824214cc026802280930f1407e83c2802b039c005c015004e002c0118005085d008e29982c4802b009c00580050b2600f409283190b360054096805703860214024803300d203dc5c9804f009a4c041118023014a0fac2d18157065e2cc42ad886b01362d0a027c00b004e049400283190b3604b400a8057010a012401e80690d8603da024c02d1ce639ac237846d08aa392473c8e6f081e0132016c03d0222049c9be81b90806013200ac02703be00f400a8a5b008a29c42cd80050632009c092800b092a03fc01680490bba01340828393150209e453d4049824a00149be822d0036049c02f8481094a0a6c16d8e18805b00f41e78d330f3e4e340a9939d003708b49be93ab024e4a6a00ac0052965002e01381df0052005407b800b003600f43118139005a137c024920323660152024c03d0c46332a016c03d0c461d3c18a89b3016e03cc0cb80f10985006e0ef801501ee00a400d83eb07e6044418a89b3016e2cd40cb80250059006e0ef801501ee001400d852d00920c6415d404983be00a41fb89b30b0601240bd401b83be002c07f801b0266036c01483b5009e0c544d981970b9a048409d404f800a164c2638319020208dc3b187ed110a101c26e80b8802b077c0148005002a01ac040808713662e4c192852d00c2188c027817b05720e4c4554061800a0054035808703be00a404089b317260c94296855b001600cc5a18593007a1664538801b00c20ccc1c98113204a167ca4740878a66345c2e6818a81030054002808080d70054002806b01030c64007cd17001d01ae1ee80150016077c0148005062a2e4c03583250a5a2d0c0308a71007a188c37a804f0c420ae42568569013217f402d87c9172901862ad8033000a164c00d899b06661d8c812873d0b4602949649189102608540f4824f05ae0184239406b9726001468b803d0b3201245388339031100560ef8029002a01ac18a801080d7001418c83e70c46033c20b8b7f027a195200ac00b03be00a4002801506320f9c3119123019e105c23f873b2346110c8cf8447034a06cc26f8231017e038403593770296046c15587b7010d005600280150caa0204027813d87560f0a00ac533032e04144ca85cd0b06005445541258052077a082c5ed0319015e02b803d008a0ce4082834e818b18240624077a80e0492016c02d00ed027601682a4802b005404e40cf802a033a06ac02d01a90476016811c802300b400840d1802a0342034c02d00d1020600a80808277005419b4023805a008a054c015015101c600a8070809f00b4027401d805a005400e4139805a192205ac015016904d601683c0826700b41944129805a0b02076c02d01d9049e01688d8824b00541454121802a0bc208dc01504b5025e0168096823300541ef4117805a201a021c02d0085016e016805a81b700b406d403f805a00fa007c02d001d04560168728822700543024111805a162a061c015018504260168782820300b442940ff805a185a07ec02d153103de0168b2081eb00b43f8401b805a006a078c015140d038e00a8e0c81bf00543d740d7802a1e5a069c0150f25032e00a8780818f00543ad40c5802a28fa060c0150b4d02ee01680ba817300b498140b3802a1a4a057c02d2259027e00a8688812300b44c4408b805a2542041c02d136101ce016896680db00b44d64061805a1c4a02bc02d134d014601689c2808b00b44ae4031805a26d2017c999005b09a401640098c160022016c10b005a018402280f5005e074c8ae933305ce49ec0b580b3127a12ea017c349005a018402280e301ea001401883ef00ae18fc028811f005d015e0168061008a038c0658031005a0d240308045016605ac4f4801501ea104c17980f703de12da018c02d0692018402280b302d627a4045809101c603d4018830d03b6191402b80cb01ed015e0168061008a03d4071830d0c8a02bc2254051923e03c4354404580ae0114057931d00ca00b4002812d2062023c12182f8808b02bc56b802d000a))) (q (ReplayFast.packedGroup 6 0x78c2128052800f244438080ed001a009c00880010b2a10d48c7800703d227da003c0b12592001c0ef4009804e00440008595003224443808003003a010c21a918f0bea00244fb4001803224443808075042a000c0138001003e0034076805900460b6406f801d029a17d401b8043025e157a011c0010032009c008824900723ec41be8435011e00aa000c0190006000404781488003008c0018017003a10d48c78213044e00044f340238052009c00880030492008c08f8a2c8027006448880250e02009c0088003005a004c124845e802701842e680750026143c1148aeb00d500b6013801104920aa200cc911004e023400c842e804b009c1d7801a804309247d8401b80fa006a00bc0171221004e03085cd26e212949ce847d00d6004c11583768017017c010800a8007009c00180f9005a0094001803d005a1764075402d807a009c01681250e0204d4488402d804e000c1518679054e3e6c7d88005011e0044015c3d7023e0dd2001c03d0216000c1bd82868007001405e803a8003000401e8bb905a2000401e85fb05be2d62000c001104a009c01e920d075a000c2fa842e800320949298027007a056c2729165241a1b6c25081df00562d94017802d00662d24485806d17362e240348001070a4c04052402d807a00b49d585f5045900be4129253004e00f450c8a05011628bc1958a20805b06e49f4937c80570144016802f005628b40458421141900be0248032805b2d74345802e805707241728bdf068600c45d687a116e100a6013801b8036002c00881df00ca16d421f401b8006084a005c00500ae013c013821301b2006c00586fb0099002e1f981df005200140059147020e166c0168a3515722a9417f89da8037015c00d8d170056085a00dc0050016451c02b804f004e077c109803f006a036401483b9065e01142f18271020e1bac2cd8041005608b400d937d0d720372022cfcf1e7a16cc719403f80e6277c70c4035800a084c027802703be00a41dc804726462a4c58980630b0a01c40264003800a00440ef8035000600741248fb1000a00442da83750cf232c42c64035803a3b1415383d68007077c01a838d003a001400880030b6a1802001c03f0742077c00e83e500063aec7628eb9080210a43ea8c5a8007077c01a83830a6e0e8400e83e5016a00cc32285f5007a000c04e4035800a00d4488403f824a244201ac42f009600d400e8962806b0fbc0ef842f000a00442da80351c6638b400e8e1d08e200ca01ac04503be10bc00280110b6a00d41f783e5074200cc01f805b00aa3f5400e84711d71016e7ef801d08e23aea02ac5b50aee30e43bf8596807f3f8c1498fd8806b01141f783e503be10bc002801100fe16d401f83a1006a00cc2f4919b00f23f8a025c3af00890126161806c808b0fbc0ef804906e200cc02289628093029c2174045805216d4008403f9c661a0471640359fb21a047ea4025800a265a011c26d08b9008603e804c803b001400e401180223eb41508fc08023004400ec9110033006400bc025015e1c02008cec7054e3f02007c54306b5001e0088473022a03dc094800f050e001c02493e28023045416f82e301b617ec05c400f81f211cc1bf812b001d001e00883c7000e01541de83bb277e042c5de8d2b04ca03940548035073d004602a805d000f2ef4006802100b2298c0728007078e0ebc02a800b0216099400b80970e0200fc10540078042012c08a80f90016001c168935d021600345de82650032005c01e85370bea040400e82ed026e51cc06d40078042015400580070a1a143c29b8dd50022042c5de810d10e2005c5b786bf0d8e05fc12a4007801a042c033800727721fa4010810b00b2037c0338055231a011400380f70bba0c4c08080db0dc2016c09c8039046e0ed40118763035e19843f6868d095e2c7c8254067822a04a403380b880bb084c07a4055822a017402a808f00fa11cc08a82e30171019e171847280bb04a402ac57101e901165e99359223a030c26f83992586031200ec0f7092a2ef408a82650932046402e808280234d743e583bc801f01ec15e800f049200e2007c2bd00aa0562003c007011e01f400e8290800f003c0038011002a05b434e80bd004e02aa008c00f0c8a27ba007c0110c62011400780c704c5011600386e90d52007400886450426009c01e866b019a0afa008c01d0bde004402280b300ce009c1dd839501ea077a033c5ef008a00741068849077501160038084802302f400380110006020200ec01d008a0ddc1d78007002200f40698669021607e2022c03d000e17bc2f680c1003a003c1d783fd02220424068401d800e17b42f786e9002a007436786c9018201bc022848926ae0f541fa4045800e00742f685ef00de004401e810b008a019c09880b680cf17b42f7806f111600f408580c1009600441d280030262077c08a809d01fe036c7528eb90e7205c2022c2ed0019007600a80070bda17bc3748067008a021c1d2807704020072043c6e900ce0114144851b0cd6141c01e810b000e00440698669070e0e2c62040678dd2035c0334045801a17b42f783090c16463401e86e9008a048c65180ba808b00f408580070bda17bc18489a3231a00440228081804e02da022c015074a02041fd93e90ab1001e0038011007a042c22e84e30125001e27180110112) (q (ReplayFast.packedGroup 3 0x2c4cb400380061bec000c027002200042ca89110e0201d40038017022e00ec0068925006611a40104007800e009c00880010b2a00640018009003a0db40324009922202540048007004e0044000859500321c0403a800d124a32040dd83cd013e078c047856301c60ef2006c007004e00440008595003201f400980328013001c013801900364832003c01912221c0400f800d01da016406f800f00120614003400f81da08ec9ee4007804e004400085950032001c0478493087e008c01283a9001e37c40104023804e00440008595124a320449280071222007c38080ed001a002403a8027002200042ca82eb0376) (ReplayFast.packedGroup 0 0x4e00040028003002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36018 : (runProg 6 (evenMask 217) (s36018,get4 s36018 0) p36018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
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
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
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
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h22 h26 h48 h76 h82 h86 h88 h90 h94 h100 h102 h104 h106 h120
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u26 (R u22 (R u18 Z875 18) 22) 26)
  have u2 := (R u26 (R u22 (R u18 Z881 18) 22) 26)
  have u50 := (R u26 (R u22 (R u18 Z882 18) 22) 26)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s36018 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u17 17),Z3874,(R Z7561 u88 88),(R (R (R u1 Z18 1) u2 2) u17 17)⟩,⟨Z1004,(R (R Z5009 u76 76) u120 120),Z1004,Z1004⟩,⟨Z1978,Z6027,Z1978,Z1978⟩,⟨(R u63 Z3025 63),Z6692,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z244,(R Z4210 u20 20),(R (R Z7713 u94 94) u104 104),Z244⟩,⟨(R u26 Z1236 26),(R Z5188 u48 48),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2217,Z6156,Z2217,Z2217⟩,⟨Z3194,(R Z6983 u94 94),Z3194,Z3194⟩⟩,⟨⟨Z472,(R (R Z4658 u48 48) u106 106),Z472,Z472⟩,⟨Z1467,(R Z5496 u120 120),Z1467,Z1467⟩,⟨Z2503,(R Z6391 u88 88),Z2503,Z2503⟩,⟨Z3324,Z7144,Z3324,Z3324⟩⟩,⟨⟨(R Z718 u94 94),(R Z4834 u48 48),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5837,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2731 113),Z6556,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3647,(R Z7472 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4006,Z7596,(R u65 Z63 65)⟩,⟨Z1069,(R Z5046 u76 76),Z1069,Z1069⟩,⟨Z2040,Z6064,Z2040,Z2040⟩,⟨Z3086,Z6744,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z320 15),(R Z4354 u48 48),Z7737,(R u15 Z320 15)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R (R Z5254 u20 20) u48 48),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R u100 Z2273 100),Z6276,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3220,Z7033,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z551 79),(R Z4700 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 (R u22 Z1505 22) 26),(R Z5648 u48 48),(R u26 (R u22 Z1505 22) 26),(R u26 (R u22 Z1505 22) 26)⟩,⟨(R u113 Z2535 113),Z6436,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3451,Z7167,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z742 79),(R Z4879 u48 48),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1846 100),Z5855,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u63 Z2814 63),Z6588,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3701,(R Z7504 u88 88),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4092 u76 76),(R Z7639 u94 94),(R u65 Z127 65)⟩,⟨(R u22 (R u18 Z1088 18) 22),(R Z5095 u106 106),(R u22 (R u18 Z1088 18) 22),(R u22 (R u18 Z1088 18) 22)⟩,⟨Z2128,Z6096,Z2128,Z2128⟩,⟨Z3111,Z6870,Z3111,Z3111⟩⟩,⟨⟨Z366,Z4472,Z7775,Z366⟩,⟨Z1371,(R (R Z5296 u20 20) u106 106),Z1371,Z1371⟩,⟨Z2344,Z6328,Z2344,Z2344⟩,⟨(R u127 Z3250 127),(R Z7090 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4734 u20 20) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5731,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),Z6488,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3536,(R Z7343 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z759 15),(R Z4901 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1885,Z5955,Z1885,Z1885⟩,⟨Z2884,Z6619,Z2884,Z2884⟩,⟨Z3741,(R (R Z7520 u88 88) u94 94),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4142,Z7684,(R u100 Z186 100)⟩,⟨(R Z1177 u88 88),Z5147,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2147,(R Z6126 u94 94),Z2147,Z2147⟩,⟨(R u63 Z3128 63),(R Z6935 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4540 u48 48),Z7833,(R u1 Z424 1)⟩,⟨(R u26 Z1407 26),(R Z5457 u106 106),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2384,(R Z6364 u88 88),Z2384,Z2384⟩,⟨(R u63 Z3268 63),(R Z7118 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z689,(R Z4769 u20 20),Z689,Z689⟩,⟨(R Z1655 u94 94),(R Z5818 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R (R Z2670 u20 20) u36 36) u50 50),(R Z6520 u94 94),(R (R (R Z2670 u20 20) u36 36) u50 50),(R (R (R Z2670 u20 20) u36 36) u50 50)⟩,⟨Z3614,(R Z7409 u88 88),Z3614,Z3614⟩⟩,⟨⟨Z917,(R (R (R Z4933 u20 20) u48 48) u76 76),Z917,Z917⟩,⟨(R u102 Z1955 102),Z5999,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u26 Z2972 26),Z6660,(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3826,(R Z7544 u88 88),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R Z7565 u88 88),(R u65 Z22 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5031 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1998,Z6032,Z1998,Z1998⟩,⟨(R u127 Z3050 127),Z6702,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z275,(R (R Z4238 u20 20) u48 48),(R Z7718 u94 94),Z275⟩,⟨Z1280,(R (R Z5215 u20 20) u106 106),Z1280,Z1280⟩,⟨Z2230,Z6164,Z2230,Z2230⟩,⟨Z3198,(R Z6987 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4668 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1490,(R Z5506 u120 120),Z1490,Z1490⟩,⟨(R u49 Z2515 49),(R Z6398 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3353,(R Z7152 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R Z722 u94 94),(R Z4845 u48 48),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1783,(R Z5842 u106 106),Z1783,Z1783⟩,⟨(R u113 Z2739 113),Z6563,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3665,Z7486,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4036 u48 48),Z7624,(R u65 Z70 65)⟩,⟨(R Z1074 u86 86),(R (R Z5053 u48 48) u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2055 u36 36) u48 48),Z6072,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨Z3093,(R Z6794 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z335 79),Z4368,(R Z7753 u104 104),(R u79 Z335 79)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R (R Z5264 u20 20) u48 48),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6290,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z3227 u94 94),Z7058,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z579,(R (R Z4711 u48 48) u120 120),Z579,Z579⟩,⟨(R u22 Z1509 22),(R Z5660 u120 120),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2539 113),Z6448,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3458,Z7172,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4886 u106 106) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1853 100),(R Z5859 u48 48),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u127 Z2847 127),Z6596,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3716,(R Z7508 u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z139,(R Z4100 u76 76),Z7646,Z139⟩,⟨(R u22 (R u18 Z1094 18) 22),(R Z5120 u106 106),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨(R Z2134 u106 106),Z6106,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3115,(R Z6887 u88 88),Z3115,Z3115⟩⟩,⟨⟨Z378,Z4496,Z7793,Z378⟩,⟨Z1389,(R Z5301 u20 20),Z1389,Z1389⟩,⟨Z2354,Z6340,Z2354,Z2354⟩,⟨(R u127 Z3254 127),(R Z7094 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4744 u76 76) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5737 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2622 113),(R Z6495 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3551,(R Z7355 u104 104),Z3551,Z3551⟩⟩,⟨⟨(R u15 Z764 15),(R Z4910 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1894 u38 38),Z5968,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2940 113),Z6625,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3763,(R Z7526 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4164 u106 106),(R (R Z7690 u94 94) u104 104),(R u1 Z201 1)⟩,⟨(R u22 Z1184 22),(R Z5168 u48 48),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2151,Z6132,Z2151,Z2151⟩,⟨(R u127 Z3153 127),(R (R Z6948 u88 88) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4550,Z7839,(R u65 Z440 65)⟩,⟨Z1427,(R Z5461 u120 120),Z1427,Z1427⟩,⟨(R u102 Z2394 102),(R Z6370 u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3291 127),(R Z7123 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z693,(R Z4778 u20 20),Z693,Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5823,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2682,(R Z6527 u94 94),Z2682,Z2682⟩,⟨Z3618,Z7429,Z3618,Z3618⟩⟩,⟨⟨Z948,(R Z4955 u76 76),Z948,Z948⟩,⟨(R u102 Z1959 102),Z6007,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u26 Z2984 26),Z6668,(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z3831,(R (R Z7548 u88 88) u104 104),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,Z7573,(R u65 Z27 65)⟩,⟨(R Z1021 u88 88),(R (R Z5037 u76 76) u106 106),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2016,(R Z6046 u88 88),Z2016,Z2016⟩,⟨(R u127 Z3061 127),Z6707,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4248 u20 20),(R Z7725 u94 94),(R u102 Z286 102)⟩,⟨(R Z1286 u90 90),(R Z5239 u20 20),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2240,Z6244,Z2240,Z2240⟩,⟨Z3202,Z6995,Z3202,Z3202⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4678 u48 48),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R Z1495 u94 94),(R Z5605 u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2527 113),Z6404,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3380,(R Z7157 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z728 15),Z4854,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1789 u36 36),(R (R (R Z5847 u48 48) u106 106) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2750,Z6571,Z2750,Z2750⟩,⟨Z3689,(R (R Z7494 u88 88) u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4048,Z7630,(R u1 Z91 1)⟩,⟨(R u22 Z1080 22),(R Z5061 u20 20),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2086,Z6083,Z2086,Z2086⟩,⟨Z3100,(R Z6804 u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z344 79),(R Z4444 u106 106),Z7757,(R u79 Z344 79)⟩,⟨Z1341,(R (R Z5285 u20 20) u106 106),Z1341,Z1341⟩,⟨Z2314,Z6298,Z2314,Z2314⟩,⟨(R u63 Z3235 63),(R Z7082 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z586,(R Z4718 u48 48),Z586,Z586⟩,⟨(R u26 Z1513 26),(R (R Z5689 u48 48) u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2570 113),Z6460,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3465,(R (R Z7309 u88 88) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z750 79),(R Z4890 u48 48),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1860 100),(R Z5864 u48 48),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2855 u120 120),Z6600,(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3724,(R (R Z7512 u88 88) u94 94),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u20 20) u36 36),(R (R Z4110 u76 76) u120 120),(R Z7670 u104 104),(R (R (R Z165 u2 2) u20 20) u36 36)⟩,⟨Z1129,(R Z5131 u106 106),Z1129,Z1129⟩,⟨Z2139,(R Z6114 u88 88),Z2139,Z2139⟩,⟨Z3119,Z6896,Z3119,Z3119⟩⟩,⟨⟨(R Z401 u104 104),Z4506,Z7811,(R Z401 u104 104)⟩,⟨Z1394,(R Z5305 u20 20),Z1394,Z1394⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6350 u88 88),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3258 127),Z7104,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4750 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1606,(R Z5743 u48 48),Z1606,Z1606⟩,⟨(R u113 Z2633 113),(R Z6504 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3575,Z7366,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4918 u76 76) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1900 102),Z5980,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2952 113),(R Z6636 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3793,(R (R Z7532 u88 88) u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4176 u48 48),(R Z7694 u94 94),(R u65 Z221 65)⟩,⟨Z1191,(R (R Z5174 u48 48) u106 106),Z1191,Z1191⟩,⟨Z2155,Z6140,Z2155,Z2155⟩,⟨(R u127 Z3164 127),(R Z6954 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4628,Z7850,(R u65 Z449 65)⟩,⟨(R Z1442 u90 90),(R Z5484 u48 48),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6374 u88 88) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3297 127),(R Z7130 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z697,(R Z4783 u20 20),Z697,Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5827,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2693 100),Z6536,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3633,(R Z7436 u94 94),Z3633,Z3633⟩⟩,⟨⟨Z952,(R Z4980 u76 76),Z952,Z952⟩,⟨(R u102 Z1969 102),Z6015,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z3012 u106 106),Z6676,(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3858,(R Z7552 u88 88),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3980,(R Z7583 u94 94),(R u65 Z31 65)⟩,⟨(R u22 Z1026 22),(R (R Z5041 u76 76) u106 106),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R Z2025 u104 104),Z6056,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3071,Z6719,Z3071,Z3071⟩⟩,⟨⟨Z300,Z4326,(R Z7729 u94 94),Z300⟩,⟨(R u26 Z1294 26),(R Z5245 u20 20),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2246,Z6256,Z2246,Z2246⟩,⟨Z3211,Z7023,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z519 15),Z4692,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1501 26),(R Z5636 u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2531 113),Z6412,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3434,Z7162,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z734 15),Z4858,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1799 100),(R (R Z5851 u106 106) u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u102 Z2787 102),Z6580,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3694,(R Z7500 u88 88),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4062 u76 76),(R Z7634 u94 94),(R u65 Z116 65)⟩,⟨(R u22 Z1084 22),(R (R Z5070 u20 20) u120 120),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2108,Z6090,Z2108,Z2108⟩,⟨Z3107,(R Z6829 u94 94),Z3107,Z3107⟩⟩,⟨⟨Z356,(R Z4460 u120 120),Z7762,Z356⟩,⟨Z1364,(R (R Z5292 u20 20) u106 106),Z1364,Z1364⟩,⟨Z2327,Z6311,Z2327,Z2327⟩,⟨(R u63 Z3242 63),(R Z7086 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z590,(R Z4726 u120 120),Z590,Z590⟩,⟨(R u26 (R u22 Z1517 22) 26),Z5726,(R u26 (R u22 Z1517 22) 26),(R u26 (R u22 Z1517 22) 26)⟩,⟨(R Z2593 u82 82),Z6480,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3505,(R Z7316 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z754 79),(R Z4895 u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5871 u48 48),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2875,Z6611,Z2875,Z2875⟩,⟨Z3729,(R (R Z7516 u88 88) u94 94),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4124 u20 20),Z7674,(R u100 Z177 100)⟩,⟨Z1167,(R Z5141 u106 106),Z1167,Z1167⟩,⟨Z2143,Z6120,Z2143,Z2143⟩,⟨Z3123,(R Z6921 u94 94),Z3123,Z3123⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4528 u106 106),(R Z7824 u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1400,(R (R Z5310 u20 20) u120 120),Z1400,Z1400⟩,⟨Z2377,(R (R Z6358 u88 88) u94 94),Z2377,Z2377⟩,⟨(R u127 Z3263 127),(R Z7111 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4762,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1630,(R Z5749 u48 48),Z1630,Z1630⟩,⟨Z2645,(R Z6514 u94 94),Z2645,Z2645⟩,⟨Z3593,(R (R Z7400 u88 88) u94 94),Z3593,Z3593⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4929 u20 20) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1907 102),Z5994,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2958 113),(R Z6652 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3800,(R Z7538 u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4188,(R Z7703 u94 94),(R u65 Z232 65)⟩,⟨(R u22 Z1198 22),Z5178,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2189,Z6150,Z2189,Z2189⟩,⟨Z3177,(R Z6958 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z459,Z4648,Z459,Z459⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5491 u106 106) u120 120),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6380 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,Z7135,Z3318,Z3318⟩⟩,⟨⟨Z708,(R Z4809 u48 48),Z708,Z708⟩,⟨Z1712,Z5831,Z1712,Z1712⟩,⟨(R u49 Z2712 49),Z6548,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3641,(R Z7441 u94 94),Z3641,Z3641⟩⟩,⟨⟨Z965,(R Z4989 u76 76),Z965,Z965⟩,⟨(R (R u102 Z1973 102) u104 104),Z6022,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6684,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z3864,(R Z7557 u88 88),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R Z7562 u88 88),(R u65 Z19 65)⟩,⟨Z1005,(R Z5010 u76 76),Z1005,Z1005⟩,⟨Z1980,Z6028,Z1980,Z1980⟩,⟨(R u63 Z3037 63),Z6695,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z247,(R Z4212 u20 20),(R (R Z7714 u94 94) u104 104),Z247⟩,⟨Z1273,(R Z5189 u48 48),Z1273,Z1273⟩,⟨Z2219,Z6159,Z2219,Z2219⟩,⟨Z3195,(R Z6984 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4659 u48 48) u106 106),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1469,(R Z5500 u120 120),Z1469,Z1469⟩,⟨(R Z2504 u104 104),(R Z6394 u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3328,Z7146,Z3328,Z3328⟩⟩,⟨⟨Z719,(R Z4835 u120 120),Z719,Z719⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5838 u106 106),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2732 113),Z6559,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3649,Z7479,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4008,Z7600,(R u65 Z65 65)⟩,⟨(R Z1070 u86 86),(R (R Z5047 u48 48) u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),Z6067,(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨Z3087,Z6746,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z328 79),(R Z4356 u48 48),Z7740,(R u79 Z328 79)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R Z5260 u20 20),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2274,Z6280,Z2274,Z2274⟩,⟨Z3224,Z7034,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z555 79),Z4704,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1506 26),(R Z5650 u120 120),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2536 113),Z6438,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3452,Z7169,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z743 79),(R Z4880 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1847 100),Z5856,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u63 Z2815 63),Z6591,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3703,(R (R Z7505 u88 88) u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4094 u76 76) u106 106),(R Z7640 u94 94),(R u65 Z128 65)⟩,⟨(R u22 (R u18 Z1089 18) 22),(R Z5098 u48 48),(R u22 (R u18 Z1089 18) 22),(R u22 (R u18 Z1089 18) 22)⟩,⟨(R Z2130 u106 106),Z6098,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3112,Z6873,Z3112,Z3112⟩⟩,⟨⟨Z369,Z4484,(R Z7781 u104 104),Z369⟩,⟨Z1375,(R (R Z5297 u20 20) u106 106),Z1375,Z1375⟩,⟨Z2345,Z6331,Z2345,Z2345⟩,⟨(R u127 Z3251 127),(R Z7091 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4736 u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5734 u48 48) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),Z6490,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3538,(R Z7348 u94 94),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z760 15),Z4903,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1887,Z5956,Z1887,Z1887⟩,⟨Z2912,Z6620,Z2912,Z2912⟩,⟨Z3745,(R (R Z7521 u88 88) u94 94),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4146,Z7685,(R Z188 u76 76)⟩,⟨(R Z1179 u88 88),(R Z5165 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2148,(R Z6127 u94 94),Z2148,Z2148⟩,⟨(R u63 Z3140 63),(R Z6939 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4542 u120 120),Z7835,(R u1 Z426 1)⟩,⟨(R u26 Z1410 26),Z5458,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u102 Z2388 102),(R Z6366 u88 88),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3269 63),(R Z7119 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z690,(R Z4771 u20 20),Z690,Z690⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5819 u48 48) u106 106),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R (R (R Z2671 u20 20) u36 36) u50 50),(R Z6522 u94 94),(R (R (R Z2671 u20 20) u36 36) u50 50),(R (R (R Z2671 u20 20) u36 36) u50 50)⟩,⟨Z3615,(R Z7410 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R (R Z938 u17 17) u20 20),(R (R (R Z4934 u20 20) u76 76) u120 120),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R u102 Z1956 102),Z6000,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2977,Z6663,Z2977,Z2977⟩,⟨Z3828,(R Z7545 u88 88),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R Z7566 u88 88),(R u65 Z23 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5032 u48 48) u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2001,Z6040,Z2001,Z2001⟩,⟨(R u127 Z3051 127),Z6703,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4240 u20 20) u48 48),(R Z7721 u94 94),(R u102 Z277 102)⟩,⟨(R Z1282 u90 90),(R (R Z5218 u20 20) u48 48),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2236,Z6168,Z2236,Z2236⟩,⟨Z3199,(R Z6989 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4671 u106 106),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1491,(R Z5507 u120 120),Z1491,Z1491⟩,⟨(R (R u49 (R Z2524 u17 17) 49) u50 50),(R Z6399 u88 88),(R (R u49 (R Z2524 u17 17) 49) u50 50),(R (R u49 (R Z2524 u17 17) 49) u50 50)⟩,⟨Z3357,(R Z7154 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z723 u94 94),Z4851,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1786 u36 36),(R (R Z5843 u48 48) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2743 113),Z6564,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3666,(R Z7489 u88 88),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4038 u120 120),Z7625,(R Z87 u82 82)⟩,⟨Z1075,(R (R Z5054 u76 76) u120 120),Z1075,Z1075⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),(R Z6076 u104 104),(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨Z3094,(R (R Z6795 u88 88) u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z340 79),Z4422,Z7754,(R u79 Z340 79)⟩,⟨(R u26 Z1307 26),(R (R Z5265 u20 20) u120 120),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2295,Z6292,Z2295,Z2295⟩,⟨(R Z3228 u94 94),Z7063,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z580,(R (R Z4712 u48 48) u120 120),Z580,Z580⟩,⟨Z1510,Z5662,Z1510,Z1510⟩,⟨(R u113 Z2540 113),(R Z6450 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3460,(R Z7296 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z747 79),(R Z4887 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1854 100),(R Z5860 u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2849 127),Z6597,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3719,(R Z7509 u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z141,(R Z4104 u76 76),Z7647,Z141⟩,⟨(R u22 (R u18 Z1095 18) 22),(R Z5123 u48 48),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨Z2135,Z6108,Z2135,Z2135⟩,⟨Z3116,Z6891,Z3116,Z3116⟩⟩,⟨⟨Z380,(R Z4498 u48 48),(R Z7802 u104 104),Z380⟩,⟨Z1390,(R Z5302 u20 20),Z1390,Z1390⟩,⟨Z2355,Z6342,Z2355,Z2355⟩,⟨(R u127 Z3255 127),(R Z7096 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4747 u48 48) u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5738,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2623 113),(R Z6496 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3566,Z7357,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z766 15),(R Z4913 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1896 u38 38),Z5970,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2943 113),Z6627,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3765,(R Z7527 u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4168,(R Z7691 u94 94),(R u1 Z211 1)⟩,⟨(R u22 Z1185 22),Z5170,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2152,Z6135,Z2152,Z2152⟩,⟨(R u127 Z3154 127),(R Z6949 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4552,Z7841,(R u65 Z441 65)⟩,⟨Z1429,Z5462,Z1429,Z1429⟩,⟨(R Z2397 u106 106),(R Z6371 u88 88),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3293 127),(R Z7126 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z694,(R (R Z4780 u20 20) u48 48),Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5824 u48 48),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2683 100),(R Z6528 u94 94),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3619,Z7432,Z3619,Z3619⟩⟩,⟨⟨Z949,(R (R Z4959 u76 76) u106 106),Z949,Z949⟩,⟨(R u102 Z1960 102),Z6008,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2986 u50 50),Z6669,(R Z2986 u50 50),(R Z2986 u50 50)⟩,⟨Z3832,(R (R Z7549 u88 88) u104 104),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,Z7577,(R u65 Z28 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z5038 u48 48) u76 76) u106 106),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2019,(R Z6047 u88 88),Z2019,Z2019⟩,⟨(R u127 Z3062 127),Z6708,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4252 u20 20),(R Z7726 u94 94),(R u102 Z288 102)⟩,⟨Z1287,(R (R Z5240 u20 20) u106 106),Z1287,Z1287⟩,⟨Z2241,Z6248,Z2241,Z2241⟩,⟨Z3203,Z6999,Z3203,Z3203⟩⟩,⟨⟨Z512,(R Z4680 u48 48),Z512,Z512⟩,⟨(R Z1496 u94 94),Z5606,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2528 113),(R Z6406 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,Z7158,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z730 15),(R Z4855 u48 48),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1796 100),(R (R Z5848 u48 48) u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2753,Z6572,Z2753,Z2753⟩,⟨Z3690,(R Z7496 u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4050 u76 76),Z7631,(R u1 Z92 1)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R Z5062 u20 20),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z2087,Z6084,Z2087,Z2087⟩,⟨Z3101,(R Z6805 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z346 79),(R Z4454 u48 48),Z7758,(R u79 Z346 79)⟩,⟨Z1355,(R (R Z5288 u20 20) u48 48),Z1355,Z1355⟩,⟨Z2318,Z6302,Z2318,Z2318⟩,⟨(R u63 Z3237 63),(R Z7083 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z587,(R Z4720 u48 48),Z587,Z587⟩,⟨(R u22 Z1514 22),Z5693,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2572 113),Z6472,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3467,(R Z7311 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z751 79),(R Z4891 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1864 100),(R Z5865 u48 48),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2860,(R Z6604 u104 104),Z2860,Z2860⟩,⟨Z3725,(R (R Z7513 u88 88) u94 94),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u20 20) u36 36),(R (R Z4112 u76 76) u120 120),(R Z7671 u104 104),(R (R (R Z167 u2 2) u20 20) u36 36)⟩,⟨Z1130,(R Z5134 u48 48),Z1130,Z1130⟩,⟨Z2140,(R Z6115 u88 88),Z2140,Z2140⟩,⟨Z3120,Z6897,Z3120,Z3120⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4510,Z7814,(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1395 26),(R (R (R Z5307 u20 20) u48 48) u120 120),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6352 u88 88),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3259 127),Z7106,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4751 u20 20),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1627,(R Z5744 u120 120),Z1627,Z1627⟩,⟨(R u113 Z2634 113),(R (R Z6508 u94 94) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3579,(R Z7381 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z792 79),(R Z4919 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1901 102),(R Z5986 u94 94),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2953 113),(R Z6640 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3794,(R Z7534 u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4178 u120 120),(R Z7695 u94 94),(R u65 Z225 65)⟩,⟨Z1192,(R (R Z5175 u106 106) u120 120),Z1192,Z1192⟩,⟨Z2156,(R Z6144 u104 104),Z2156,Z2156⟩,⟨(R u127 Z3165 127),(R Z6955 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4632,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5488 u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6375 u88 88) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3300 127),Z7131,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z702,Z4802,Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5828 u48 48),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2695 u120 120),Z6539,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3635,(R (R Z7437 u94 94) u104 104),Z3635,Z3635⟩⟩,⟨⟨Z960,(R (R Z4984 u76 76) u106 106),Z960,Z960⟩,⟨(R u102 Z1970 102),Z6016,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z3013 u90 90),Z6679,(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3860,(R Z7553 u88 88),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3982 u20 20),(R Z7584 u94 94),(R u65 Z32 65)⟩,⟨(R u22 Z1027 22),(R Z5042 u76 76),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z2027 u104 104),(R Z6059 u94 94),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3073,(R Z6720 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z308 15),Z4328,(R Z7730 u94 94),(R u15 Z308 15)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z5246 u20 20),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2252,Z6260,Z2252,Z2252⟩,⟨Z3214,Z7026,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z524 15),(R Z4694 u48 48),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u22 Z1502 22),(R Z5639 u48 48),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2532 113),Z6416,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3437,Z7163,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z737 15),(R Z4876 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1800 100),(R Z5852 u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u102 Z2796 102),Z6583,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3696,(R (R Z7501 u88 88) u94 94),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4072 u76 76),(R (R Z7636 u94 94) u104 104),(R u65 Z117 65)⟩,⟨(R u22 Z1085 22),(R Z5071 u20 20),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2121,Z6091,Z2121,Z2121⟩,⟨Z3108,(R (R Z6832 u94 94) u104 104),Z3108,Z3108⟩⟩,⟨⟨Z359,Z4464,Z7763,Z359⟩,⟨Z1366,(R (R Z5293 u20 20) u106 106),Z1366,Z1366⟩,⟨Z2329,Z6312,Z2329,Z2329⟩,⟨(R u63 Z3247 63),(R Z7087 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z591,(R Z4728 u120 120),Z591,Z591⟩,⟨(R u26 (R u22 Z1518 22) 26),Z5727,(R u26 (R u22 Z1518 22) 26),(R u26 (R u22 Z1518 22) 26)⟩,⟨Z2594,Z6482,Z2594,Z2594⟩,⟨Z3506,(R Z7318 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4898 u48 48) u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z5872 u120 120),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2878,Z6612,Z2878,Z2878⟩,⟨Z3733,(R (R Z7517 u88 88) u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z179,Z4130,Z7677,Z179⟩,⟨Z1168,(R Z5144 u48 48),Z1168,Z1168⟩,⟨Z2144,Z6122,Z2144,Z2144⟩,⟨Z3124,Z6930,Z3124,Z3124⟩⟩,⟨⟨Z406,Z4532,(R Z7825 u104 104),Z406⟩,⟨Z1401,(R (R Z5311 u20 20) u120 120),Z1401,Z1401⟩,⟨Z2378,(R (R Z6360 u88 88) u94 94),Z2378,Z2378⟩,⟨Z3264,Z7112,Z3264,Z3264⟩⟩,⟨⟨Z671,Z4763,Z671,Z671⟩,⟨Z1631,(R Z5750 u120 120),Z1631,Z1631⟩,⟨Z2647,(R Z6516 u94 94),Z2647,Z2647⟩,⟨Z3595,(R (R Z7404 u88 88) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4930 u20 20) u76 76) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,Z5995,Z1911,Z1911⟩,⟨Z2961,Z6655,Z2961,Z2961⟩,⟨Z3811,(R (R Z7539 u88 88) u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4194 u20 20),(R Z7704 u94 94),(R u65 Z237 65)⟩,⟨Z1202,(R Z5179 u48 48),Z1202,Z1202⟩,⟨Z2191,Z6151,Z2191,Z2191⟩,⟨Z3182,(R Z6971 u94 94),Z3182,Z3182⟩⟩,⟨⟨Z460,(R Z4652 u106 106),Z460,Z460⟩,⟨Z1452,(R Z5492 u106 106),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6383 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3319,Z7136,Z3319,Z3319⟩⟩,⟨⟨Z710,(R Z4810 u120 120),Z710,Z710⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R Z5832 u48 48) u120 120),(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨(R u49 Z2717 49),Z6551,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3642,(R Z7442 u94 94),Z3642,Z3642⟩⟩,⟨⟨Z966,(R (R Z4995 u76 76) u106 106),Z966,Z966⟩,⟨(R (R u102 Z1974 102) u104 104),Z6023,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6686,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,⟨Z3866,(R Z7558 u88 88),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R Z7563 u88 88),(R u65 Z20 65)⟩,⟨Z1006,(R Z5011 u76 76),Z1006,Z1006⟩,⟨Z1983,Z6030,Z1983,Z1983⟩,⟨(R u127 Z3045 127),Z6696,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z4228 u20 20) u106 106),(R (R Z7716 u94 94) u104 104),(R u22 Z261 22)⟩,⟨Z1274,(R Z5190 u120 120),Z1274,Z1274⟩,⟨Z2224,Z6160,Z2224,Z2224⟩,⟨Z3196,(R (R Z6985 u94 94) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4660 u48 48) u106 106),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1470,(R (R Z5503 u48 48) u120 120),Z1470,Z1470⟩,⟨(R Z2505 u104 104),(R Z6395 u88 88),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3351,Z7148,Z3351,Z3351⟩⟩,⟨⟨(R Z720 u94 94),Z4836,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1765,(R (R Z5839 u48 48) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2733 113),Z6560,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3661,Z7481,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4024 u106 106),(R Z7617 u104 104),(R u65 Z66 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z5051 u48 48) u76 76) u120 120),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),Z6068,(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨Z3091,Z6781,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z331 79),(R Z4358 u120 120),Z7744,(R u79 Z331 79)⟩,⟨(R u26 (R u18 Z1303 18) 26),(R (R Z5261 u20 20) u106 106),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R u100 Z2276 100),Z6283,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R Z3225 u94 94),(R Z7054 u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z556 79),Z4708,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1507 26),(R Z5656 u106 106),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2537 113),Z6440,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3454,Z7170,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z744 79),(R Z4883 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1848 100),(R (R Z5857 u48 48) u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2826 63),Z6592,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3710,(R Z7506 u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4096 u76 76) u106 106),(R Z7641 u94 94),(R u65 Z129 65)⟩,⟨(R u22 Z1091 22),(R Z5099 u120 120),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R Z2131 u106 106),Z6099,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3113,Z6876,Z3113,Z3113⟩⟩,⟨⟨Z372,(R Z4486 u106 106),Z7786,Z372⟩,⟨Z1376,(R (R Z5299 u20 20) u48 48),Z1376,Z1376⟩,⟨Z2347,Z6335,Z2347,Z2347⟩,⟨(R u127 Z3252 127),(R Z7092 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4738 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5735 u106 106) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),Z6492,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3540,(R Z7351 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4904 u20 20) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1892 u38 38),Z5959,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2920 49),Z6623,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3746,(R (R Z7524 u88 88) u104 104),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z194,Z4148,(R Z7688 u94 94),Z194⟩,⟨(R Z1180 u88 88),Z5166,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2149,(R Z6128 u94 94),Z2149,Z2149⟩,⟨(R u127 Z3151 127),Z6944,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4544 u120 120),Z7836,(R u65 Z434 65)⟩,⟨Z1413,Z5459,Z1413,Z1413⟩,⟨(R u102 Z2389 102),(R Z6367 u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3271 63),(R Z7120 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z691,(R Z4773 u20 20),Z691,Z691⟩,⟨(R Z1657 u88 88),(R (R Z5820 u106 106) u120 120),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R (R Z2673 u20 20) u36 36) u50 50),(R Z6524 u94 94),(R (R (R Z2673 u20 20) u36 36) u50 50),(R (R (R Z2673 u20 20) u36 36) u50 50)⟩,⟨Z3616,(R Z7412 u94 94),Z3616,Z3616⟩⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R (R Z4935 u20 20) u76 76),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u102 Z1957 102),(R Z6002 u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u26 Z2978 26),Z6664,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3829,(R (R Z7546 u88 88) u104 104),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R Z7567 u94 94),(R u65 Z24 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5035 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2002,Z6042,Z2002,Z2002⟩,⟨(R u127 Z3056 127),Z6704,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4242 u20 20) u120 120),(R Z7722 u94 94),(R u102 Z282 102)⟩,⟨(R Z1283 u90 90),(R (R Z5219 u20 20) u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2237,(R Z6240 u88 88),Z2237,Z2237⟩,⟨Z3200,(R Z6990 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4672 u106 106),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1492,(R Z5601 u106 106),Z1492,Z1492⟩,⟨(R u113 Z2525 113),(R Z6400 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3359,(R Z7155 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z726 15),(R Z4852 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1787 u36 36),(R (R Z5844 u106 106) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2744 113),Z6567,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3684,(R (R Z7490 u88 88) u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z88,(R Z4040 u120 120),Z7626,Z88⟩,⟨(R u22 (R u18 Z1077 18) 22),(R (R Z5055 u76 76) u120 120),(R u22 (R u18 Z1077 18) 22),(R u22 (R u18 Z1077 18) 22)⟩,⟨Z2083,Z6079,Z2083,Z2083⟩,⟨Z3096,(R Z6802 u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z341 79),Z4428,Z7755,(R u79 Z341 79)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R Z5266 u20 20),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2300,(R Z6294 u88 88),Z2300,Z2300⟩,⟨(R Z3229 u94 94),Z7070,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z581,(R Z4714 u48 48),Z581,Z581⟩,⟨(R u26 (R u22 Z1511 22) 26),(R Z5683 u48 48),(R u26 (R u22 Z1511 22) 26),(R u26 (R u22 Z1511 22) 26)⟩,⟨(R u113 Z2568 113),(R Z6452 u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3462,Z7305,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z748 79),(R Z4888 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1858 100),(R Z5861 u120 120),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u127 Z2850 127),Z6598,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3721,(R Z7510 u88 88),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4106 u48 48) u76 76),Z7648,Z146⟩,⟨(R u22 Z1096 22),Z5125,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2137,Z6110,Z2137,Z2137⟩,⟨Z3117,(R Z6894 u104 104),Z3117,Z3117⟩⟩,⟨⟨Z390,(R Z4500 u48 48),Z7804,Z390⟩,⟨Z1392,(R (R Z5303 u20 20) u48 48),Z1392,Z1392⟩,⟨Z2358,Z6343,Z2358,Z2358⟩,⟨(R u127 Z3256 127),(R Z7100 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4748 u76 76) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5739 u48 48),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2624 113),(R Z6498 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3572,Z7364,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4914 u76 76) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1897,(R Z5974 u88 88),Z1897,Z1897⟩,⟨(R u113 Z2946 113),Z6628,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3767,(R Z7529 u88 88),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4172,(R Z7692 u94 94),(R u1 Z212 1)⟩,⟨(R u22 Z1186 22),(R Z5172 u106 106),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2153,Z6136,Z2153,Z2153⟩,⟨(R u127 Z3162 127),(R (R Z6952 u88 88) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4622 u106 106),Z7845,(R u65 Z446 65)⟩,⟨Z1438,Z5463,Z1438,Z1438⟩,⟨Z2401,(R Z6372 u88 88),Z2401,Z2401⟩,⟨(R u127 Z3294 127),(R Z7127 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z695,(R (R Z4781 u20 20) u120 120),Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5825 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2687 100),(R Z6532 u94 94),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3620,(R Z7434 u94 94),Z3620,Z3620⟩⟩,⟨⟨Z950,(R (R Z4962 u48 48) u76 76),Z950,Z950⟩,⟨(R u102 Z1967 102),Z6011,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2992,Z6672,Z2992,Z2992⟩,⟨Z3847,(R (R Z7550 u88 88) u104 104),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3886,(R (R Z7581 u94 94) u104 104),(R u65 Z29 65)⟩,⟨Z1023,(R (R (R Z5039 u76 76) u106 106) u120 120),Z1023,Z1023⟩,⟨Z2022,(R Z6048 u88 88),Z2022,Z2022⟩,⟨(R u127 Z3063 127),Z6711,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4318,(R Z7727 u94 94),(R u102 Z291 102)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R (R Z5243 u20 20) u48 48),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2242,(R Z6250 u94 94),Z2242,Z2242⟩,⟨Z3208,Z7000,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z517 15),(R Z4684 u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1497 u94 94),(R Z5628 u48 48),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2529 113),(R Z6408 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3432,Z7159,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z731 15),(R Z4856 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1797 100),(R (R Z5849 u48 48) u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u22 Z2768 22),(R Z6576 u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3691,(R Z7498 u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4052 u76 76),Z7632,(R u1 Z104 1)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R (R Z5066 u20 20) u106 106),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨Z2095,Z6087,Z2095,Z2095⟩,⟨Z3105,(R Z6818 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z349,(R Z4456 u48 48),Z7759,Z349⟩,⟨Z1356,(R (R Z5289 u20 20) u120 120),Z1356,Z1356⟩,⟨Z2319,(R Z6307 u94 94),Z2319,Z2319⟩,⟨(R u63 Z3238 63),(R (R Z7084 u88 88) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z588,(R Z4722 u120 120),Z588,Z588⟩,⟨(R u22 Z1515 22),(R Z5694 u48 48),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2573 113),Z6474,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3498,(R (R Z7313 u88 88) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z752 79),Z4893,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R Z5869 u48 48) u120 120),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2871,Z6607,Z2871,Z2871⟩,⟨Z3726,(R (R Z7514 u88 88) u94 94),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z173,(R Z4116 u76 76),(R Z7672 u104 104),Z173⟩,⟨Z1153,Z5137,Z1153,Z1153⟩,⟨Z2141,(R Z6116 u88 88),Z2141,Z2141⟩,⟨Z3121,Z6898,Z3121,Z3121⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4512,(R Z7819 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1397 26),(R (R Z5308 u20 20) u48 48),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2373 u38 38),(R Z6354 u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3260 127),(R Z7107 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4757,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1628,(R (R Z5747 u48 48) u120 120),Z1628,Z1628⟩,⟨(R u113 Z2635 113),(R Z6510 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3589,Z7389,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4924 u20 20) u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1905 102),(R Z5988 u94 94),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2955 113),(R Z6644 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3795,(R Z7535 u88 88),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4180 u120 120),(R Z7696 u94 94),(R u65 Z226 65)⟩,⟨(R u22 Z1196 22),(R Z5176 u106 106),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2157,Z6147,Z2157,Z2157⟩,⟨(R u127 Z3166 127),(R Z6956 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4634 u48 48),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5489 u106 106),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6376 u88 88) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3316 u120 120),Z7132,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z704,(R Z4806 u106 106),Z704,Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5829 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R Z6544 u104 104),Z2700,Z2700⟩,⟨Z3637,(R Z7439 u94 94),Z3637,Z3637⟩⟩,⟨⟨Z961,(R (R Z4987 u48 48) u76 76),Z961,Z961⟩,⟨(R (R u102 Z1971 102) u104 104),Z6019,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6680,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3861,(R Z7555 u88 88),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z3984 u20 20),(R Z7586 u94 94),(R u65 Z34 65)⟩,⟨Z1063,(R (R Z5043 u48 48) u76 76),Z1063,Z1063⟩,⟨(R Z2028 u104 104),(R Z6060 u94 94),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3082,(R Z6734 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z309 15),(R Z4343 u106 106),(R Z7731 u94 94),(R u15 Z309 15)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R Z5247 u20 20),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2258,(R Z6268 u104 104),Z2258,Z2258⟩,⟨Z3215,Z7027,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z531 15),(R Z4696 u48 48),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1503,(R Z5643 u48 48),Z1503,Z1503⟩,⟨(R u113 Z2533 113),Z6430,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3439,Z7165,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z738 15),Z4877,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1808,(R Z5853 u48 48),Z1808,Z1808⟩,⟨(R (R Z2801 u86 86) u120 120),Z6584,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3697,(R Z7502 u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4076 u76 76),(R Z7637 u94 94),(R u65 Z118 65)⟩,⟨(R u22 Z1086 22),(R Z5072 u20 20),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2122,Z6092,Z2122,Z2122⟩,⟨Z3109,(R Z6837 u94 94),Z3109,Z3109⟩⟩,⟨⟨Z364,Z4468,Z7765,Z364⟩,⟨Z1369,(R (R (R Z5294 u20 20) u48 48) u106 106),Z1369,Z1369⟩,⟨Z2342,Z6314,Z2342,Z2342⟩,⟨(R u127 Z3248 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,Z4732,Z618,Z618⟩,⟨(R u26 Z1519 26),(R Z5728 u48 48),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2595 49),Z6483,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3528,(R Z7319 u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z757 79),(R Z4899 u48 48),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u100 Z1870 100) u104 104),Z5882,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2881,Z6615,Z2881,Z2881⟩,⟨Z3735,(R (R Z7518 u88 88) u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4138,Z7680,(R u100 Z180 100)⟩,⟨Z1171,(R Z5145 u120 120),Z1171,Z1171⟩,⟨Z2145,Z6123,Z2145,Z2145⟩,⟨(R u63 Z3126 63),(R Z6932 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4536,(R Z7826 u104 104),(R u1 Z411 1)⟩,⟨Z1404,(R Z5312 u20 20),Z1404,Z1404⟩,⟨(R u102 Z2382 102),(R Z6362 u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3265 63),Z7116,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z686,(R Z4764 u48 48),Z686,Z686⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5751 u120 120),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2652,(R Z6518 u94 94),Z2652,Z2652⟩,⟨Z3596,(R Z7406 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4931 u20 20) u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1917,Z5996,Z1917,Z1917⟩,⟨Z2965,Z6656,Z2965,Z2965⟩,⟨Z3813,(R Z7541 u88 88),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4202 u20 20),(R Z7707 u94 94),(R u65 Z238 65)⟩,⟨(R Z1207 u20 20),(R Z5183 u48 48),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2212,Z6152,Z2212,Z2212⟩,⟨Z3183,Z6980,Z3183,Z3183⟩⟩,⟨⟨(R u26 Z469 26),(R Z4654 u106 106),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1464,(R Z5493 u106 106),Z1464,Z1464⟩,⟨(R Z2501 u104 104),(R Z6387 u88 88),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3320,Z7139,Z3320,Z3320⟩⟩,⟨⟨Z712,Z4811,Z712,Z712⟩,⟨(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50),(R Z5833 u48 48),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50)⟩,⟨(R u49 Z2719 49),Z6552,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3644,(R Z7443 u94 94),Z3644,Z3644⟩⟩,⟨⟨Z967,(R (R Z5005 u76 76) u106 106),Z967,Z967⟩,⟨(R (R u102 Z1976 102) u104 104),Z6024,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z3018,Z6688,Z3018,Z3018⟩,⟨Z3868,(R Z7559 u88 88),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R Z7564 u88 88),(R u65 Z21 65)⟩,⟨Z1016,(R Z5030 u76 76),Z1016,Z1016⟩,⟨Z1989,Z6031,Z1989,Z1989⟩,⟨(R u127 Z3049 127),Z6700,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z269 u2 2) u38 38),(R Z4232 u20 20),(R (R Z7717 u94 94) u104 104),(R (R Z269 u2 2) u38 38)⟩,⟨Z1277,(R Z5211 u20 20),Z1277,Z1277⟩,⟨Z2229,Z6163,Z2229,Z2229⟩,⟨Z3197,(R Z6986 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4664 u106 106) u120 120),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1471,(R Z5504 u48 48),Z1471,Z1471⟩,⟨(R u49 Z2514 49),(R Z6396 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,Z7151,Z3352,Z3352⟩⟩,⟨⟨(R Z721 u94 94),Z4838,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1782,(R (R Z5840 u106 106) u120 120),Z1782,Z1782⟩,⟨(R u113 Z2738 113),Z6562,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3663,Z7485,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4034 u48 48),Z7622,(R u65 Z68 65)⟩,⟨(R Z1072 u86 86),(R (R Z5052 u48 48) u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6071,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3092,(R Z6782 u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z334 79),Z4366,Z7747,(R u79 Z334 79)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R Z5263 u20 20),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R u100 Z2285 100),Z6288,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R Z3226 u94 94),(R Z7057 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4710 u48 48) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1508 22),(R Z5659 u48 48),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2538 113),Z6444,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,Z7171,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4885 u48 48) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1852 100),(R Z5858 u48 48),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u127 Z2846 127),Z6595,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3713,(R Z7507 u88 88),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4098 u76 76),(R Z7642 u94 94),(R u65 Z130 65)⟩,⟨(R u22 (R u18 Z1093 18) 22),Z5116,(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨(R Z2133 u106 106),Z6100,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3114,Z6880,Z3114,Z3114⟩⟩,⟨⟨Z377,(R Z4488 u106 106),Z7788,Z377⟩,⟨Z1388,(R (R Z5300 u20 20) u120 120),Z1388,Z1388⟩,⟨Z2348,Z6338,Z2348,Z2348⟩,⟨(R u127 Z3253 127),(R Z7093 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z643,(R Z4740 u76 76),Z643,Z643⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5736 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2621 113),(R Z6494 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3542,(R Z7352 u94 94),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z763 15),(R Z4908 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1893 u38 38),Z5960,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2932 49),Z6624,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3756,(R Z7525 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4160,(R Z7689 u94 94),(R u1 Z200 1)⟩,⟨Z1181,Z5167,Z1181,Z1181⟩,⟨Z2150,Z6131,Z2150,Z2150⟩,⟨(R u127 Z3152 127),(R Z6947 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4548,Z7837,(R u65 Z437 65)⟩,⟨Z1425,(R Z5460 u48 48),Z1425,Z1425⟩,⟨Z2390,(R Z6368 u88 88),Z2390,Z2390⟩,⟨(R u63 Z3273 63),(R (R Z7121 u94 94) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z692,(R (R Z4777 u20 20) u106 106),Z692,Z692⟩,⟨Z1659,(R Z5822 u106 106),Z1659,Z1659⟩,⟨(R u100 Z2681 100),(R Z6526 u94 94),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3617,(R Z7423 u94 94),Z3617,Z3617⟩⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R (R Z4936 u20 20) u76 76),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u102 Z1958 102),(R Z6004 u104 104),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u26 Z2981 26),Z6667,(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3830,(R (R Z7547 u88 88) u104 104),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R Z7571 u104 104),(R u65 Z25 65)⟩,⟨(R Z1020 u82 82),(R (R Z5036 u76 76) u106 106),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2015,Z6044,Z2015,Z2015⟩,⟨(R u127 Z3057 127),Z6706,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z284,(R (R Z4244 u20 20) u120 120),(R Z7723 u94 94),Z284⟩,⟨(R Z1285 u90 90),(R Z5236 u20 20),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2238,Z6242,Z2238,Z2238⟩,⟨Z3201,(R Z6991 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4676,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1494 u94 94),(R Z5604 u48 48),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2526 113),Z6402,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R Z7156 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z727 15),Z4853,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1788 u36 36),(R Z5845 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2745 113),Z6568,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3686,(R Z7491 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4042,Z7629,(R u1 Z90 1)⟩,⟨(R u22 Z1078 22),(R Z5056 u76 76),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2084,Z6080,Z2084,Z2084⟩,⟨Z3099,(R Z6803 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z343 79),Z4440,Z7756,(R u79 Z343 79)⟩,⟨(R u26 Z1311 26),(R Z5267 u20 20),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2312,(R Z6296 u88 88),Z2312,Z2312⟩,⟨(R u63 Z3232 63),(R Z7071 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z585,(R Z4716 u48 48),Z585,Z585⟩,⟨(R u26 Z1512 26),(R Z5688 u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2569 113),Z6456,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3463,(R Z7308 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z749 79),Z4889,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1859 100),(R (R Z5863 u48 48) u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u127 Z2852 127),Z6599,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3722,(R Z7511 u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u20 20) u36 36),(R (R Z4108 u48 48) u76 76),Z7651,(R (R (R Z164 u2 2) u20 20) u36 36)⟩,⟨(R u22 Z1100 22),Z5127,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2138,Z6111,Z2138,Z2138⟩,⟨Z3118,Z6895,Z3118,Z3118⟩⟩,⟨⟨(R Z400 u88 88),(R Z4502 u120 120),Z7807,(R Z400 u88 88)⟩,⟨Z1393,(R (R Z5304 u20 20) u120 120),Z1393,Z1393⟩,⟨Z2367,Z6346,Z2367,Z2367⟩,⟨(R u127 Z3257 127),Z7102,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4749 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5740 u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6500 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3574,Z7365,Z3574,Z3574⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4917 u48 48) u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1899 102),(R Z5975 u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2947 113),(R Z6632 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3773,(R Z7530 u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4174 u48 48),(R Z7693 u94 94),(R u1 Z213 1)⟩,⟨Z1190,(R Z5173 u106 106),Z1190,Z1190⟩,⟨Z2154,Z6139,Z2154,Z2154⟩,⟨(R u127 Z3163 127),(R Z6953 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4624 u106 106),Z7846,(R u65 Z447 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5481 u106 106),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6373 u88 88) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3296 127),Z7128,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z696,(R Z4782 u20 20),Z696,Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5826,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2689 100),Z6535,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3632,(R Z7435 u94 94),Z3632,Z3632⟩⟩,⟨⟨Z951,(R (R Z4963 u76 76) u120 120),Z951,Z951⟩,⟨(R u102 Z1968 102),Z6012,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3002,Z6675,Z3002,Z3002⟩,⟨Z3854,(R (R Z7551 u88 88) u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3978,(R Z7582 u94 94),(R u65 Z30 65)⟩,⟨(R u22 Z1025 22),(R (R Z5040 u76 76) u106 106),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2024 u104 104),Z6052,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3068,Z6712,Z3068,Z3068⟩⟩,⟨⟨(R Z294 u86 86),Z4322,(R Z7728 u94 94),(R Z294 u86 86)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R (R Z5244 u20 20) u120 120),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2245,(R Z6252 u94 94),Z2245,Z2245⟩,⟨Z3209,(R Z7020 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z518 15),Z4688,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1499,(R (R Z5634 u48 48) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z6410,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3433,Z7161,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z732 15),Z4857,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1798 100),(R (R Z5850 u106 106) u120 120),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2774 u38 38) u50 50),Z6579,(R (R Z2774 u38 38) u50 50),(R (R Z2774 u38 38) u50 50)⟩,⟨Z3692,(R Z7499 u88 88),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4056 u20 20) u76 76),(R Z7633 u94 94),(R u65 Z115 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R (R Z5069 u20 20) u48 48),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z2104,Z6088,Z2104,Z2104⟩,⟨Z3106,Z6827,Z3106,Z3106⟩⟩,⟨⟨Z353,(R Z4458 u120 120),Z7761,Z353⟩,⟨Z1363,(R Z5290 u20 20),Z1363,Z1363⟩,⟨Z2326,Z6310,Z2326,Z2326⟩,⟨(R u63 Z3239 63),(R Z7085 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z589,(R Z4724 u120 120),Z589,Z589⟩,⟨Z1516,(R (R Z5702 u48 48) u120 120),Z1516,Z1516⟩,⟨(R u113 Z2575 113),Z6476,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3500,(R Z7315 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z753 79),(R Z4894 u48 48),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5870 u48 48) u120 120),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2872,Z6608,Z2872,Z2872⟩,⟨Z3727,(R (R (R Z7515 u88 88) u94 94) u104 104),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4120 u76 76),Z7673,(R u100 Z174 100)⟩,⟨Z1154,Z5140,Z1154,Z1154⟩,⟨Z2142,Z6118,Z2142,Z2142⟩,⟨Z3122,Z6900,Z3122,Z3122⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4524,(R Z7822 u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1398 26),(R (R Z5309 u20 20) u48 48),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u102 Z2376 102),(R Z6356 u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3261 127),Z7108,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4761 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1629,(R Z5748 u48 48),Z1629,Z1629⟩,⟨(R u113 Z2636 113),(R Z6512 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3591,(R Z7399 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4926 u20 20) u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1906 102),Z5991,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2956 113),(R Z6648 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3799,(R Z7537 u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4184,(R Z7700 u94 94),(R u65 Z227 65)⟩,⟨(R u22 Z1197 22),(R Z5177 u106 106),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2159,Z6148,Z2159,Z2159⟩,⟨Z3175,(R Z6957 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z455,(R Z4636 u48 48),Z455,Z455⟩,⟨(R Z1445 u76 76),(R (R Z5490 u48 48) u106 106),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6379 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,Z7133,Z3317,Z3317⟩⟩,⟨⟨Z706,Z4807,Z706,Z706⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5830,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),Z6547,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3639,(R Z7440 u94 94),Z3639,Z3639⟩⟩,⟨⟨Z964,(R (R Z4988 u76 76) u120 120),Z964,Z964⟩,⟨(R (R u102 Z1972 102) u104 104),Z6020,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6683,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3863,(R Z7556 u88 88),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4002,(R Z7587 u94 94),(R u65 Z62 65)⟩,⟨Z1065,(R (R Z5044 u76 76) u120 120),Z1065,Z1065⟩,⟨Z2029,Z6063,Z2029,Z2029⟩,⟨Z3085,Z6742,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z317 15),(R Z4344 u106 106),(R Z7732 u94 94),(R u15 Z317 15)⟩,⟨(R u26 Z1298 26),(R (R Z5251 u20 20) u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R (R Z2263 u36 36) u48 48),Z6272,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3217,Z7029,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z550 79),(R Z4698 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1504,(R (R Z5647 u48 48) u120 120),Z1504,Z1504⟩,⟨(R u113 Z2534 113),Z6432,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3445,Z7166,Z3445,Z3445⟩⟩,⟨⟨(R u15 Z741 15),Z4878,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,(R Z5854 u120 120),Z1817,Z1817⟩,⟨Z2806,Z6587,Z2806,Z2806⟩,⟨Z3699,(R Z7503 u88 88),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4080 u76 76),(R Z7638 u94 94),(R u65 Z126 65)⟩,⟨(R u22 (R u18 Z1087 18) 22),Z5091,(R u22 (R u18 Z1087 18) 22),(R u22 (R u18 Z1087 18) 22)⟩,⟨Z2125,Z6095,Z2125,Z2125⟩,⟨Z3110,(R Z6838 u94 94),Z3110,Z3110⟩⟩,⟨⟨Z365,Z4470,Z7767,Z365⟩,⟨Z1370,(R (R (R Z5295 u20 20) u106 106) u120 120),Z1370,Z1370⟩,⟨Z2343,Z6319,Z2343,Z2343⟩,⟨(R u127 Z3249 127),(R Z7089 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4733 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u22 Z1520 22),(R Z5729 u120 120),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2596 49),Z6484,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3531,Z7327,Z3531,Z3531⟩⟩,⟨⟨Z758,(R Z4900 u48 48),Z758,Z758⟩,⟨Z1871,Z5883,Z1871,Z1871⟩,⟨Z2883,Z6616,Z2883,Z2883⟩,⟨Z3739,(R (R Z7519 u88 88) u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4140,Z7681,(R u100 Z183 100)⟩,⟨(R Z1176 u88 88),Z5146,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2146,Z6124,Z2146,Z2146⟩,⟨(R u63 Z3127 63),Z6934,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4538 u48 48),(R Z7829 u104 104),(R u1 Z415 1)⟩,⟨(R u26 Z1406 26),(R Z5436 u106 106),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u102 Z2383 102),(R Z6363 u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3266 63),Z7117,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z688,(R Z4765 u120 120),Z688,Z688⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5817 u106 106),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R (R Z2668 u36 36) u50 50),(R Z6519 u94 94),(R (R Z2668 u36 36) u50 50),(R (R Z2668 u36 36) u50 50)⟩,⟨Z3613,(R Z7408 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4932 u20 20) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,Z5998,Z1923,Z1923⟩,⟨Z2966,Z6659,Z2966,Z2966⟩,⟨Z3823,(R Z7542 u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4204 u20 20),(R Z7710 u94 94),(R u65 Z239 65)⟩,⟨Z1235,(R (R Z5187 u48 48) u120 120),Z1235,Z1235⟩,⟨Z2214,Z6155,Z2214,Z2214⟩,⟨Z3189,(R Z6982 u94 94),Z3189,Z3189⟩⟩,⟨⟨(R u26 Z471 26),(R Z4656 u106 106),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1465,(R Z5495 u48 48),Z1465,Z1465⟩,⟨(R Z2502 u104 104),(R Z6388 u88 88),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3321,Z7141,Z3321,Z3321⟩⟩,⟨⟨Z715,Z4827,Z715,Z715⟩,⟨(R (R (R Z1736 u2 2) u36 36) u50 50),(R Z5834 u48 48),(R (R (R Z1736 u2 2) u36 36) u50 50),(R (R (R Z1736 u2 2) u36 36) u50 50)⟩,⟨(R u113 Z2727 113),Z6555,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3645,Z7451,Z3645,Z3645⟩⟩,⟨⟨Z969,(R (R Z5008 u48 48) u76 76),Z969,Z969⟩,⟨Z1977,Z6026,Z1977,Z1977⟩,⟨(R u63 Z3024 63),Z6691,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3873,(R Z7560 u88 88),Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36018 ok36018)
