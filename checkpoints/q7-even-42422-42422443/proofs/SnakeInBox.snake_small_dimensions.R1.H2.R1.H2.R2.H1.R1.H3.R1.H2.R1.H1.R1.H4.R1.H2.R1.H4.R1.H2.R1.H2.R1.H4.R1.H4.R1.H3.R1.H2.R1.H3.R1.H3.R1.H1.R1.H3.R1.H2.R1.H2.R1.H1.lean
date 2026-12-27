import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s24562 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214061338670) (lf 57349) (lf 57349)) (node (lf 1974447) (lf 9298059832039456702516) (lf 1974447) (lf 1974447)) (node (lf 64327135158293) (lf 13153894438) (lf 64327135158293) (lf 64327135158293)) (lf 1153060609606910140)) (node (node (lf 9887652990688889487364) (lf 16644595832) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1531963) (lf 138551887888456) (lf 1531963) (lf 1531963)) (node (lf 68725718605909) (lf 14496366680) (lf 68725718605909) (lf 68725718605909)) (lf 3473689)) (node (node (lf 5838921751) (lf 105558753935384) (lf 5838921751) (lf 5838921751)) (node (lf 96718788228421268288241696) (lf 13289119814) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7181262891) (lf 945866980207509578) (lf 7181262891) (lf 7181262891)) (lf 3277139)) (node (node (lf 221207) (lf 864793387331960876) (lf 221207) (lf 221207)) (node (lf 15772377291) (lf 108861046964236) (lf 15772377291) (lf 15772377291)) (lf 112434676543674628493180980) (lf 878300893047848976))) (node (node (node (lf 1335435) (lf 12215148598) (lf 1335435) (lf 1335435)) (node (lf 102816485367955) (lf 8855301946572114755638) (lf 102816485367955) (lf 102816485367955)) (node (lf 119311441748167) (lf 11409457194) (lf 119311441748167) (lf 119311441748167)) (lf 2105591)) (node (node (lf 13892722831) (lf 9150422809263519252496) (lf 13892722831) (lf 13892722831)) (node (lf 9224227823600260169882) (lf 1117012562409111636) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 909820588183715882) (lf 1827035) (lf 1827035)) (lf 3162411)) (node (node (lf 3959660571) (lf 1117024657037197336) (lf 3959660571) (lf 3959660571)) (node (lf 11953940559313576148996) (lf 1564788) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16175177963) (lf 3277149)) (node (node (lf 1564815) (lf 1135017065582231596) (lf 1564815) (lf 1564815)) (node (lf 120959836651660) (lf 7969939272735994298380) (lf 120959836651660) (lf 120959836651660)) (lf 2039929) (lf 1135014318145765392))) (node (node (node (lf 4765048839) (lf 981890282822516800) (lf 4765048839) (lf 4765048839)) (node (lf 64325524332597) (lf 900822185693216826) (lf 64325524332597) (lf 64325524332597)) (node (lf 48934106603545) (lf 14496235576) (lf 48934106603545) (lf 48934106603545)) (lf 8658067577)) (node (node (lf 1543675923) (lf 85764859985944) (lf 1543675923) (lf 1543675923)) (node (lf 68723839311901) (lf 118760074371160) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 115456506216504) (lf 1990891) (lf 1990891)) (lf 3391803)) (node (node (lf 51129237020685) (lf 100066027552796) (lf 51129237020685) (lf 51129237020685)) (node (lf 127007083520135) (lf 972886377539240006) (lf 127007083520135) (lf 127007083520135)) (lf 16040911055) (lf 3539313)) (node (node (lf 1400995) (lf 100067235512366) (lf 1400995) (lf 1400995)) (node (lf 1071978770998050958) (lf 9933062164) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8389615707) (lf 819744752848519196))) (node (node (node (lf 5033517067) (lf 1335380) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407855638) (lf 1116998268757901376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 120959433146436) (lf 51133398278219) (lf 51133398278219)) (lf 3285391)) (node (node (lf 46731190542357) (lf 138546786959384) (lf 46731190542357) (lf 46731190542357)) (node (lf 1135012671898730676) (lf 891794096455729172) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 7047274567) (lf 103361878491196) (lf 7047274567) (lf 7047274567)) (lf 3162439)) (node (node (lf 103914654638221) (lf 136349911810076) (lf 103914654638221) (lf 103914654638221)) (node (lf 7047028805) (lf 1062968266563772504) (lf 7047028805) (lf 7047028805)) (lf 7852679251) (lf 3416479)) (node (node (lf 8633913991695749628042) (lf 8855256909476329340980) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605092909203) (lf 891794097865015316) (lf 133605092909203) (lf 133605092909203)) (lf 68727329235005) (lf 102265520603180)))) (node (node (node (node (lf 90119) (lf 900818892459933748) (lf 90119) (lf 90119)) (node (lf 1974417) (lf 1080962874132299828) (lf 1974417) (lf 1974417)) (node (lf 64327403610181) (lf 852006) (lf 64327403610181) (lf 64327403610181)) (lf 1153060608667254972)) (node (node (lf 10537279629) (lf 819734300642705424) (lf 10537279629) (lf 10537279629)) (node (lf 94905178124558541550600218) (lf 13825114190) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1567320846287716436) (lf 129757136912476) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3440925)) (node (node (lf 14429642887) (lf 1135012667535654936) (lf 14429642887) (lf 14429642887)) (node (lf 17248559293) (lf 14094426194) (lf 17248559293) (lf 17248559293)) (node (lf 15906726059) (lf 972892976018292818) (lf 15906726059) (lf 15906726059)) (lf 3490135)) (node (node (lf 778263) (lf 1135009369000722476) (lf 778263) (lf 778263)) (node (lf 8634058124478159274122) (lf 9396092940) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8121147447) (lf 878307490117713936))) (node (node (node (lf 7158066364012550996100) (lf 1135014320695902262) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8929061901273753084066) (lf 113261912113206) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 119311441649815) (lf 108863597101106) (lf 119311441649815) (lf 119311441649815)) (lf 2056439)) (node (node (lf 13892706439) (lf 900799095949033488) (lf 13892706439) (lf 13892706439)) (node (lf 35738222026781) (lf 1117024657037197396) (lf 35738222026781) (lf 35738222026781)) (node (lf 942181) (lf 103361072824376) (lf 942181) (lf 942181)) (lf 3408175)) (node (node (lf 10537361555) (lf 85767544471580) (lf 10537361555) (lf 10537361555)) (node (lf 13490495621) (lf 801734198536060970) (lf 13490495621) (lf 13490495621)) (lf 16980517101) (lf 3178857)) (node (node (lf 4362346525) (lf 688172) (lf 4362346525) (lf 4362346525)) (node (lf 1695823) (lf 9932423188) (lf 1695823) (lf 1695823)) (lf 66528305946681) (lf 105564055535640))) (node (node (node (lf 13355835527) (lf 1135012670153392192) (lf 13355835527) (lf 13355835527)) (node (lf 103915996995733) (lf 981886979388637242) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526426865737) (lf 950328) (lf 66526426865737) (lf 66526426865737)) (lf 8658034753)) (node (node (lf 10134659219) (lf 10469212184) (lf 10134659219) (lf 10134659219)) (node (lf 68723570745373) (lf 9396019212) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990819) (lf 120954064437304) (lf 1990819) (lf 1990819)) (lf 3408193)) (node (node (lf 85837127663781805736280084) (lf 9150422815860589019164) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466157489772093634) (lf 108859436351551) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1974385) (lf 3309941)) (node (node (lf 88859811120685952352403462) (lf 109962840309806) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302198289) (lf 909808493555810324) (lf 5302198289) (lf 5302198289)) (lf 16980599019) (lf 927831143905607708))) (node (node (node (lf 11476770955) (lf 981902379597906006) (lf 11476770955) (lf 11476770955)) (node (lf 1107989974220161174) (lf 138551351017536) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 104576584825608357357895706) (lf 118760544075846) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326221)) (node (node (lf 83418980840616371454885892) (lf 900818886352863256) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564735) (lf 990873288258060308) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 909834884653596740) (lf 16040911047) (lf 16040911047)) (lf 3162443)) (node (node (lf 121506572181645) (lf 819754091852234796) (lf 121506572181645) (lf 121506572181645)) (node (lf 13490512069) (lf 81373255860236) (lf 13490512069) (lf 13490512069)) (lf 16577880243) (lf 3359103)) (node (node (lf 59927477723149) (lf 102266661453876) (lf 59927477723149) (lf 59927477723149)) (node (lf 1089988771729391762) (lf 7969939277134040809492) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 114852675792889672658288700) (lf 10939433004)))) (node (node (node (node (lf 1138821) (lf 12080930868) (lf 1138821) (lf 1138821)) (node (lf 32439284441139) (lf 131953475846196) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995510293) (lf 11408965674) (lf 51132995510293) (lf 51132995510293)) (lf 1056863)) (node (node (lf 3154255887) (lf 9664036880) (lf 3154255887) (lf 3154255887)) (node (lf 103916399583387) (lf 119860592590926) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853149) (lf 15838642284) (lf 14832853149) (lf 14832853149)) (lf 3359007)) (node (node (lf 31338296188949) (lf 13825064984) (lf 31338296188949) (lf 31338296188949)) (node (lf 614467) (lf 14967046232) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 990910673062690904) (lf 15772246187) (lf 15772246187)) (lf 3227993)) (node (node (lf 1319063) (lf 12885426220) (lf 1319063) (lf 1319063)) (node (lf 15906611403) (lf 972854491232010252) (lf 15906611403) (lf 15906611403)) (lf 16712130775) (lf 981874338628845584))) (node (node (node (lf 4630683653) (lf 12483584058) (lf 4630683653) (lf 4630683653)) (node (lf 1482805) (lf 119858981978166) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 120958225186866) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2023663)) (node (node (lf 1224996691971784716) (lf 9664364560) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33539064438813) (lf 138552827412566) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925349) (lf 945863679390810168) (lf 1925349) (lf 1925349)) (lf 3162419)) (node (node (lf 12550627475) (lf 95667980976156) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821735768226848834) (lf 891820484734795844) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 7584211023) (lf 3178861)) (node (node (lf 10805813393) (lf 14630469676) (lf 10805813393) (lf 10805813393)) (node (lf 5302181903) (lf 107762072190996) (lf 5302181903) (lf 5302181903)) (lf 113643749955258445145505848) (lf 117658683621400))) (node (node (node (lf 1646727) (lf 13423370312) (lf 1646727) (lf 1646727)) (node (lf 103366241173652) (lf 131953878499386) (lf 103366241173652) (lf 103366241173652)) (node (lf 12691900403601495457864) (lf 120958896275516) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 17249050817)) (node (node (lf 12013723795) (lf 100059182366744) (lf 12013723795) (lf 12013723795)) (node (lf 103916399665309) (lf 945832893937762316) (lf 103916399665309) (lf 103916399665309)) (node (lf 7852597349) (lf 8117450201319434911804) (lf 7852597349) (lf 7852597349)) (lf 3522881)) (node (node (lf 86322065875085) (lf 9298023790048298139676) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 1062960569982378058) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8657969257) (lf 3424633)) (node (node (lf 32438747488267) (lf 131953073193006) (lf 32438747488267) (lf 32438747488267)) (node (lf 184723188547600) (lf 7969840197942238478356) (lf 184723188547600) (lf 184723188547600)) (lf 16846315707) (lf 981891931620196380))) (node (node (node (lf 11476885643) (lf 14631067738) (lf 11476885643) (lf 11476885643)) (node (lf 66524279136309) (lf 963880277192114248) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003407855819) (lf 118760812511306) (lf 138003407855819) (lf 138003407855819)) (lf 3457297)) (node (node (lf 85771907383428) (lf 864791188308672536) (lf 85771907383428) (lf 85771907383428)) (node (lf 516143) (lf 12819185706) (lf 516143) (lf 516143)) (node (lf 108807751488355205487820872) (lf 8117540277710028996676) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3178833)) (node (node (lf 8117288054694580748428) (lf 98961684070444) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663051) (lf 7969660049559096819724) (lf 1663051) (lf 1663051)) (lf 1126035163082014898) (lf 3473791)) (node (node (lf 11142328850567594819598) (lf 105565196386356) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933972369477) (lf 972858891157831700) (lf 48933972369477) (lf 48933972369477)) (lf 139105067180253) (lf 1335340)))) (node (node (node (node (lf 1138823) (lf 1135014320561684532) (lf 1138823) (lf 1138823)) (node (lf 92487031319405306755432466) (lf 9297996782744185028662) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103367511432038939215151174) (lf 118758665027626) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 974943)) (node (node (lf 5301985295) (lf 7084369458605781860368) (lf 5301985295) (lf 5301985295)) (node (lf 7010609527555859234970) (lf 981902372551442516) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826911) (lf 6979780646) (lf 1826911) (lf 1826911)) (lf 3490079)) (node (node (lf 10330573028832560988180) (lf 14630469656) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1663171) (lf 852063) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314408036) (lf 129750157590632) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3440987)) (node (node (lf 1269903) (lf 109956800512044) (lf 1269903) (lf 1269903)) (node (lf 14832672909) (lf 8117414146134136815628) (lf 14832672909) (lf 14832672909)) (lf 16577781975) (lf 1080953530431176720))) (node (node (node (lf 10000375941) (lf 1135014320964337722) (lf 10000375941) (lf 10000375941)) (node (lf 33538661834773) (lf 7379562422871689527354) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798001593970114710) (lf 12616958008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1958079)) (node (node (lf 1187981) (lf 9150566924451595370512) (lf 1187981) (lf 1187981)) (node (lf 35738221977629) (lf 136355548954736) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925351) (lf 990900775847247928) (lf 1925351) (lf 1925351)) (lf 3375413)) (node (node (lf 14698373275) (lf 98966515908636) (lf 14698373275) (lf 14698373275)) (node (lf 127007486189767) (lf 990899676537126980) (lf 127007486189767) (lf 127007486189767)) (lf 16175194343) (lf 3375473)) (node (node (lf 1335331) (lf 1117024657037197356) (lf 1335331) (lf 1335331)) (node (lf 131405532717199) (lf 118757188632596) (lf 131405532717199) (lf 131405532717199)) (lf 16712122584) (lf 138549404860440))) (node (node (node (lf 109960827551876) (lf 13826023502) (lf 109960827551876) (lf 109960827551876)) (node (lf 31339772796951) (lf 9150485886046581620800) (lf 31339772796951) (lf 31339772796951)) (node (lf 16644776150) (lf 108864805060676) (lf 16644776150) (lf 16644776150)) (lf 1157563659344281792)) (node (node (lf 14161436819) (lf 113254932512792) (lf 14161436819) (lf 14161436819)) (node (lf 139101174472885) (lf 1062926485121916940) (lf 139101174472885) (lf 139101174472885)) (node (lf 7852564549) (lf 972880880585080892) (lf 7852564549) (lf 7852564549)) (lf 3227973)) (node (node (lf 121508719730843) (lf 10469670940) (lf 121508719730843) (lf 121508719730843)) (node (lf 57729259987013) (lf 115455701016658) (lf 57729259987013) (lf 57729259987013)) (lf 140753663541484) (lf 3187075)) (node (node (lf 837765199679471754) (lf 7084369478396991160372) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102158438020455122562727954) (lf 8117450179329202356244) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 9298289549712696230074) (lf 1135014318951071772))) (node (node (node (lf 1155085) (lf 1135026965952036954) (lf 1155085) (lf 1155085)) (node (lf 35737953542169) (lf 117661166649416) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956933029675162) (lf 120960372670546) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326229)) (node (node (lf 98966516703364) (lf 1080963973643681816) (lf 98966516703364) (lf 98966516703364)) (node (lf 1564847) (lf 12819333180) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860028488) (lf 107759925002308) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3293521)) (node (node (lf 8117414157133615890572) (lf 864791188308672556) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12175328519691862294538) (lf 97865930522636) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 68727329169461) (lf 89619861536784)) (node (node (lf 131403384971407) (lf 7600959377255090946100) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045651) (lf 11408850982) (lf 64327672045651) (lf 64327672045651)) (lf 141304224653501) (lf 136352529055788))))) (node (node (node (node (node (lf 90117) (lf 11678277678) (lf 90117) (lf 90117)) (node (lf 16174669969) (lf 113261777895476) (lf 16174669969) (lf 16174669969)) (node (lf 51133264076869) (lf 13288128550) (lf 51133264076869) (lf 51133264076869)) (lf 1153060609606779068)) (node (node (lf 9731940491) (lf 16912769148) (lf 9731940491) (lf 9731940491)) (node (lf 33539064487979) (lf 9150666034429723279432) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398294557) (lf 129756868477016) (lf 51133398294557) (lf 51133398294557)) (lf 3490073)) (node (node (lf 12282159251) (lf 12885426200) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705601568) (lf 13288333382) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040960235) (lf 972888577971781706) (lf 16040960235) (lf 16040960235)) (lf 3359063)) (node (node (lf 221199) (lf 900822184887795756) (lf 221199) (lf 221199)) (node (lf 14698504331) (lf 115458116829196) (lf 14698504331) (lf 14698504331)) (lf 112434676557187076642734132) (lf 819744752043212816))) (node (node (node (lf 1597579) (lf 13087719478) (lf 1597579) (lf 1597579)) (node (lf 102816619585683) (lf 9150449851752004452406) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804250415315) (lf 11945836594) (lf 135804250415315) (lf 135804250415315)) (lf 2105583)) (node (node (lf 11745222795) (lf 7600923328666862616592) (lf 11745222795) (lf 11745222795)) (node (lf 1548349) (lf 16107044948) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 972870983906426922) (lf 1827031) (lf 1827031)) (lf 3244331)) (node (node (lf 6107144219) (lf 810733698323677212) (lf 6107144219) (lf 6107144219)) (node (lf 97926681115941660810297348) (lf 950367) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16980484331) (lf 3318163)) (node (node (lf 8191210140627507527822) (lf 113255335444524) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129755929673868) (lf 945832895347048460) (lf 129755929673868) (lf 129755929673868)) (lf 66528440295481) (lf 10939105304))) (node (node (node (lf 1171591) (lf 12886237248) (lf 1171591) (lf 1171591)) (node (lf 64325255864341) (lf 109963645616186) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526426882121) (lf 14764703800) (lf 66526426882121) (lf 66526426882121)) (lf 8658067569)) (node (node (lf 3422724115) (lf 819740897712504856) (lf 3422724115) (lf 3422724115)) (node (lf 33538661785629) (lf 12818645087) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925315) (lf 990910671452045368) (lf 1925315) (lf 1925315)) (lf 3506491)) (node (node (lf 51131384569877) (lf 9150404801462079504412) (lf 51131384569877) (lf 51131384569877)) (node (lf 127008023109831) (lf 990900776048754758) (lf 127008023109831) (lf 127008023109831)) (lf 16040911023) (lf 3178869)) (node (node (lf 1466531) (lf 102266258800686) (lf 1466531) (lf 1466531)) (node (lf 1071978770998018190) (lf 6567806583544469602324) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8389615675) (lf 878301993364799516))) (node (node (node (lf 80396297311661228071944203) (lf 1597524) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 135801968418967) (lf 119859653066816) (lf 135801968418967) (lf 135801968418967)) (node (lf 67626072694859) (lf 13154189380) (lf 67626072694859) (lf 67626072694859)) (lf 3293443)) (node (node (lf 46732801155093) (lf 11677319192) (lf 46732801155093) (lf 46732801155093)) (node (lf 1135012671898730652) (lf 909808494965243924) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274535) (lf 8117459212916736180292) (lf 7047274535) (lf 7047274535)) (lf 3211591)) (node (node (lf 121506840682637) (lf 138548935098396) (lf 121506840682637) (lf 121506840682637)) (node (lf 57730333745221) (lf 120953259155548) (lf 57730333745221) (lf 57730333745221)) (lf 7852679219) (lf 3441021)) (node (node (lf 33538124898317) (lf 9150404814656219037748) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605361344659) (lf 7748542319452104507412) (lf 133605361344659) (lf 133605361344659)) (lf 68726792364093) (lf 105564055535660)))) (node (node (node (node (lf 155659) (lf 963877534721294388) (lf 155659) (lf 155659)) (node (lf 16174817425) (lf 1135006070466052148) (lf 16174817425) (lf 16174817425)) (node (lf 48933972254741) (lf 15838576678) (lf 48933972254741) (lf 48933972254741)) (lf 1056891)) (node (node (lf 10537246853) (lf 864770297587499024) (lf 10537246853) (lf 10537246853)) (node (lf 103916399648939) (lf 1117005965339295822) (lf 103916399648939) (lf 103916399648939)) (node (lf 1567320846287716380) (lf 14764900444) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3473693)) (node (node (lf 14429905047) (lf 109956800512024) (lf 14429905047) (lf 14429905047)) (node (lf 1153027620231151776) (lf 14093639762) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040943819) (lf 990907374527807570) (lf 16040943819) (lf 16040943819)) (lf 3539287)) (node (node (lf 516111) (lf 900825483422728236) (lf 516111) (lf 516111)) (node (lf 14832722117) (lf 129751768203276) (lf 14832722117) (lf 14832722117)) (lf 7986667575) (lf 89619862028304))) (node (node (node (lf 1089541) (lf 864793393975787578) (lf 1089541) (lf 1089541)) (node (lf 8929043885775664726162) (lf 963870381587464246) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164807) (lf 111062620389426) (lf 135804116164807) (lf 135804116164807)) (lf 2056431)) (node (node (lf 13892968591) (lf 109960827043856) (lf 13892968591) (lf 13892968591)) (node (lf 68723839311931) (lf 119861129461846) (lf 68723839311931) (lf 68723839311931)) (node (lf 942183) (lf 1062952873400696888) (lf 942183) (lf 942183)) (lf 3457327)) (node (node (lf 10537361547) (lf 10469343260) (lf 10537361547) (lf 10537361547)) (node (lf 1026930679425286276) (lf 93464864161834) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16980484325) (lf 3211625)) (node (node (lf 2214797329) (lf 136347495596076) (lf 2214797329) (lf 2214797329)) (node (lf 5302214727) (lf 97866467393556) (lf 5302214727) (lf 5302214727)) (lf 66527500640313) (lf 109962102112280))) (node (node (node (lf 13355901063) (lf 109964249694280) (lf 13355901063) (lf 13355901063)) (node (lf 103366241173652) (lf 12482936890) (lf 103366241173652) (lf 103366241173652)) (node (lf 48933972287513) (lf 108864268189756) (lf 48933972287513) (lf 48933972287513)) (lf 8657969217)) (node (node (lf 10403094675) (lf 1116978477548142616) (lf 10403094675) (lf 10403094675)) (node (lf 106115557187765) (lf 882782499154460684) (lf 106115557187765) (lf 106115557187765)) (node (lf 8929278100447367282850) (lf 129749620686904) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440961)) (node (node (lf 85837127663781805736280076) (lf 7379562406379015110684) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7896134315035445444742) (lf 945866978798223434) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7584211053) (lf 3342709)) (node (node (lf 1400875) (lf 981880382318870574) (lf 1400875) (lf 1400875)) (node (lf 7583948817) (lf 945837291111645204) (lf 7583948817) (lf 7583948817)) (lf 16980599003) (lf 89620667334684))) (node (node (node (lf 13624254603) (lf 14362632278) (lf 13624254603) (lf 13624254603)) (node (lf 135252682399894) (lf 9150666030031676768320) (lf 135252682399894) (lf 135252682399894)) (node (lf 121510733439179) (lf 13288407110) (lf 121510733439179) (lf 121510733439179)) (lf 3375377)) (node (node (lf 99516339626131) (lf 12080021528) (lf 99516339626131) (lf 99516339626131)) (node (lf 532543) (lf 81370840555540) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 7969939303522319876164) (lf 16577781959) (lf 16577781959)) (lf 3195211)) (node (node (lf 121508719730837) (lf 837768490630152236) (lf 121508719730837) (lf 121508719730837)) (node (lf 14564270279) (lf 666609714423037964) (lf 14564270279) (lf 14564270279)) (lf 16846315731) (lf 3383707)) (node (node (lf 1351139265865949226) (lf 9297996781644673400884) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1089990970752647314) (lf 8117513229723985657876) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 114852675792889672121417788) (lf 13086916652)))) (node (node (node (node (lf 1204357) (lf 13087703092) (lf 1204357) (lf 1204357)) (node (lf 32439284424723) (lf 136351522422836) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327672045589) (lf 103365502009386) (lf 64327672045589) (lf 64327672045589)) (lf 1007735)) (node (node (lf 5301739535) (lf 95667175669776) (lf 5301739535) (lf 5301739535)) (node (lf 138001394393259) (lf 131955220676686) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766813) (lf 801734195516096550) (lf 139103053766813) (lf 139103053766813)) (lf 3408159)) (node (node (lf 48932092846101) (lf 688152) (lf 48932092846101) (lf 48932092846101)) (node (lf 680003) (lf 14765514844) (lf 680003) (lf 680003)) (node (lf 9224444023324234301610) (lf 1062968266563846232) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277145)) (node (node (lf 1319055) (lf 1080969471201902636) (lf 1319055) (lf 1319055)) (node (lf 14832722061) (lf 76972793724940) (lf 14832722061) (lf 14832722061)) (lf 16712130743) (lf 981891930814890000))) (node (node (node (lf 1155205) (lf 13087752250) (lf 1155205) (lf 1155205)) (node (lf 33538930286643) (lf 131953610063926) (lf 33538930286643) (lf 33538930286643)) (node (lf 8191327264458147414166) (lf 11946229810) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2023647)) (node (node (lf 9731956877) (lf 1116971880478834704) (lf 9731956877) (lf 9731956877)) (node (lf 68723570860077) (lf 131956025983066) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990885) (lf 990899676335603768) (lf 1990885) (lf 1990885)) (lf 3227955)) (node (node (lf 14698111123) (lf 7084360458003596869660) (lf 14698111123) (lf 14698111123)) (node (lf 98531217785703672605851654) (lf 909834883244310596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7584210991) (lf 3195245)) (node (node (lf 12953329821) (lf 16107044908) (lf 12953329821) (lf 12953329821)) (node (lf 61028197556295) (lf 108861583835156) (lf 61028197556295) (lf 61028197556295)) (lf 140754200477912) (lf 117660831105048))) (node (node (node (lf 1187973) (lf 113262784577614) (lf 1187973) (lf 1187973)) (node (lf 12617949332) (lf 136351925076026) (lf 12617949332) (lf 12617949332)) (node (lf 103972048106303450790821912) (lf 12617318460) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 17249018097)) (node (node (lf 14161207443) (lf 102258474057752) (lf 14161207443) (lf 14161207443)) (node (lf 139100906021045) (lf 972854491702034444) (lf 139100906021045) (lf 139100906021045)) (node (lf 7047258181) (lf 882808888842813500) (lf 7047258181) (lf 7047258181)) (lf 3547567)) (node (node (lf 103914386186389) (lf 900805693018800156) (lf 103914386186389) (lf 103914386186389)) (node (lf 1646665) (lf 111058459639871) (lf 1646665) (lf 1646665)) (lf 13577380161132323242088) (lf 3449251)) (node (node (lf 90068884532266470469812234) (lf 136351119769646) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1728595) (lf 846758101591228436) (lf 1728595) (lf 1728595)) (lf 16846250203) (lf 10940022812))) (node (node (node (lf 13624369291) (lf 14631329882) (lf 13624369291) (lf 13624369291)) (node (lf 35737953558553) (lf 981894675970031688) (lf 35737953558553) (lf 35737953558553)) (node (lf 120410684874907) (lf 13556842570) (lf 120410684874907) (lf 120410684874907)) (lf 3490065)) (node (node (lf 98966516703378) (lf 900819985864507416) (lf 98966516703378) (lf 98966516703378)) (node (lf 1581247) (lf 11409285162) (lf 1581247) (lf 1581247)) (node (lf 13282160193960349040712) (lf 972885279436898372) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3211601)) (node (node (lf 8117414157133615939732) (lf 12080021548) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12175328519692063694914) (lf 666609718449569804) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 68727597867093) (lf 3506559)) (node (node (lf 11745452175) (lf 8855301945472603127860) (lf 11745452175) (lf 11745452175)) (node (lf 64327403610195) (lf 990873288862040084) (lf 64327403610195) (lf 64327403610195)) (lf 139105067180221) (lf 1597484)))) (node (node (node (node (lf 1204359) (lf 837769597188259894) (lf 1204359) (lf 1204359)) (node (lf 102816619602099) (lf 7379562420672666271798) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038939215151126) (lf 120957688315946) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 909407)) (node (node (lf 9731956875) (lf 100065222246416) (lf 9731956875) (lf 9731956875)) (node (lf 9224227824150620029098) (lf 14362001492) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778331) (lf 891820483057057830) (lf 778331) (lf 778331)) (lf 3162407)) (node (node (lf 10330573028833030774806) (lf 16107044888) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1728707) (lf 15838576703) (lf 1728707) (lf 1728707)) (lf 13429734148749317144620) (lf 3473755)) (node (node (lf 1564827) (lf 13422362668) (lf 1564827) (lf 1564827)) (node (lf 15906414733) (lf 8707709956493916209164) (lf 15906414733) (lf 15906414733)) (lf 16577781943) (lf 1116982327450206224))) (node (node (node (lf 13221601413) (lf 900825489529700416) (lf 13221601413) (lf 13221601413)) (node (lf 64325524299827) (lf 105565599039546) (lf 64325524299827) (lf 64325524299827)) (node (lf 1777753) (lf 13153894456) (lf 1777753) (lf 1777753)) (lf 1827007)) (node (node (lf 10805715085) (lf 131951059927056) (lf 10805715085) (lf 10805715085)) (node (lf 68723839311925) (lf 138554572243056) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990887) (lf 108858631045176) (lf 1990887) (lf 1990887)) (lf 3359031)) (node (node (lf 8043618171440365453450) (lf 9297969746852769595420) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 113812943986823) (lf 107759119622212) (lf 113812943986823) (lf 113812943986823)) (lf 16175194319) (lf 3441009)) (node (node (lf 319523) (lf 1135043453861691436) (lf 319523) (lf 319523)) (node (lf 131405532684431) (lf 120956211920916) (lf 131405532684431) (lf 131405532684431)) (lf 140754200477912) (lf 89620667007004))) (node (node (node (lf 1138699) (lf 1135020368882270286) (lf 1138699) (lf 1138699)) (node (lf 31339772698647) (lf 9298059838636526469184) (lf 31339772698647) (lf 31339772698647)) (node (lf 136354006221000) (lf 111063828348996) (lf 136354006221000) (lf 136354006221000)) (lf 3162371)) (node (node (lf 7748434236364146507923) (lf 5637505048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139101174472861) (lf 12819005460) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906676933) (lf 8707836083671761879100) (lf 15906676933) (lf 15906676933)) (lf 3260741)) (node (node (lf 88521223348365) (lf 117658213859356) (lf 88521223348365) (lf 88521223348365)) (node (lf 7047028807) (lf 1062964968028889170) (lf 7047028807) (lf 7047028807)) (lf 1990771) (lf 3219847)) (node (node (lf 1053944579064422562) (lf 7379517383576880857140) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102158438020456222074355730) (lf 882786897804951572) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 2072701) (lf 98966985670700))) (node (node (node (lf 24740152582149) (lf 16107462768) (lf 24740152582149) (lf 24740152582149)) (node (lf 66524816023605) (lf 119860189937736) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029609626) (lf 14093713490) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375385)) (node (node (lf 1237015) (lf 1116992771199516696) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 12617244732) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 909835984165224518) (lf 1925227) (lf 1925227)) (lf 3162451)) (node (node (lf 270363) (lf 100061195714604) (lf 270363) (lf 270363)) (node (lf 14698537163) (lf 9395699724) (lf 14698537163) (lf 14698537163)) (lf 112434676557187077582389332) (lf 734172510832263184)) (node (node (lf 1071961176664260750) (lf 900818887158333492) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995624981) (lf 11945787430) (lf 51132995624981) (lf 51132995624981)) (lf 141304224522429) (lf 138549404860460))))) (node (node (node (node (node (lf 155653) (lf 13087653934) (lf 155653) (lf 155653)) (node (lf 1581201) (lf 981883680853753908) (lf 1581201) (lf 1581201)) (node (lf 64327672078421) (lf 14496235558) (lf 64327672078421) (lf 64327672078421)) (lf 9445872513899808129212)) (node (node (lf 10537246859) (lf 16913031292) (lf 10537246859) (lf 10537246859)) (node (lf 94905178124558541550665770) (lf 963883575726997582) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605853) (lf 14496464984) (lf 68725718605853) (lf 68725718605853)) (lf 3375389)) (node (node (lf 14429642899) (lf 1080969471201902616) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705568800) (lf 13557555274) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846266603) (lf 990902976481296458) (lf 16846266603) (lf 16846266603)) (lf 3408215)) (node (node (lf 778267) (lf 12482723884) (lf 778267) (lf 778267)) (node (lf 129207314800843) (lf 118756651761676) (lf 129207314800843) (lf 129207314800843)) (lf 2023543) (lf 837759150552727568))) (node (node (node (lf 1335443) (lf 1080963977066709046) (lf 1335443) (lf 1335443)) (node (lf 133603213631667) (lf 9298023804341949300790) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441748119) (lf 103366038880306) (lf 119311441748119) (lf 119311441748119)) (lf 2105567)) (node (node (lf 13892706443) (lf 105562780467216) (lf 13892706443) (lf 13892706443)) (node (lf 35738222026805) (lf 16643981396) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827023) (lf 990885382684344362) (lf 1827023) (lf 1827023)) (lf 3391789)) (node (node (lf 3959644171) (lf 864776894657429532) (lf 3959644171) (lf 3959644171)) (node (lf 11953940565910645915652) (lf 93464864047142) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 139104396091621) (lf 3514795)) (node (node (lf 2214830105) (lf 13825065004) (lf 2214830105) (lf 2214830105)) (node (lf 129757137682572) (lf 8117540246923703418892) (lf 129757137682572) (lf 129757137682572)) (lf 66528306077785) (lf 100066497314840))) (node (node (node (lf 1237127) (lf 13087801408) (lf 1237127) (lf 1237127)) (node (lf 64325524299797) (lf 8043708259921224646714) (lf 64325524299797) (lf 64325524299797)) (node (lf 48934106505241) (lf 852024) (lf 48934106505241) (lf 48934106505241)) (lf 8658067521)) (node (node (lf 5570207763) (lf 864776894657298456) (lf 5570207763) (lf 5570207763)) (node (lf 68723570810925) (lf 666609717040283660) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925283) (lf 118754235842616) (lf 1925283) (lf 1925283)) (lf 3350935)) (node (node (lf 51131384569869) (lf 7379535384781250838556) (lf 51131384569869) (lf 51131384569869)) (node (lf 118211393151111) (lf 108858631249990) (lf 118211393151111) (lf 118211393151111)) (lf 16040714415) (lf 3228021)) (node (node (lf 10847144907794593103878) (lf 105564793733166) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8781650092016033906830) (lf 882786895388934164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8255135803) (lf 837759151358033948))) (node (node (node (lf 9597722763) (lf 131954482479188) (lf 9597722763) (lf 9597722763)) (node (lf 104465887019158) (lf 131954281152576) (lf 104465887019158) (lf 104465887019158)) (node (lf 104575551798932480008470554) (lf 129755526299716) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3350935)) (node (node (lf 46732801187861) (lf 819754091852234776) (lf 46732801187861) (lf 46732801187861)) (node (lf 1135011022429913244) (lf 945837291984273428) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7986798631) (lf 891820486144081988) (lf 7986798631) (lf 7986798631)) (lf 3227975)) (node (node (lf 121508719763613) (lf 9150666010240467468316) (lf 121508719763613) (lf 121508719763613)) (node (lf 7047159881) (lf 1062970465587028060) (lf 7047159881) (lf 7047159881)) (lf 7718199347) (lf 3506557)) (node (node (lf 59927477723179) (lf 7084387492795500675124) (lf 59927477723179) (lf 59927477723179)) (node (lf 1089990970954113218) (lf 7969903248337021779988) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 114852675792889672658419804) (lf 109962102112300)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981883685752750132) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131954281660560) (lf 117659824472116) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327403610133) (lf 950310) (lf 64327403610133) (lf 64327403610133)) (lf 1056887)) (node (node (lf 702640716170477700) (lf 9663873040) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103916399648923) (lf 8043744299713359953998) (lf 103916399648923) (lf 103916399648923)) (node (lf 1567320846287667228) (lf 15838576744) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 3490077)) (node (node (lf 963870385950048390) (lf 13422362648) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 565315) (lf 14497079384) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 1062964968028962898) (lf 16040943787) (lf 16040943787)) (lf 3178841)) (node (node (lf 86441664369572614215221262) (lf 963875879145439276) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15906463941) (lf 9396191244) (lf 15906463941) (lf 15906463941)) (lf 16712130803) (lf 107212048072720))) (node (node (node (lf 1409392645) (lf 927848738104918074) (lf 1409392645) (lf 1409392645)) (node (lf 8929061900174174208146) (lf 12214501430) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 118211661586583) (lf 115460666966066) (lf 118211661586583) (lf 118211661586583)) (lf 2056415)) (node (node (lf 7600842263877932630150) (lf 113259361976336) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33539064504365) (lf 131955757547606) (lf 33539064504365) (lf 33539064504365)) (node (lf 106994141370981130044981282) (lf 103361878130744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506479)) (node (node (lf 12550643867) (lf 1116978477548273692) (lf 12550643867) (lf 12550643867)) (node (lf 1630279) (lf 972870984376451114) (lf 1630279) (lf 1630279)) (lf 1135039063399416036) (lf 3228009)) (node (node (lf 4362346521) (lf 138546787287084) (lf 4362346521) (lf 4362346521)) (node (lf 7449731147) (lf 9932570644) (lf 7449731147) (lf 7449731147)) (lf 113643749955258445950943320) (lf 109964249595928))) (node (node (node (lf 1187975) (lf 963880284506996808) (lf 1187975) (lf 1187975)) (node (lf 12617949362) (lf 117660227125306) (lf 12617949362) (lf 12617949362)) (node (lf 66526426865689) (lf 111063291478076) (lf 66526426865689) (lf 66526426865689)) (lf 17249050873)) (node (node (lf 12013707411) (lf 1134992876326060056) (lf 12013707411) (lf 12013707411)) (node (lf 106115557187741) (lf 891789698409218060) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876069) (lf 129750157590584) (lf 1876069) (lf 1876069)) (lf 3473729)) (node (node (lf 85837127663780156267462668) (lf 105563585773596) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486430125394151096454) (lf 972888576562495562) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7584211049) (lf 3252619)) (node (node (lf 32438747504683) (lf 11677630510) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583899665) (lf 990873288056438804) (lf 7583899665) (lf 7583899665)) (lf 16980598971) (lf 107212853379100))) (node (node (node (lf 11476787339) (lf 14362894422) (lf 11476787339) (lf 11476787339)) (node (lf 35737953558581) (lf 9298276011418640646208) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003542139091) (lf 129755660517446) (lf 138003542139091) (lf 138003542139091)) (lf 3408145)) (node (node (lf 99516339626117) (lf 1080962874132037656) (lf 99516339626117) (lf 99516339626117)) (node (lf 516155) (lf 1062930883168428052) (lf 516155) (lf 516155)) (node (lf 135255904018630) (lf 8117513256112264724548) (lf 135255904018630) (lf 135255904018630)) (lf 3244363)) (node (node (lf 121508719730829) (lf 864790088797028396) (lf 121508719730829) (lf 121508719730829)) (node (lf 14564270277) (lf 7231790286609372577804) (lf 14564270277) (lf 14564270277)) (lf 16846315699) (lf 3408255)) (node (node (lf 1433647) (lf 7379562419573154644020) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 945837293393559572) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 114852565098911132447113276) (lf 119857706909740)))) (node (node (node (node (lf 1335429) (lf 1080962877555081268) (lf 1335429) (lf 1335429)) (node (lf 92484965266054652776169490) (lf 138550545711156) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327135043605) (lf 107763548586026) (lf 64327135043605) (lf 64327135043605)) (lf 1007727)) (node (node (lf 3154239499) (lf 810727103401459728) (lf 3154239499) (lf 3154239499)) (node (lf 138001394393243) (lf 136353267253326) (lf 138001394393243) (lf 138001394393243)) (node (lf 16980353181) (lf 93462246801446) (lf 16980353181) (lf 16980353181)) (lf 3440927)) (node (node (lf 10330573015638421454868) (lf 136347495596056) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1614019) (lf 14764728412) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 1062968267100749912) (lf 1941613) (lf 1941613)) (lf 3359067)) (node (node (lf 1564833) (lf 1116998268757737516) (lf 1564833) (lf 1564833)) (node (lf 15906463885) (lf 76973599031308) (lf 15906463885) (lf 15906463885)) (lf 16577880279) (lf 10939924496))) (node (node (node (lf 1220741) (lf 1116994973108994106) (lf 1220741) (lf 1220741)) (node (lf 31339638579221) (lf 136351656640566) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061571222) (lf 129754318340146) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023615)) (node (node (lf 1187983) (lf 117657408552976) (lf 1187983) (lf 1187983)) (node (lf 68723570860061) (lf 136354072559706) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 107759119401016) (lf 1876163) (lf 1876163)) (lf 3309875)) (node (node (lf 12550627467) (lf 7379508363183486566428) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821732469624815622) (lf 945863680263340100) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7449731119) (lf 3244397)) (node (node (lf 12953329809) (lf 16643981356) (lf 12953329809) (lf 12953329809)) (node (lf 131405532717255) (lf 111060607123476) (lf 131405532717255) (lf 131405532717255)) (lf 17181909238) (lf 1335320))) (node (node (node (lf 1646725) (lf 981897981551394894) (lf 1646725) (lf 1646725)) (node (lf 1499191) (lf 138550948364346) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 129754989428796) (lf 136903762043081) (lf 136903762043081)) (lf 17249018049)) (node (node (lf 12013756563) (lf 105557411594264) (lf 12013756563) (lf 12013756563)) (node (lf 139100906021021) (lf 990868890211549196) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852630117) (lf 945859283626115132) (lf 7852630117) (lf 7852630117)) (lf 3178821)) (node (node (lf 121506572230805) (lf 109961632350236) (lf 121506572230805) (lf 121506572230805)) (node (lf 4899528773) (lf 972892974609006674) (lf 4899528773) (lf 4899528773)) (lf 16175194349) (lf 3506553)) (node (node (lf 102816082649227) (lf 138550143057966) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033618231379) (lf 7748515297854340235284) (lf 50033618231379) (lf 50033618231379)) (lf 16846250171) (lf 13087506460))) (node (node (node (lf 13624500363) (lf 1117012565295038554) (lf 13624500363) (lf 13624500363)) (node (lf 66524816023607) (lf 13422461000) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675210) (lf 129755928952906) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277077)) (node (node (lf 98966046916740) (lf 100061195714584) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564859) (lf 12819251250) (lf 1564859) (lf 1564859)) (node (lf 13282196222757368004680) (lf 990899677141106756) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3244369)) (node (node (lf 8117414157133615939724) (lf 1135006070465789996) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12175256455500754599946) (lf 9395552268) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 68727597867061) (lf 3539327)) (node (node (lf 16040452267) (lf 9150449850652492824628) (lf 16040452267) (lf 16040452267)) (node (lf 48933972369429) (lf 990873289667346452) (lf 48933972369429) (lf 48933972369429)) (lf 139105067049149) (lf 131952334995500)))) (node (node (node (node (lf 1335431) (lf 864791194952532022) (lf 1335431) (lf 1335431)) (node (lf 100617462112403) (lf 864791189650931766) (lf 100617462112403) (lf 100617462112403)) (node (lf 103367511432038939215052822) (lf 11409358890) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 115457138689183988937637950)) (node (node (lf 9731956871) (lf 837748701165731856) (lf 9731956871) (lf 9731956871)) (node (lf 9224227824150620029082) (lf 14630469716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 990900775847247910) (lf 778327) (lf 778327)) (lf 3309863)) (node (node (lf 10330573028833030774804) (lf 16643981336) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 11953940565910847266882) (lf 15839256684) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 13429788191944845590572) (lf 3490139)) (node (node (lf 1237135) (lf 1080973869248479276) (lf 1237135) (lf 1237135)) (node (lf 15906611341) (lf 7748515293456293724172) (lf 15906611341) (lf 15906611341)) (lf 16577650871) (lf 1116999919636250640))) (node (node (node (lf 13221666949) (lf 927848738507571264) (lf 13221666949) (lf 13221666949)) (node (lf 64324987412501) (lf 9150449853951027707962) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106603593) (lf 13288128568) (lf 48934106603593) (lf 48934106603593)) (lf 9445859000902036996286)) (node (node (lf 1319057) (lf 136349106503696) (lf 1319057) (lf 1319057)) (node (lf 35738221912093) (lf 138555109113976) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892547) (lf 990902974870536248) (lf 1892547) (lf 1892547)) (lf 3424567)) (node (node (lf 1286173) (lf 7084369465202851627036) (lf 1286173) (lf 1286173)) (node (lf 127008023060679) (lf 1062957271447494724) (lf 127008023060679) (lf 127008023060679)) (lf 16040943823) (lf 3457393)) (node (node (lf 352291) (lf 810743596075876398) (lf 352291) (lf 352291)) (node (lf 1071978770998051014) (lf 9932963860) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 17181909208) (lf 810737553593761820))) (node (node (node (lf 2885787659) (lf 117660831105108) (lf 2885787659) (lf 2885787659)) (node (lf 30239992635415) (lf 113262583201856) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354006221000) (lf 115461874925636) (lf 136354006221000) (lf 136354006221000)) (lf 3187075)) (node (node (lf 1220629) (lf 360472) (lf 1220629) (lf 1220629)) (node (lf 139100905971869) (lf 9932890132) (lf 139100905971869) (lf 139100905971869)) (node (lf 15839568068) (lf 972880881390387260) (lf 15839568068) (lf 15839568068)) (lf 3293509)) (node (node (lf 103914654638229) (lf 119857237147676) (lf 103914654638229) (lf 103914654638229)) (node (lf 57730333745223) (lf 990910671653404760) (lf 57730333745223) (lf 57730333745223)) (lf 7986913395) (lf 3375485)) (node (node (lf 1053937981793255562) (lf 819754093865517108) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 133605361377491) (lf 882786898610257940) (lf 133605361377491) (lf 133605361377491)) (lf 68727329366109) (lf 107214463729708))) (node (node (node (lf 24740957921293) (lf 16107724912) (lf 24740957921293) (lf 24740957921293)) (node (lf 66524279119897) (lf 131954818023496) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956382669815962) (lf 14093811794) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3408153)) (node (node (lf 3691192343) (lf 12482723864) (lf 3691192343) (lf 3691192343)) (node (lf 11806208975238779568160) (lf 13154902084) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742795) (lf 945864781184254022) (lf 7315742795) (lf 7315742795)) (lf 3195219)) (node (node (lf 270359) (lf 12214255660) (lf 270359) (lf 270359)) (node (lf 15772278987) (lf 103363488743436) (lf 15772278987) (lf 15772278987)) (lf 112434676557187077582258228) (lf 89619861700624)) (node (node (lf 1581231) (lf 109963242962996) (lf 1581231) (lf 1581231)) (node (lf 64327135158341) (lf 458790) (lf 64327135158341) (lf 64327135158341)) (lf 139104127525053) (lf 138551552344108))))) (node (node (node (node (node (lf 548869) (lf 1135014320159031342) (lf 548869) (lf 548869)) (node (lf 1974465) (lf 12080283700) (lf 1974465) (lf 1974465)) (node (lf 51133264076821) (lf 14764703782) (lf 51133264076821) (lf 51133264076821)) (lf 1139548160517701820)) (node (node (lf 9731940485) (lf 1117024659922944112) (lf 9731940485) (lf 9731940485)) (node (lf 94905178124558541550665754) (lf 981897974504915022) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 14764802140) (lf 68725718556701) (lf 68725718556701)) (lf 3391773)) (node (node (lf 12282159239) (lf 1116998268757737496) (lf 12282159239) (lf 12282159239)) (node (lf 12953559201) (lf 13556768842) (lf 12953559201) (lf 12953559201)) (node (lf 15906726091) (lf 8117540285406610391122) (lf 15906726091) (lf 15906726091)) (lf 3424599)) (node (node (lf 188431) (lf 1116994970222805036) (lf 188431) (lf 188431)) (node (lf 129206509461643) (lf 120955675049996) (lf 129206509461643) (lf 129206509461643)) (lf 8121147479) (lf 864780748316999696))) (node (node (node (lf 1597587) (lf 1135007172595253302) (lf 1597587) (lf 1597587)) (node (lf 6863008549520194945170) (lf 109963377180726) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804250415303) (lf 107764085456946) (lf 135804250415303) (lf 135804250415303)) (lf 2105535)) (node (node (lf 11745222791) (lf 9150449830861283524624) (lf 11745222791) (lf 11745222791)) (node (lf 35738222026797) (lf 16912449620) (lf 35738222026797) (lf 35738222026797)) (node (lf 843877) (lf 972880879511109688) (lf 843877) (lf 843877)) (lf 3359023)) (node (node (lf 6107389979) (lf 900805692213264412) (lf 6107389979) (lf 6107389979)) (node (lf 15369576645) (lf 6980100134) (lf 15369576645) (lf 15369576645)) (lf 16175177957) (lf 3342691)) (node (node (lf 2214830097) (lf 119852807913516) (lf 2214830097) (lf 2214830097)) (node (lf 129757137633420) (lf 972854493111320588) (lf 129757137633420) (lf 129757137633420)) (lf 66528306077753) (lf 102265520603160))) (node (node (node (lf 1630343) (lf 1080971125838446656) (lf 1630343) (lf 1630343)) (node (lf 11363716799950966136882) (lf 113262180548666) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 66526426882073) (lf 15838576696) (lf 66526426882073) (lf 66526426882073)) (lf 8658034801)) (node (node (lf 5570453523) (lf 900805692213133336) (lf 5570453523) (lf 5570453523)) (node (lf 68723570810909) (lf 12818939916) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990851) (lf 120953259130936) (lf 1990851) (lf 1990851)) (lf 3375425)) (node (node (lf 85835946946058649289785356) (lf 102265050841116) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127007486173319) (lf 1062958370959122502) (lf 127007486173319) (lf 127007486173319)) (lf 8855513644349823500462) (lf 3277173)) (node (node (lf 10847144912192639614982) (lf 900815588623450158) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7583948873) (lf 891794094777892884) (lf 7583948873) (lf 7583948873)) (lf 16980599027) (lf 864780749122306076))) (node (node (node (lf 10403029131) (lf 138549404860500) (lf 10403029131) (lf 10403029131)) (node (lf 135252682399922) (lf 136352327729216) (lf 135252682399922) (lf 135252682399922)) (node (lf 104576584825608357357961242) (lf 13154287684) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3457291)) (node (node (lf 83418980840614172431630340) (lf 864790088797028376) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1135012671898681500) (lf 972858889748545556) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 6912794663) (lf 8117477227315245695044) (lf 6912794663) (lf 6912794663)) (lf 3293511)) (node (node (lf 103914386137229) (lf 11677319212) (lf 103914386137229) (lf 103914386137229)) (node (lf 119310502125765) (lf 120954064437311) (lf 119310502125765) (lf 119310502125765)) (lf 16577880275) (lf 3539325)) (node (node (lf 59926403964941) (lf 837768492375031860) (lf 59926403964941) (lf 59926403964941)) (node (lf 981902380672499858) (lf 909808496374530068) (lf 981902380672499858) (lf 981902380672499858)) (lf 114852675792889672658419772) (lf 113260637044780)))) (node (node (node (node (lf 1106053) (lf 981891933230809140) (lf 1106053) (lf 1106053)) (node (lf 1466419) (lf 119858847760436) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 97867943788586) (lf 64327672045637) (lf 64327672045637)) (lf 1056879)) (node (node (lf 1171471) (lf 85771570872336) (lf 1171471) (lf 1171471)) (node (lf 138001394393267) (lf 117661569302606) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353243) (lf 950376) (lf 16980353243) (lf 16980353243)) (lf 3522845)) (node (node (lf 31337759301653) (lf 1117002666804314136) (lf 31337759301653) (lf 31337759301653)) (node (lf 581699) (lf 14496292952) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 990910672257384536) (lf 16846250155) (lf 16846250155)) (lf 3211609)) (node (node (lf 1319067) (lf 981890277923356716) (lf 1319067) (lf 1319067)) (node (lf 13624713357) (lf 801717707270930444) (lf 13624713357) (lf 13624713357)) (lf 16712130791) (lf 963859940119330832))) (node (node (node (lf 4630618117) (lf 981891933633462330) (lf 4630618117) (lf 4630618117)) (node (lf 8929061901273685835922) (lf 1116992771199762486) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116066455) (lf 118759201898546) (lf 135804116066455) (lf 135804116066455)) (lf 2056383)) (node (node (lf 1187857) (lf 981863889644453904) (lf 1187857) (lf 1187857)) (node (lf 68723570860085) (lf 136353804124246) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892581) (lf 891820483057057848) (lf 1892581) (lf 1892581)) (lf 3522863)) (node (node (lf 14698127515) (lf 1134992876326191132) (lf 14698127515) (lf 14698127515)) (node (lf 47834058006599) (lf 990885382885965866) (lf 47834058006599) (lf 47834058006599)) (lf 1957999) (lf 3309929)) (node (node (lf 4362346513) (lf 14362001452) (lf 4362346513) (lf 4362346513)) (node (lf 7449731143) (lf 103364025614356) (lf 7449731143) (lf 7449731143)) (lf 113643749955258445950812216) (lf 13086916632))) (node (node (node (lf 13490069639) (lf 13423108168) (lf 13490069639) (lf 13490069639)) (node (lf 12148162708) (lf 119859250413626) (lf 12148162708) (lf 12148162708)) (node (lf 66526426767385) (lf 118759872987196) (lf 66526426767385) (lf 66526426767385)) (lf 17249050865)) (node (node (lf 14161191059) (lf 98959536521240) (lf 14161191059) (lf 14161191059)) (node (lf 139101174472891) (lf 909804096918732812) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315726437) (lf 7969876248729490063420) (lf 7315726437) (lf 7315726437)) (lf 3506497)) (node (node (lf 85837127663781805736230924) (lf 9150449837458353291292) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466154191170060422) (lf 990902975072010314) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7584194665) (lf 3375481)) (node (node (lf 58827026571307) (lf 117659421818926) (lf 58827026571307) (lf 58827026571307)) (node (lf 184725470298184) (lf 81371645542420) (lf 184725470298184) (lf 184725470298184)) (lf 16846315739) (lf 981874339434151964))) (node (node (node (lf 13624270987) (lf 1135024766928781398) (lf 13624270987) (lf 13624270987)) (node (lf 31339772813337) (lf 113263120072776) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733439131) (lf 13288505414) (lf 121510733439131) (lf 121510733439131)) (lf 3440913)) (node (node (lf 810733704834072708) (lf 1116991671687872536) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516151) (lf 1564710) (lf 516151) (lf 516151)) (node (lf 66528037642313) (lf 945863681672626244) (lf 66528037642313) (lf 66528037642313)) (lf 3260747)) (node (node (lf 6936696433977169445004) (lf 900818886352863276) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118760746303684) (lf 7748299120674179547148) (lf 118760746303684) (lf 118760746303684)) (lf 16309182643) (lf 3441023)) (node (node (lf 11142328850567594852366) (lf 864790090139303988) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133264076883) (lf 8117540251321749930004) (lf 51133264076883) (lf 51133264076883)) (lf 114852675792886373586534460) (lf 119859854393388)))) (node (node (node (node (lf 1597573) (lf 1080971125033140276) (lf 1597573) (lf 1597573)) (node (lf 92487031301390908245950482) (lf 7084387493895012302902) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 108863060230186) (lf 1761367) (lf 1761367)) (lf 1007711)) (node (node (lf 3154239495) (lf 98965710602256) (lf 3154239495) (lf 3154239495)) (node (lf 138001260109995) (lf 138552290541646) (lf 138001260109995) (lf 138001260109995)) (node (lf 138553297944732) (lf 120952453529638) (lf 138553297944732) (lf 138553297944732)) (lf 3473695)) (node (node (lf 84628054252200188107210772) (lf 14362001432) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1630403) (lf 1564776) (lf 1630403) (lf 1630403)) (node (lf 68727060930605) (lf 120954064535644) (lf 68727060930605) (lf 68727060930605)) (lf 3391835)) (node (node (lf 1269911) (lf 1135012667535654956) (lf 1269911) (lf 1269911)) (node (lf 15906611397) (lf 7969840193544191967244) (lf 15906611397) (lf 15906611397)) (lf 16577880247) (lf 13087408144))) (node (node (node (lf 1613957) (lf 1135009371618508858) (lf 1613957) (lf 1613957)) (node (lf 64325255864371) (lf 9150666024534118629430) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002144061472918) (lf 11946328114) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1958111)) (node (node (lf 10805715085) (lf 119856431841296) (lf 10805715085) (lf 10805715085)) (node (lf 35738221977645) (lf 138553095848026) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876131) (lf 107759924707384) (lf 1876131) (lf 1876131)) (lf 3326259)) (node (node (lf 14698111115) (lf 810733700471226396) (lf 14698111115) (lf 14698111115)) (node (lf 118211393167559) (lf 972885278027612228) (lf 118211393167559) (lf 118211393167559)) (lf 16175194347) (lf 3285391)) (node (node (lf 105563922071696) (lf 16912449580) (lf 105563922071696) (lf 105563922071696)) (node (lf 113813078204559) (lf 115458653700116) (lf 113813078204559) (lf 113813078204559)) (lf 140754200477912) (lf 1597464))) (node (node (node (lf 1646737) (lf 13825761358) (lf 1646737) (lf 1646737)) (node (lf 31339772796967) (lf 109964048269376) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564376776) (lf 12617416764) (lf 14564376776) (lf 14564376776)) (lf 17248952513)) (node (node (lf 14161240211) (lf 109955994976280) (lf 14161240211) (lf 14161240211)) (node (lf 106115557138589) (lf 76972794044428) (lf 106115557138589) (lf 106115557138589)) (node (lf 7315693637) (lf 8117540273311982485564) (lf 7315693637) (lf 7315693637)) (lf 3195205)) (node (node (lf 103914386186381) (lf 113260167282716) (lf 103914386186381) (lf 103914386186381)) (node (lf 48933166964805) (lf 990907373118521426) (lf 48933166964805) (lf 48933166964805)) (lf 17248952557) (lf 3539321)) (node (node (lf 129204361715851) (lf 6863008549512073887796) (lf 129204361715851) (lf 129204361715851)) (node (lf 102158438020456222141603906) (lf 7969876226739257507860) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16846119099) (lf 1134996726765027356))) (node (node (node (lf 7453250302387237781643) (lf 1135026963804553306) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524279136281) (lf 1080973869248577608) (lf 66524279136281) (lf 66524279136281)) (node (lf 8191345281055680184474) (lf 118761349382226) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293461)) (node (node (lf 810733704834072708) (lf 12214255640) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564855) (lf 1564728) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860044872) (lf 990899677946413124) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3260753)) (node (node (lf 8117414155484147122316) (lf 837769590141796396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12175328513094792527882) (lf 93467883945996) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 66528305913909) (lf 89619861889040)) (node (node (lf 16040452239) (lf 9298023803242437673012) (lf 16040452239) (lf 16040452239)) (node (lf 51132995625029) (lf 81371645935636) (lf 51132995625029) (lf 51132995625029)) (lf 141304224653533) (lf 136350381572140)))) (node (node (node (node (lf 1204363) (lf 107214598209590) (lf 1204363) (lf 1204363)) (node (lf 133602945179827) (lf 105565330604086) (lf 133602945179827) (lf 133602945179827)) (node (lf 103367511432038389123694614) (lf 129753781469226) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2105595)) (node (node (lf 11745239183) (lf 102264245534736) (lf 11745239183) (lf 11745239183)) (node (lf 9224227824150619963546) (lf 1080983764853276756) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 801734195918815274) (lf 778319) (lf 778319)) (lf 3326247)) (node (node (lf 1269787) (lf 16912449560) (lf 1269787) (lf 1269787)) (node (lf 11953868501719538221060) (lf 15838576735) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 139104396091627) (lf 3244381)) (node (node (lf 1564823) (lf 1117002666804314156) (lf 1564823) (lf 1564823)) (node (lf 129757137682628) (lf 882782500563746828) (lf 129757137682628) (lf 129757137682628)) (lf 9150697582724241866934) (lf 1134996725959720976))) (node (node (node (lf 1105927) (lf 105564055699520) (lf 1105927) (lf 1105927)) (node (lf 33538930286613) (lf 9298023806540972556346) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426882133) (lf 13556596792) (lf 66526426882133) (lf 66526426882133)) (lf 2105473)) (node (node (lf 1204243) (lf 138548129792016) (lf 1204243) (lf 1204243)) (node (lf 68723839311917) (lf 1564767) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892515) (lf 990907372917112888) (lf 1892515) (lf 1892515)) (lf 3359035)) (node (node (lf 33537050976269) (lf 819740899725983772) (lf 33537050976269) (lf 33537050976269)) (node (lf 118210990497927) (lf 909835982755938374) (lf 118210990497927) (lf 118210990497927)) (lf 16040943791) (lf 3482023)) (node (node (lf 417827) (lf 98967723868206) (lf 417827) (lf 417827)) (node (lf 999912930287337614) (lf 129752305074196) (lf 999912930287337614) (lf 999912930287337614)) (lf 2056315) (lf 878300893853155356))) (node (node (node (lf 5033271307) (lf 119857706909780) (lf 5033271307) (lf 5033271307)) (node (lf 65424633159703) (lf 12885590080) (lf 65424633159703) (lf 65424633159703)) (node (lf 16644776136) (lf 118760409858116) (lf 16644776136) (lf 16644776136)) (lf 3219847)) (node (node (lf 29139004497941) (lf 136347495268376) (lf 29139004497941) (lf 29139004497941)) (node (lf 864795044787683484) (lf 882786897200971796) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1892455) (lf 990895279899902012) (lf 1892455) (lf 1892455)) (lf 3342661)) (node (node (lf 121506840682645) (lf 131951865233436) (lf 121506840682645) (lf 121506840682645)) (node (lf 5973286981) (lf 118754235899992) (lf 5973286981) (lf 5973286981)) (lf 8255348851) (lf 3391869)) (node (node (lf 1053944578863022218) (lf 100067638165556) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120410953375891) (lf 7969885233938512265236) (lf 120410953375891) (lf 120410953375891)) (lf 68727329366077) (lf 100066497314860))) (node (node (node (lf 24740957888517) (lf 16644333688) (lf 24740957888517) (lf 24740957888517)) (node (lf 66524816023577) (lf 136352864600136) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810525) (lf 120960775323736) (lf 1810525) (lf 1810525)) (lf 3424537)) (node (node (lf 5838675991) (lf 900825483422728216) (lf 5838675991) (lf 5838675991)) (node (lf 11806492703664705601592) (lf 13154115652) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742763) (lf 8117513259410799607882) (lf 7315742763) (lf 7315742763)) (lf 3227987)) (node (node (lf 778273) (lf 1116992771199516716) (lf 778273) (lf 778273)) (node (lf 13893197963) (lf 107761535320076) (lf 13893197963) (lf 13893197963)) (lf 112434528969722038816768052) (lf 810737552788455440)) (node (node (lf 1433745) (lf 8855337974269622157364) (lf 1433745) (lf 1433745)) (node (lf 46734814781461) (lf 12616957990) (lf 46734814781461) (lf 46734814781461)) (lf 1153060609606910172) (lf 878300895061114926))))))
set_option maxRecDepth 524288 in
private def p24562 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbfa17ec2eb05f90c861868320863b0c3418e4325861a0c92199c30f06650f5e18983d687b70c4c1ed446589361192234c49b08d11b4636986d08d5f1b4c357418d8e4a0632346c7250d191b16392871c8ce71c9433946838e4a1a0a334c6c50cd11ade36286b6801b1c8c00646f98e461be2031c73f00c51cf639f873c8d571cfc35547078ea61c1a3a3c7610ebd1c5e3b087168d831d8436046a58ec21a9234ac76b0d29198e3b586628e2b1dac38a47038ed61c0a35fc76b0d7d1aee3b586ba8e6f1cdc3a347218e6e1c82389c7370e251c7e3a6871e8deb1d3437a46ed8e9a1bb2387c75b0e1d1bce3ad86f28cb71d6432d46fb8eb21bea30ec7710c391da63ba861c8e4f1db430e46998ee6187234bc76f0c391a563b4861c895b1c9c256418d8d320632348c6970319199e34a818c8cc71a440c640638cce018a006c6630019196e32d800c850f0bb4143428985da0a22233c49b08cd106624e84188837127420d441f893a107a20ec49d08390dd6188837486f30c441bc437386220dca1ecc31307b112860e08da685370bd414d432b862a0caa07cc4a101f136261798d88947b070451e4d8b85ea362a6c1c0891b05364618d8d909afb14046be4d49861a35226b0c2ed1ac10cd618783349a4f124c69341fb85f207ea1e2c4a5078907660e081d883bb07040ee41db8382076a23ac4a108e90e2618c8388877f12941df43bd894a0ef21e1c4a50785099e17b826684d70bdc13543e586360f92150c2f505410a6617a829883bf07040ef42278386089a115c1c304550fb618d83ec87cf0c6c1f3434f862e0d3a21cc4a3087110de2518436886b128c21a426585ee0992134c2f704d108be0e1822e8453070c114422d838608b20f0c1c103c10d4618b8350869b0c5c1a64349862e0d221a5c31706950fae18d83ea8863128c2184433894610ca185c2f3061511f6250847c88f3128423c4477894211da23dc4a108f5278e0e089e29a8f128c6a34179838605e26a6c2f71a9936be0b580f28cff1d4c33f46938d2606326d6c03106451c2639287088d7b1d4c35e4dab8afe0c8c6d4c6dd0e91369e0f9806d03b9369628f85250995368e05380a300510c8e18683229b4336841f9840d08122f526d0cda108020ff45eb4da197d2105467543e986360fa26cfc1a9055204840a44d9d880233b2347c6d30d1d366e09385c507aa119a14dc5cd05350cae01b832a9b33113421f89168a6f14e429b84ca8ea31d4c3a84d9797ba33cc1fa8cee9af72fd467b83ff1a15261e31086290bfd2526186803101ce35ec19143e98ade0fa2496c987129e2524153892c99ab128c2cc833d086d2f4e5e98cd507fe334a1f4c0d907d1365609183d508c928f618c85110995261e51e89950552261a6c9c0391a810a7617a829c9b23033c1f54d8f8946116210bc1bf042d28f615882bd1479363618d80cf07d1362e2e6829c9abf193c6af4d898ca20c2a6c3c31b07d1339667283ab19d1361604881f09b0706c416a849513e90a7e17a829e9b030bd42e6829e93eb04b40ba49e38a2201d40ef453f8a8614fc265431f861a0c7a478c8bd00fa2582477c44f14f1239e223844514fd239647888e511ce276413f89e291cf09cc13b89f491cb23c447788e504ea239a6bfc6290c3e16ea6bec1bd00c2074a36ec7230db919de39186769af71b7c33cc6c50cf135e625c84bb0bb118b6315862d066e0ef26bbc6510c0935d629982f1012207ba6b9c645060135c618684d7064135be26a85df0a3935b62e3864d0c791ac63ac86b09ad7319426a8c6684c30bbc1304d69894634ac01481290345359e36386a78ed61a9a343c7610d0d171e2e485c70995359628585469ac7172c24986048783129405583c09ac3171409382868bab0bd42ea8d5f8a6e18f26aec4a105ea175c31e41798ade0364115417782ee063c0bc433589ce010419a45bd8072059c07745b98b7a18842dc4d5b8c9e17fa6acc65d0da9355e06680289aab13fc0f3851a9aa702340a8815b03453546190851d0db21cd63a687349a7f058469f4d4f8bbe16026a6c59d021609a2374c6e90eb21b526a5c3611989352626c8031082a0c926a3c59d021610d233ac7370ce935162d88d438d061c943aa474f8d761dac3a740f98b9611e2079c0f9002603ca6a0c069011934fe05d808c9a6f032c06481a2878315141e04609894a15141e246078c0e187c3044007800e000c69b469f894a0f02332c6650d3d1b9e34e87230dcd1b863ac86e88cbb19743704d3d8dc21d6439446a18eb21a8269dc01f01ed1c0637186ea8cc319843804d39800e0004395c4e10665197e32f872a8dc7197c3714d3789fa0dda69ac6ed0e9a1bfa699c315065534c637487590e611ace06680f68d371d6434d46a38d661d343514d2f89c613d2696c0cf01ed19c639f86709a57041408480289a53041c08180289a4f172c0978478944712841bd83c08317062c0c185c3051217ac35f876b0eb90c0e1758302920f0134029802891f701f405848f191f6241c13e827111e1241e47d8a2304de241a47dc27b04da09e447d4d258322065c0ba4d23832606640ba4d21881e0fdc660423b847634846918c56847708ec1208233186d348e11b8c249a4308ec61c4d1f819a00a4263822c8477312411d8c229a3b00e407b4d1b8992131c02880550051) (q (ReplayFast.packedGroup 6 0xd6c27940078756001c3808d389d7b1384279451b899e13841ad854f09e61ccc28d4ebb8e020c4275cc0c3018a2bd474b8b089d6f105c6c34eb584ee09fc4bc4eb382d603c2758c253049a3abe17a82f71d5b03341174d439a86045a755c5a714253aa6007801b01e919de03481e081d319dc0744ea78a020c42752c4471169222e24f809903192226444827511153a8e1b4832a9d43168422f433189c20cc274fc4211d3b011c1a74e9b80c214041bc4e9982da0b8a74bc2f505ee3a5606c856f045d3a4e13b89089d2329ac13b8a209d1f0bd417c8e8a92ff2654139897e9d1b059c16f4d1d82d23472745c06903b13a2617c82f304193a1e2108d8c9d0b033c07a4e8386da0caa4edc9db11d209cc4f64e818c4e18d42da4e6f888e39ba73fc2ed0b861a5273eca7d14de0f2c4554e7b87c210e22b4c56d0ad139e62e185ea9cef188421b4e75832e11f2739c089036205d204ec1390bae11e204dc09b013a00a26d9cdb3060939c609085c3050d37ae16481cd1bd539be07f8587083539b636087269ba30ad46e84e6b9a5200a410e82689a3312142418aa691df23bc66585a91a3123be2d285ab1999239e223844d1535110e473891d121a110c48b48e791ce23bc5574e65936a266c22788dc828b050c0a28b70948b170c2e08a449cab145c2f74e53821610e2726c0d701a6068a724c03501e138fe09682d102dd377e17a812d0345355e096829e917304bc1c0847a85131254729828911430b5430342899c92395473588bd1cd2377c55a828914a6049c45082a3117238fa450ce491caa0a2473488a11173151473083c0914f09cc48e48a19c9239547348ddf136a39ac45e8e650f3b06cc6c442899cd6392472a8e691bbe26d40c980a5015202ac4e98533051221fc440879d1c9a39923cec199092a229a144c1930332023c24a879b0f3a22e414488a1114f0b546ab8d8a851307342e2812703de1aa43608e5b0512229c1518d889cab392455c81ff1cda022472a4e539c92394c7348e6b1cdb2a541e3805714fd39ae7248ab89cd32ae445e83cb1529399e2a280ab078539965338a53156a0a9c0938e3e9aaf064c69181730116355a713c1011c4d396e15381cd1b9d394e7298e5b0a8a02ac1e083c306320e441bf8e6305aa05dc0968d8b019a070c023802905aa00d40bb4e63878202ac2a28e6193c607ea72fc15d1a6d39761188e2f0475396e7298e491ca2395672a8e49040a377c55c8a67136a274c5298ab5123a192c0e682a70b8a049c0d682890606396636086c89cab39246c182d5041a12546f84e539caa394a72bc0691c9539561ca83c09ca739240448e51841a393e0d98e4d85b6362227ac4f50641392e28481dc9c9308247244d679ace07ba6c0c2d51b01377e2478dde9c93081c100864f117a299c4da89d3035e02447238a950a5212542ac862b0c0a0a8c16a82dd14a6284c0e68df30d4e1b1c17e82791239391e3278e458a76382a721c12d1b15390636383049c7f294c4da89d31c7b171470c4e3b8066023271cc0df034a052271bc5c10bd5386e70d81489c6b00d402c4e3382060992718c2111ac138be06682269c5b042c21b418b839a062a715c31b063211da70cc1cd1aea38641444e29839a35d2713c58b04c138961c1813708f5388e1bd861f0c46388623d8e1f83321a7a70ec68f0295386e34686c29c331b043544dd18242170c6e8814a8ccf19fc3334e1780720232233c12308cd38560cc847a89eb13d4709c65f0dad37666ec83049beb0bd46fa4e11806a1dd40144e0f8cfe1b2c1824dc18b963702706c33b077d382e29485589c130334703c03501e9381631585589c070c0c0a58e018d1a1b3a6ffc1290256241a6fec129025600a26fdc0fd023537e609781749b0304b46c04df78b2a18f26fac5d1053a15a62b4863c9be714d40f74df1836627d26f7c2c91735371e1608dc69bdb072c6ba4deb8242170c1444de98a12076a6f3c6451bcb0c0c2f58de38e8e1b226f0c1cd0511377e2e58ddd825e3702399c65f0e65376e1808dd99b2a046a6ebcd2904d537562eb847c9ba7038408b46938d0e1a4a6e8c5eb0d1f1a3c3b34dcf824e17141444dcd844609926e5cdb30605372607f811a9b8f19141814d979b2e04526e2c12f08f5370e091848508d317042344dc186f611ea6dfc37b0781060e39c86a70d7e060c0f7418b8b8617ac0c5875d0d4e07ba6dec1390bae11ea6ddc337077d36e631884369b6f06a46dac64b060536ce33986ce9b6304840a54dab8b9611ea6d3c60b06051d0636887409b37196c36a4d978d0e19f26cac6830d9d060e0c182889b0b048c2e083d508cd35ce29a81f09abf198436d4d538b82119a6a8c7470e4d34fe04481709a3f0e9c1d1837b092d23ee03680750d3d1dd6021804503451dce29d83c28ee313646d5476f8a7615623b6c337086d1dae06c856f04591d8635281ea8ebf003c00d80f68eb717a426a85ea8eb300e46a94753861a35423a6cda11b2d1cfe24d8d948e57069c47d47258386347a391c49b1b3517262e48d5e8e3b0bc46c246d385d635ca187c30f0e550dde0198d3e842b06fc10a430585d60c120f7c2f103dd074e0de81d286630c3c19841c78376071a0e2c1bb038907260dd81c883e30bc40f8431186220dda142c2ed050908660df821886030bac18042ff85d6) (ReplayFast.packedGroup 6 0x2972786c58904ee16c2785c3370a8d199e33381169e1303540d14f07827204c41f54f0587d610d2781c10b04d516b63a885ac9e03006c02c41c589ce07124d7c9af13692fde06a8bf69dff06a416086d282fb1c5c364417b8246387471b414f8516093a0a6c14d02f6053a08ec62b0c46180208cc11d02fa046277ec18102913bee23e84969df30a2c1714ef78262241a77acef504fa09c447c4ef5946e09bc4904a6b920a09f45354ddb835a376a767cecf19013bce6378bb3047a30a2773c0671dcd3bc601b80589ddf123c2ff4eed9dd62ae26fdc139054135162c48d451bf53bae48d844d15453ba60258429069d2fde146822c97b72f6c5f98bf6943b003c50e49af888e26ba773c15701193b7e01c8ede9db3004476c4ee5933e09fc4c548d184ea2342771c6230c6216d2770c29103bd0cbe197841c935b033411549ab92e226b42ba89aa9dbf059c0778edd803e0232494c0e312513b6e2c485b0931304b414e473b8ea21cea152cedb05760a944c44edb93020abc4cb4ed9803201624ddc5790aee26ea76bc04706990c4e33c832081870c4c061475389ae1d4a75fc4d11d7d39563218e549bf706ac6fd4e319b3238c276ac0b91c753b4e01783248e03133c380488b85e2222a6c2c4831b091cfe241873e820f041c1354e7b8b2a39ea738c2b51ce122e624888b88f3b0b5c3ce4dc78352371a6e0c48f1b8137762488ddc9da30d6c1b08c589d9f0d941ad8c689d97070c0e08ec985c20b9c09682a09d8f30345d4841518013a661bf80a5077d38b62ce8e2c84c316241304e7d9d3239f2762c12f08f13a962e78ea49d73012c1a54eaf832e06440b84ea5825e0f7424884789d333a641e483cd15253a6645683c71175142e28583889d2f13a41a64e8d8092068a729c0f502e12fce207841517e51ece2b4822c894b129405081a28f631ec43d984ca8dff1c7c37f4aaf893a2aba718c91d08822aba717c53d0995384e03481de9c07188c31585fe9be719342d94de583660c2a453c275114d378e0b38d929adf059c70b4d67880215fa6a7c16701e51b6636c87358e6a146269ac0cd1a5b00e407a4d2780d207724b4c96911d52c7639484f08187031c2b280c29627007c00880f0961315842bf4b0587922692580c3cb13492be61d58332957f2afc36b400786b6001a57ac4e309e52bc628481de95b714541d14ac78a1214b255fc65f09e10cce02084e706650f6637683d8949301d42888388943b00640464a199bc6179a50bc28b05c1277614582de93b3033407a49d79232247c2408912939702646f9470f8e1e1b5a4d3c0990a6a359a4bbc5c51cda38c24b4c447141923d606783e68eaf011c1a547498bae04e414f47458c8a17046f2474385a6362a358c6530b751a4618e86799c2613ca33bcea51179071602081c48ceb18c42ac46658b4a114231dc5cb08e91606097847c895b117c2c8845687b3017c27e83108763173430043798b3a394a174c04706a108562358d9083a3192418081110b5d07266e386630d8d050e0d48e02824b0aac4b641118da21d5a01fc0e915fa00fc57b40c384321adc25640638c920c1201fcac7007e030c03182f505e6044456d84110285044617a82f302ce0b8a061c06315ea2bbc12b82f505ee0bcc57c8e8f15e20a0c50b8a19057e25da031caf500c62be4126823315de095c17a82f705e6275c4ec82a712d1018e0618b0900c60b74127810f8072039e06780f080c7030c58482f505e6018c589816d05bd018e2088adb0072018a061c3fd1641018e0b38d2c807f3b2457a8aef04ae2b1c17b82f3007e2b6c0318a1d04fe2bd406182f715de095c4ee8039164209342b1857f02ce1d0c07886b1017e085a061c2f505e608c41198e8d15f1018e577825705ee23d201fcaf5158e030c0188235017200fc07386750db60c9201fc2350062030c5778257158e2afc0888113021e2c34019803f00b20dac580804100c500fe577803f008e2c042738b1706b20de2031caef09ce0c340dd82e906aa0c8c36a865d0d361ac432d83330392085409283ab07620744031869086f30c8c0e386650dbd0786255821681d32c8457e8ecb158e03a40f08eaf15b600c417a82f7045e02fc74b8b0907fa158411883790afe352436f867901ce3b1457b43799d8e1d220f0ce9716120ff42b084c10cee2bc40f08b1d0b020e741ca8b13160a0184280846107b234d41bc458183c22c7474b8b0907fa158411880051d722b6c1248af90c761b6c39b85810bc20e74589463b96120ff419241e1898219dc57884ff1d2e2c241fe85610462078456d824915f2177c0f285810e8a1cd46b741e19d2e2c241fe856104623b1c3a485810bb60bd417985df0bba2be40a1ce99162503a674b82f505ee0be417982271c5e08a405f801f0982078457880e905c22c2457e8adb07fe18bc17a863b0c4e0be417982df02da349c58985ff072a2c142308a49139607344d340e996422c2457e8adb032a066c57c82451a9e03a458e839d162605cc2f081431275353e31786270c020e7430140e9882a00c417a82f3048a177c6a789eb13ee1d2415480e89d9b1b5434d81c49d972bf4764c4d3162d3b1e36e8d489d8b0bdc1798ec384ee09fc50e4d4f880215846a7467785ea0be433b4ec187fa15fa75fc5a70afd34e617c82f301720832380c4e10a9e))) (q (ReplayFast.packedGroup 6 0x359662e8bb10802319a492cedb188106fe53c84411219020e041862b0c4617fc0ff8209017a02d4102805701063ebc7d98edb00a602e424a8925049e3eac64181bf071635946208b851832079c7678ee4837f013402980b503fe08240df80bd1f3e070c02b8631074601dc19581971dee12cc1358fac9f5714340ed82d3023935962748fab1ac93ece31186310b6d3e7e0e18f9e8ee300c420a87709f5f3b8c7ca4f9d8ade3e727d5c3b507453e5602b845e94730eac639498393062532154c2a9106525164a2894b13160ac451c4f858842115a7bacfaf1f0932be4bf88d494771afc72d498394760ac44c84945928a0af41548982928b249c153894491a325fc46888de91970d841ad8cae9187230c4654f5f9cb62742461c27f1185229e4538fab04fe23da772cee511ad3c3e5f583fd17b13b6e7bb890d1226112448e492d8c960c1239ec1ad02291cee5198273123518de06680f0810707fc10481bf0e7a081428186310e763de41358f5703b606440ce808300a6015c31b892d06fe26e65328f0f14ad1cee02b8ee30e7a081453382090e7a081428a852f13721cea6cccf7712051cee4818a1f04ee1cea480ce3114c23dd448049b99372240a39dca65143e295c32384ef0e7526e62278a568e773b6c39d85528e7b1cf416e862b0c461254301492d84d63e2c0cb8076925324a44a382a712551cf639e820503fe082428a89b90c56188c31885b50c0624b44e989b505460b4c3648a530d4a07340f549b9817a02d42fe89b8998b0dec1df47418c96154c3a08db492530af415489848e7b015c39e48d391ce3664489473d8c923ebc318873d060a0c0c13f8f5f11923de4469473d8b42082432485150a5e1b3439e8fb50b42082429581ff037e18c44948f571e061174133821f1c5e310413f8ca39f2a246a041c083010e34a2494c2091ebe1b2c3a881ff0a063ecc49482bd1d42329c66282d303b6328c7db84ef14a207344e84fb7939207345214f5f84fe09d447b4d8b85363d7c6c549659ee6343a496cfaf12ca3eac7bc892d1b6a2ae24b2c2fd060a192c4b24fb59dd63ddc2a984ef121925065218a7b1cb62722469c2bd0552234a20cc587083124a6324894112aa24a44af4fb38c9225f44cd8929136526e6029892504a525964b282bd13713ec646b80e113313ebe0d681a911913cd679a82ab0582251a79aca550552258a4a1c5c30242250a784c62b02623c2415049439e6a17aa465c94304e6232a7d6cf09045d18de02986369f57229c51a4fa995722a541e38a7e9f4310ec7d04f0b89d23c2a143c26103020a1a7d3c041038d335666a84ca9f4b0cdc21c4fa3867e10e27d0cf4708853e7e78480289f373e6c47f4f9d81b20faa78bc21b1e2e0a7244cc03300b12226444827f04ee22627bbcf77089e113453a49cf888e273a7cdc27d13d93ce631586311e71230e462827511853e5648683c7122118de69486390c6e18c41348f9503453c2631c863701a23c2277bc1351ded3e6622f8c409f2f113c4274f958386035448341bf862e06fa7c9c94d14760ad45344f919572246c2238aac837f0c640df8f8f81420efa7c6c64914c93a4647c8275120928de51b8e909f17041c7354f8991ca3102535ca6b13e53e1e486827f14fd3d1e4d18f469f0b240c0d2894c9c0309fc13d88e8950719243258a82860306a415c83011c02051a0dfc4bd037d3e0e033806503453e0601d808c9eff14340ee4f7d80e2068a7bdc8c901ca23aa7bcc21b1e2e1d0a7bbcaa5089629fa7bac44d14bd3dce2d38d109ee307040e188411bf620aa7b6c27f1ed91b4e13f86d29ec73d8c33d46d3889a1b4a43cc31b013a21e27b7c50d03b53db615e80e109063bf26a1cd430b613ca62268f289ba706946e94d518b8235427b5c36d073d3da6174836e9ecf00741a6430183520ae41804f6587ba15c27b1c1230cc5151e25d84c10a8d3bf60d28efd06011b4e07081ad0582121c3698efd8d961b3c33f868d1df93d8613c8a129ebf04d40ee4f37890e3cda7a2c9b51e8a26a20dfc4c30a8d030e0df80c29ebb065c1504f5b8a0614b27acc12d05a2086c14e4f578386099a77ecefd022d3d5673f85c3056a1d742f44d85893a36142e08f538e2e1c9a7a8c4871c3739c415a81211c353d3e367868d1b3d38be2a08e2e9e9b19042b985ae924b18e431b8d3701e10b1e16389249e53038c2bb8f28925313bc4944f4b807203c275ac21f04cd268e18d8317086125fe75a897e8ff303844d147f78fee1fe426547f38fe21fcc2654f49843e09a2494c2751db5236e11e8c2e919f24a446788db01ca23027a3cd2b086d3d1622688dc9e870aac2e185730bd13d0605681a29e7f123c23d4f3d85aa180279dc06d03b93ce623e819708713cde2f48f358d1e0522799c57914253cc62e182849e5f3cbc13f827b119d3cbe46a827d12d93cb6070814c9e57124c6e24f299a8616ba793c28b03b525de24d89769e4b007c00d80ac8203040420d49299e4a24a44914f2581be03844b8497785de25da791c5750c8219f434187470eaa179c30985ae9e430b2c117824e9e3f0d546314f1d859e0b641164f1b94fa113c55c4a3784fe09cc51b4e53803e04ac7294f1984361d0a78bc19704d13c5607e82609b630ac46d84f1388f611d40998d86883b161c20e4f11849e08841714f0f878e) (q (ReplayFast.packedGroup 6 0x3a1c5714215893e126c10a43db893e126c24e8aab066e2a4205bcb23016e122c5648b1906a613341ad83650a9e2c2c58180370dfe2c1c2b0849b093a405428c86ef0bbe198419283db080202fc58a8afb1d662b7228cc4fd202a34c428c4b0b86ca0d6c1a9902f160712bc5818b0f1d3e2c2a817c6ff07162c5258fc49f202a1dce1e786f30dd5122e59180b71632122c58f85a50876136c81790290ee629fa817c49f093a2a3c557902d8a7639de32985588ee72c8c05b8b1909162c7c2d2843b09b6127c1b49029152a14ec3b98559033a39da814c6530b2216ca58fcb19016e2b242a7832714f92c7625584f08917122c564854f163a2c7a800c33116812c7e24f838f079e2d3437886e120292c76564854f091612bc24f832707320e3c1e786f10cba1b841989015167e2d3c74e86ff08422d2a37cc6f90e5e13e256bc01b01e12b2626d8b1e8ccb1274332448b89b612cc24f849b163e2b242a783cf0de21bdc32e86e10e420cc402f8b03160e0e2c58a86ff0bba122c6af8b0b0282101456b8adc9587138419885a50cba2c72546c49b092229ea542c0af008e11461b58e34816f02dc57f421580c20dd205bcb23016e12cc2668b19042a2a3422880311586103c80f831d0daa2a1437d8324958712cc2668b6515d22bcc80f86f10de62d7432e86d706620c745a183fd1d0e2d5a228ca8d016e12cc2668ac308a20c84542c6d50dae1974379833115e62d945ad8b47081e2d8421083e5093e12741cf837b15092bce24f854f079d114624e84090b4a11441914a8d816e133424f849b20561b5432e86e1066240a41b8837500b6018424f84cd20561b5432e8331203e12c424d849d161e2c0c8008af30842077c0ee8dbd07822a32815c31d081e2c52814cb03099a02dc80f902d160e40bc8159001a00240a4585502f872a2b4a816c4cd016e407c0178ac3161e2c2c815c421096612bc6c3801b06d60d3a10acb19164602dc25984cd042a00bc80f8ac306421b5432e86e10662017c5858b03160e2c3c235842107c9085659180b7099a08541fe9029864a198436d831c842b2b241ce8214a04b1b9432e86ed0daa0dd40018320842b2c8c05b8b19159211fc266849f093a4094198901f042a10546a486d70de60f3c2a78b5b16c22d1c813c4211535407e24e84090b4a0c74228c70f08a1085625984cd093e085418e86d70de6407a812c4cd093e126c372865d0dea1bb436a83cf0642153c001837507ad0856259849f042a407e1e7854f16b62bb45b08e87168d085625984cd093e126c37886f30dc21b5c190800306ea407c10a839316963a1c59f5023821e2b8a810c03501cd017e24f849b00bd407e1c98ae2a0372b445628acd1d0e2b4a80cc49b15390856204840f16ba2d5410a8b4c9abf126c80d4ac387fa2b0a56bce87161d2b0e1918d5f06490f5e5b28ad907262d42192c49b093a15841eb40b7896e12d426684af0936126424e835315fe0d841af835515862d7c5a28ed71dd2011c74e842116b20ff42b083d70cc21b6c80f80a1064a3524015802f15d62b5c05b9018a03f016401583248dff126c24e856107f2407c37f83d6a03f126c2ee83f9091140760358028816f3e0c05b8898a03717742445019805202dc69b501780ca01ac34f5015893e126c27e83728663127c24e833094e31084538405f80be0dd2809c0cf0051335618a832719a9085e2b2821691f714ec47d8e4aa0230f2c501500f85ee164c31e4d45889e3512806c2dd0c0d402e2c885b4a013064c1e150078b3210da799c5731e6540162b585670c79400e2ca863d0ad610e262ec3f918b940062078fff87fa31e27fec1a7059201f40a545e58b8212042f24ffb835e3fe615f83029fef03ac0768da29ae706bc1538302813302646b94ff58b1e16342654ff38c9a3fc625685b49fdf14247094fed8caa3f927f5c5911fd30cdc3b6819d0785107607f844708393f9e731820c9fcb0b5c6f2460d8c1a0c127f1c64d0bfd3f8619b8e669fbf164421b4fdd85a2355a7edc0ed011605da7ecc50707113f5e275863c9fab0e941d08fd389b634ca7e8c1af06053f3e24083d51a15372e0d78dcb01613d9e18c8315098612d4296839e94b712fc7b349a194b625bc4c582bb1341296e52d89ed057e280252dc2b7058a296a4b5c4af097214b2024c349069e012434f412592d604944ba4fcd834e0b2403e817a9f2714142964f359e6a3e4a65dca8114ae0b044aa48cb919632d41aa8cba821f05a40874f8d8c8e3e327a4c5971e913ad62cb8eb49e2b09dc78a4f2b8b963caa781c59d1e0539ee0828e7a9173174c45c4e4385aa390a4d7c9af11b9239e7188aa511ce244a7e5cb7718a93ef65bf81e718292dde7de81e903ca2dda7decfbd16f93a5e0238e969f931d346d0840b07e22fb27e3c9e307413f1626d832a9b2b046c6ca82fc9f8701cc239813a9f8310045ce4ecf9f823b3c5e04fc187fa10545db4fbb9f76320a7dfcfbf188d328627e84ff19413efe60881e716f53bf60708efc9f7b079c0f48c129f7730640f38b8493070a0c61949299252260a753c0611d4d3ee61fa84071a153ede206840507e62faa7dac2d91b113ebe26c8c8e9f5b2f145e783fd1795031606283ff129118de129863704993eae26b84d319193b96772841507fe3302772ccb7080232c2767c3ff18f9) (ReplayFast.packedGroup 6 0x10841a18199015e11f21e8cf39077902be2e785d30995017e24f849d00be0dec54783d100be0dec057805b016e2c8c24f83d708aa2a521e8c05f06f602bc02d80b716460f441ebc49f042a2a221e8cb63093e2a242b98577081e0fe42098a9707a2280a1b9c61902fe06243088d4280bf02bc02d8b630936017c55a8b2306e629ec54e85730aee103c1fc8413156e283c1e8cb3b16b22bac1c68329201a039a1b9c05f06e50dd65a283551675044630c817f0c2209fc2d8811112590cc605083c280bf02bc02f805b016e2c8c24d8455153a08565b1840f0826065659d8aeb021f00f469940af893612740578aab093e127433240af842a126c1988919021e06541ba8073071206640cb83190876016c591817f03121844057842101ae0f0c54e83eb0a76105408a86830eaa0f4422a8ab50aee3c345078f4914610f4624d8ab310e20f5a0cac331063202dc591849f093612640c88193032a21c454883d107ce0f0c21383db06862a7420a83fd15ca057c24b8d6d08bd0f9e31883b508710f4605b8331093e126c548819308420f0c29d8b2310e20c647178e7b15660e4474c83d108aa0f5e53d83cd120e22da1e8c62b0c46126c54e8ab50ae615dc55b8a0f092a180404182d9036d0dd6198849f09362a44057842106ea068431c83c286eb0cc40578f9d084a108423f831908762c8c24d849902fe06240d1806f10e22a7420a837514f6115448c8ab50ae615dc55b8a0f092a1d0c4ae8a4f07a2045c13b8d4d14610f4624d818502fe19f434381491b3e0a8c6c48a6286eb12641aa8ae1019e3842057c33100b62c8c057901886e70d4c22f43319646016c10a846b093e0dec0578a88842b016c1c58b3a821f0e0424f849b06fa2a42057c3fd16b1017e24d849d1555016e0578b2300b6017c57f40af95b22c8c02d805f0a9e127c057810f163e0dcc10a837506621b9437a83ce86eb2cc41c58b3e86e7043c2a7849f079e1bc437b865d0e422a146af8405168108562688b5d15862d0a087c35b06ca2d02057cb2300b6153c268849f015e0d942d286f9079d02be591805b00be2cdc05b8ea280bf153c268836115e62c7c80f86f10de6197436b8a851a920c746b8840f07fa00bc2ef84cd072640aa02dcb2309a21c3402d8b3d06c2407c5b0805f081e10541fe8b6515da2d6c0878421168e0cc432e80af0daa2d44190802f07ad043e06783e708d6043c1d1405f89a22cf41b0901f16c2127418e86d50cba1bec5428325168e409c5ad405b8e1a017c02d8aff072a0e7459184d1093e126c1b08375063a1b5436d86d70cba1bec39086f3150a0c941e78549042a2d3c59f8b4b0912176c4b58518842b0d8424f8b2309a20dd418e86d70de60f3c2a486db0e421b5437080b709360dcc10a84fb15f614b459785db09110dd61b084d1081e10541fe8b4f15d22d5c0578a850e222d0a057c49f0936409202fc05b0e1a2c8c268849f093602bc1d0805f15fe0d841e8871f06621b9432e86ed0daa0c84001802f06ea2b3a1e8cb2309a20d841fe83d1082a10ec24f832d0842122c2a483cf0de61b5c190802f0bbd122e59184d106c20ff41e88415016e122c3748ac52036033c26083e7091e14b2245cb23082a02dc2458ae30a5a033c24783e687a32b443748b4a80bf1c34057805b164629c45658b3300be1bbc37586610dc60c9459a83d116622a161ad833094e302bc02d8b2309a212741b0831d0daa197437d8331064a1c7c538902715a129c61b0849d0dd22d2c1b58a708e3f2b343748b3e815f016c3868b2309a202dc24f849b0a0e0e440578a8506c20c7436a86db0dae197439086f306620f3c2a4871f15322d0a38fcb2306c2134418e86d50df60c941c88ad30e3e2d5a569c361093e2c8c268831d0dae1bcc1e785490db61c8428380b709362a6656e8488950b1c3457f471f86d6126c24e84210eae0dec54c47119d0e12ec28c40af872202bc57f466586f62a3a1e8c36b1f0902be268849f06c2103c20a8ad515d200bc19086d50dae1974379833107a22a145a1405b8e1a2c8c02d80af07221c443328b37081e2d72332c4d106ca407c2028b38815f134424f83a115a60d9480f8acb1666017c37786eb0e261b8c379866506620f4420683f3166202bc56f8b35006a011c073805909220f6a02dc4d1073a0e5402d8365203e2bfa02dc4d1093e126c59b8b4d16ba0d842079019063a36f436a86e106ea085402d8af116591c4658783910a0e1c3459184d1016e127c24d8365203e199459c87110dea1c7c1e784890a922b762ed852c95a72cdc5698b4d06c21ba2386c0b70e1a2b741cd838d15b22b4c5a6805f0dd61b8c1958ea306a6400257dc49f0936384c6938dbd07822a4256ec70d16c22b6605b8e828e1b02dc591836515ba1c342028b6507320e2c56c8b5100be1bac3718afa8e1b2b741b280b716461994386865d15f70cc47518b4695bb0e6c1cb838d06ca02dc5918add080a2b545a7805f0dd61b8c1988ea316852b761b280b71646127c332870d0e22197437086f50e3e0cc41e7854915ba017c7518b3e95bb127c24d8ad5159e12241b985db09f614b2564c33715350f5e1b883d68dd300bc02f86e90641122e204841507fa122a37fc5550c79177e568901b159a12ec569851986d63a7a266cacf169e408c5a5448b8982141c5a58b3f169a)))) (q (q (ReplayFast.packedGroup 6 0x2b2418a849d030b2a6c1ee886103090656069805b021e0654591421587ce2a6a0cac353093a0da45a28b59064a1bf43718335164d043e0ca8b23016e017c0438111042a034c02d810f16be1034575410f86f60c5424e803d019e043c1eb8337067621ac01480af1c49043e01e810e832b2c8c02d819500be016c5af42158222034c04383390a820dec1de419587e62d62099c13300510446591805b00be021c088849f151205fe1e88b5e8223127c01b8b5f1512101420683f316c62bac5ac810f8922039a069c49f01a6043c53740d3810e017c02d80b71646186c24c817f0c22034c18d811107ba043c4278a751c5e06142158343015e132c1c283c10d3e27240cc81a1014211ec31e88ab032a29f45468dc1150215cc53f865514ae32ec3a08fd10a2a1b1c28986a71bd9065624c85c90ca62a042b98a7e830b38bc1de83c3070a067480384ca8223127453c810f822202dc19540d3893a034c02d80b71646065454d40d3810e017c1f380d30c6218ac1da8e750869034e04380d3033a288a069c05f07ce021c21a8629144606641db847c810f017c02d80b7093e126c308849d01a62aac5488d471462043c1f383db14f60d1410a8087086a02842c888b7156a061448c43458936017c069849d1556127c54883e707b6016c31886230b660d12043c49b00be034c24e8aab093e2a441f38343021e21c4439805b016e1a7c10a84350b2a021a10ac49b10e621c424e8aab093e2a441a183db14f612640cf842f1ada246410a8ab487cf10cc218819d07c318c41e1410f8936034c02f80b71646043c55b434589362ad453d8919042b113c5af418584ee3512087c49b093a2aac54e8573156a1644218891907b629ec2258b5507fa100459b810f15cd044602f805b16be0d7c59d40d380be02dc591849f093612745558a9101a629ec0888345068610ac0c282150342028405288b7079a2acc1f0801307d6126c24c83e7200a194c55a43e1893621c424e8aab0636126401483e109962a742e48ab70ae640a455a4215893e126c54881850d3e034c02f805b016e2c8c10a8a9c87cf126c54e84990ae6112455b8ac10c9e401210ac21516be0e2c1e8c4091675061624d849d1556044421580d314f6017c02d8623153a126c2d98b5f08922ad2088c49b01a629ec438849f15221274555831b00be04441e186310a762acc1e688b71d32014c7a34111893621c424f8a91093a2aac02f80b7033a401c088843681a7017c05b849b093e2a441ed849d155621c418d8e99030a034c68d83ea830b401c3b681118c6216541de808786fa132a02fc05b1646127c24d849d0876017c043818515562a441e88421077a3e3c1df86230a7622dc0c98ab3079a29ec22a8919156a15cc2bb8111156e283c2458a6287a3017c24f849b030a2a4424e8aab010e016c05b8b2306ea0f6c0cacb5907fa10040ca4375877a0efc3188373833a10e20c2c05f06e606141ba836b077a0efc315819908f90dd61b9805f07a20ef402f837307a20f5c247837487a30dac0c24375830a0dcc04380b7164612741ba8ab10ae63b8c557437586360f7422a8e2f10fe15cc441418586e6017c05b849d030a0dd418d83d107ce2ac4441851887cf0dcc02f83e7091e0f5a1f3cf8506e90f4624e869f077a06642108dc115610dd60c2837300be02dc24483d1062e0dd434f83e70332220c2e5847c86eb0dcc02f818506ea16042478a808b03017c315847d06e6061424483d106ea16041e6848f117e220c30c458180be0dcc29d818506ea123c55d448986ea12742478ab0830b115c02f85df031202dc04383730b6210ec1e8831709120f9c41887b5030a12443e9448980be0dcc2ef83d1084e0c5c0c48087016e05fc31585810912213c4aa8a431c5e15c4486820f01c23d42244c0b7010e0dcc02f85b108fe177c0c483d1062e109c3158581091211f421d83cd0c2e186441887d3030a1ed230cc133026e0c5c48344898a7618ac0bf887b14a2257c71784891235185e315817f0f2a223c44f8e2f111a12262b880e10911177e05b805f06e60c6c22b842107ba0ef47c7853b1c5e174e4278795079a21ea2d8c3751f0a0f5e1de83bf0c5638521bac47508ee18ac70f4373810e016c05b8b23093e12745478373152e15cc54a845506ea0f5a0c2c48703090dd624f849d151e2c8c0438373152e15cc54a845514de016c2d884210ba60dd20c2c0e10309174e24f849d151e2c8c0438373152e15cc54a891108aa016c05b8d33007a12444ab80e115d516c623f849f010e0dcc54b891100be10ec248895701c206240c28a46831304e46ea4185830a05fc0c482b51b2e05221b9c08700be016c05b8b23091e127c79589570b9611ec0c7849d093e2a3c21d891101c20f5c22a8a950aee0dcc501827f1f6a2972043c49f1512127454d9019010e017c05b886110c62a9c1f385cb1c5e0f742478474810f126c0438a9c899b3c343a78f14810f127c54480b700be133404383bd062e21841f340878a7618ac31880b700be13342d886170c22218453a8863154638bc1e683dd11623ce423a858108fa15c4050834508fe25640c781370272083c7cf8a4b1ce2021c15a86bf0eba0cac56d85ea8b63127c24d8a8910c22a74431833707ce3ce428cc3dd1c5d133624e8a9a89170b641854489841e386a1f3c3bd0d3e) (q (ReplayFast.packedGroup 6 0x82e431847f0922080e0a188810406170c176885d10e6208c24d8127048e204c1058469076621f456f8859075a19042e182ed0d2a1d747a18a7a87672174320843d0f5a1a5c3a88f4d04ee1eda105c5730c82170c26384b5098612f438a875d0bd20acc3f9420390c60c5c18d8379109a22040a186410b860bb418c857310da2174439842f07aa1b146808cfd0d320ecc3d6885915be21f20a1c1431109027e0a18885027a2b2c49687af125a082c15a88810c82170c09082ed0fd6222c40083c50f12214c4258563093e1b1c3c68695013e2b04101886491172aac0d281211bd61b0c346888b1ffa214c571878c925b0ad4440813d02860a040138315002e0c6c2b980f117a60b8c25a802309860c5400b8319040e14b4102808d0745216e1ba885a828718ec0a1461d8b0e3d4c39143dd835a24b2154c64904fe3bf2105c881062e0c6c542414390e60f744408529024e0a0418a8319073e0e8c23f8b0b092a01e410586490552050a105c319062a14a41cf84950746008c00b8845041602321eec87d10e62b441768881062e0c6c24d85c510ba218c3d686990c3a1b143558a9915ca208c1bc886d07aa0f72572c49b15a21eb4440885d0d2a19ec431843d15ca1edc13b80fd1ba50f761ee8ae58faa216457283cb0f2d04061ea81009533131c25a84c3097a0f1457188050f2e35d40e687f2950b161c2c48a848d7704b454c42618f2e112c24d87b10d76198c5818261024e083c721883296071f543d887970246112c3314ad98aea312253dc84510d3195c7f2485d862e0c6c2c3858915b1213624e849b10d1212e13f8efe8897024c048844a90530c5c18d80ff01fa20a2423c2070a591c3e78e8d888acb191444242a985521f5210cc56504310c7e387831e8f630bac17887891009023e0478a7a8f5b14c4299844b90b20f14402443d88961ec442387ad087a1eba423c441088a212a3d8c43b1605112e423885d0876131c25a84c3097a1ec42258b0310992c2e24a87d4960f131c25a84c3097a1fca423cb070876211c4404b078f6e1134431474b85d60bc43c487fe8d6f3964738456380fa050a10bc4d90ac6085c35b874b1d811a8e2c9826685071e244004219818e0a0c10c86a31af90d5662f835518d12c0e18a831706dd1a0e10d826704ca18a43414aff82ce023257dc4611d352bce2738fa695db2fc41ff8d0895d716d43148600905320a41bc886e95d3081c4224ae783ba3602572c63b00460c5424a80890bbd18ee247863a95c70c5c18c8f8e95c310ec7e44adf862e0c645574acd959a22123c4c1ff0f112b7618a8319074505ee40c880f0c86145c164817a8ccb21f444288730c86199256dc317063603f407f8ad990460de44364ad58a2e39e2569c18f06152b46440864710f91e260fe8788959f322c6188237188518ee18c831b0c752b363ea848510e52b2e3ea848710c5268e22a88478b22268a3c4c2010f1120f607285791e6d1e263c483c5107a0f2c42343c58a8a0c5c18c80ab07892b260cb819102e52b166838cf107fa3442561c12f1c552b0618b83190a5e14c41e28852955f14ec1de4a7b862e0c64048809314f52aae18b831b01fa03fc54246098156182254cc29f0c3e3f92546c5930436099a542c81f06f2217253dc8530c122002538c20103b9298e0c8826a944304a4075817293eb053c12944718c7a11c437b49f38bee17c431e49eb93fa113c47549e187221a7a482c4eb0b3a3a7247cc4eb0b223a72468c53b1d2d140e28185050c791d9e7c18f408eab1d543b3827304de27ca1c3c0a5070d21ae7d58d6a8edb32042d38c848c37195430d476791da09b448243b18ca20ec23aac9e111f209e4510474f97ba10145ec45438a862e841fe8ba68e870c7427186788e8300bc190471f80620c8238bc4d309c60c4a388cc450e1b16946244387870e1a7a382c76b1a991bf624a83a68df707b40e246f980ea14440ee46f7a00a0faa0bdc48502f51bd64f589f7054e25d2378c40f1da51bbe2518df68ddb15a411746e99a6e03d2146c28d045d1b8e51b89208d7300d48094683832e0a7233ec645024612140a146658a2e3f32157c5cd1aed091e15782468cc319546f2465b83b201b47be461b8b2616ea236c46d07c918667728fac8c2f3e741bc4611823206b47074217818e085a2efc3a11fb20e9a2d9c1e916f516c67ce824c8917122c657458189a63eba2a1c3f108122e8a28cc1c103f5087610e82648a2737f40b744999f7a3192245c2fb11a1122605c889888cf34dc7034449835a06bc4464287863a36a475f41bd837a017432d424784e208442e18575050e1ae412342878d761afc143442f89021c8a1f3ce43025a27d469a817287bb120c23343db8e2e1c1208bcf63022d0f4617c85430c7904ce09b8132876f00cc80e41118222179a1c2ce1d0bd10dce53a8aa3079a22c21a2c90d12360f34446421588be116419b8214864b3e746a3421586e60f0a0cac0df140d061619b83e682ff04e40c483e90bae0a72088c7670da20c0a01dc03b067234ca087c6291bb9034e2c884550ed902de1bc8f9d1a99021e2a083430785017e31186211fd1016e02f805b1646043c0bf811101a6127456480870222017c24e8214810f0444043805f016e127418d81850222034c24e8ac8821f0444069808700be02dc24e810f032a) (ReplayFast.packedGroup 6 0x3ee238ac3a709220e22349c1271c791a06050869e8cfb005407b4665905604843e341b5836a3622331c3db03da083231dc529041917be3e9848510e117b640d8565106917a62df85c10b863dc212fc6c70d4e1b3c1788091035e1c7412f818c8b5f19147e88dc70ef5162e24e85870d2915960e186a28a33070c1268811038608ea263c1910615130e0d98df8897b1f1403e8784896b2efc11a8c3487b7200c100887b03fe0f6a24fc6451ff511a63278e0a87b71e5440183db08970f2c42b443d90be1f2c3f4883f10ce01f433e442f802a12dc69943ef833a07ea155c2ab1fa10f6e05585450a310f161ed87228273190c56a40278272009a14dc1c303820b4c14d431b8bde182c2f64183839a14cc0c18552863318a431082cb15a60a7218bc29d0532143c693420b825a082c14f43158b1e13b217ecda10e9a2b8457642a788120fcc676409f880a100c1f78cee811f120c2438ab6804f070c0e085d70541008e02f876e802f2c1c3db83150f2e027c17e8845062a0a9c04780270046005c40988631fda023421e87d485fb0bf417d83150a921e5c10683c5085d0c5617e854900ae02e423442a7862a08c40478027002e0c5c18c831b0f6e112c4288859054e0efc1de886d01ea218c0cc862b01c611f443983d51795112e118808f004e005c18b80f510c6038c22583ab178d112e047831917910c560478315062e232a17ec2fd011e0c5418b88cb10a10bf626384b5098612f443e80570f2e112c10082fd0fe5112e574887c887b03c4070807d16d50bf60d7808f087a2b7c3db844b100a216456d811b0cf61a0433f86a70ce21b2c4e580b103c60bf2080c58b0201023e04787b68507194c2da408f811e02e4141820908d3027c25a84c315ba14b4231c64d075f402c22b85b88507015c047c08f075e2114139828310450a9e4d1809e8507027c0bd86a3033a027c2c98379041e131c25a84c3097a0c5c18c83bf0fe620cc23182010aca06b415383030d8e1afc44282831e61118e3cb887d085f0f2c42c43af813e1954101808f004e131c11783af102609bc41143af813e195401380171fca03c412743798c9a16d2141c1cd1009085e11b821684c318ac30141178caa194c106408f811e09cc411808f04f2045c40941c985d6048c0e44117951a027a047c845022e027c32a83ad04c2023c18d831903122b343e6830b036a131c25a84c3097a1e5c10386650fe505ee2c9826a811f211404f8655075a09843e6831b0632062418b8789108a045c04f8655075a0984165817b06f2213400b8023004e03bc15181a5075e037c102808d0506048c0478829100e1ff43d082f1012201f43318685028d0a0e3c987ef00fa2da2047c1a50246121471c868515560a0c3c6808f0cc50ebe0d2831b0632062418b8379109a211416581170f12206440787ff0e961f744058485024603fc1d782050f010ebe04886931ff905ee1d7881f034a09bc3ee8205040e1e0440b807d02f50ebe3df826f0f850eb61668de484c3045c18d83190312009c00b80f1075a125c3ea80e11775080e2c985b4822f211416786510f12173401184c30616063c0ee829e813f1edc101809f110210f443188330f622b6c31d8873075e1e5c0d5844b04c2211432882cf085e045c13b827d0616208c409818f1e3110be1308789013e20cc101802309862b9c3ea4261875e1e5c22587b70356080c31d8873013e20cc2e68adb110221743d88863087a192413f8f291026045c3ea8f591046098472041178936045a1d7c2030c7621cc3db809f1066218c440843d098e12d426184bd1b061f541d786491eda1fca1d7c203013e20cc4228651059e06d418543ad8faa120c439411781c2045a0c0c3d5083606046a9428385d60bc4141420390c6080c1d6842e84070eb42348027062a005c18d83af08c60fdc1014463804e005c18d8d0b082203c45f643af804e005c18d840f07fa10540788bea875b118c44285af15860ebc4408315062e0c6418d87b110e60e7c2408fcf0a2a342c43683ad0bd1118e440849f075e10f418b83190636118c6848cfd075611642f4c37510b1118e2488469075e22041ff8715062a0c5c18c83ab16922f840b483a30a2a21cc1d6c3ad08c6221402d86410bca1d7442e869488d311a42f484911102127c18a831b19de0c6418b8ce50e2b21cc1ea8859062e0c6418d837510d917a623483af062a0c5c18c831b158616bc67b8ce519de118442a8adf1ecd11a61d78881062a0c5c18c831b085e11a42f487150ae61f6443c848319da338c1ea83ab10b621ba38ac315063633dc67784610fa2121c43c45e9813e220418a8839105e15cc2408cf688d3027c4408315062e0c6418d818907ae20e4416857319c910be04f83190636125c0c48832875f220418a8319075e127c67443af86320c6c23485af1a020fdc2178491063216bc234831b1a020fdc21783ff17ce05a418b8cfb16a610f468183150746145402d8881062e0c6418d845906ea2214320885d10e621641d78d510bc916be440849f8ae62212234c027002e0c6418d846907fa10540788be288d3009c00b8319063634041ff80f117cd10be18a83190636339c67f83fd1a0909d62c482750b5d0ece31486028417187c6f2420381e235ea0a1c5150ab1027e0a1809f0fa9050e0a1820b1586218c43984810405))) (q (q (ReplayFast.packedGroup 6 0x70c0e086451bce158c28a811f0542187c3b741cf8b7e0a82087c5150edd030e0878207018503de26484b7098a12fc3f940c38186073c28c82d50462043c10880990a76156428a888301ee15e443041cf8462146417081cf021d084632b861f0c9e1e220e7c64f1c8a0262087c10f0a32198c18481cf075a0b6c624810f03860844155823d975a08f46114211896e1314296810f050a070c3d687df04221f820e7c519050a043c0108015011a097c16781cf0fc212f45bd425f846214641728281096e13142968021002a023408787ad04bd073e0e783db038607343ef82118422308a144c5cb1ddd0a1612a810f050a0f6c26481c3096e131425f81c10aca1fdc0e7826704ca07343148197054217b2087c285021e026428c82a307b613240e184b70042131425f81c1002a0a2412a86a304ce09944438629032e0a842f687f70d2614d443a8ddd01190a261428519096e0084262801509ca09bc13c881d0fbe0fb42f682cd059e0234296828887db139413787df104a08c428c83db038607040e6853507da3b7c11b82431785139627283db038607043d187a5042207346074535821e146415183db039a0a246ba85150ec21aa2272c4e504bf0f6c0878519054607b410687f50fc2097c16682cf0f761fec0d381230c861f9a272c3db03da1464106830909ca0eb43d344e587b607b41068519096e00842628015011a0a24272852c8513070c0e08289046e2de460781e718690a261f682890897079c64842898386112c5c74285821e14641ed81c303820a2413d827104fa1ea418487a30b5e15d411b8243181e2eac0e682ab0a6a0a145bc807d0f8116be144827d0f460f6c1f681cd0a6a09c413e87a48a6b070c0e0826704ca18a47ae87a689cb0b3c3d3444b846a2f041558b8c87db070461042ab8a32008400a8afe851331242bb87e918920f6c28c81ed041a073c0e68309096e008426280150aea0a140468b7b0f5a12f4167852c850b14641d682db106d073e0e08c10821f146415183db05e2070c0e087990a660a143cd8647021e1e4424d81cf0f06099c13285850c52065c15087850b8a049c3be8e6d1bc1073e08787910f320a143cd864707b614cc28c82a303da09c42c489770f0a08341678ad90f3d043e142879b004e1e1404c81c30ef20a2413e8783039e043c13342858aca1e0c14280270f0a0a2610883db038607043bc826f193e07343be42858b7215943c182310992009425b80150ef209bc2e9845507da1e2c07a8e830c31073e3bd8231004a00543bc80ef01be2eb20a1c1a70fa503de28c82a3099212dc26284bf0f2a1fcc103888310861e24322849f0b7e286204cc099089621ec10388428133112c43d885701ee14643ca809902860b541ed81af0546132425b84c5097e1fcc41881cd106a272c30586490d520a243608565050a0844410414385f608c428c82e10f12009c30f862b035e1464151888310e2218424081430e8903de04c80c38f2a008400a808d0fa608c4012801501ee1fc4430807d01ca2da204cc8111072146404c829b05ba215c3ca851905460f6c3f88831039a272c356868d018619943e381a710661f0c0a340c38f2a06bc28c82a307b620d40e6860b13961aa43608de102421f4a04cc8390a32026416888830186215a0e4c3db039a024415586c70d4e07bc297851905461b2435285590a2a07aa061c79510861fc441881af0c8a20d204cc8390f2a016c28c82a307b60bc426481c3004a008400a86730f921f1c3eb85350c8a16bc36386c905c602340e486a70e8e1f2c14080270132272c3e783eb039e17042408e370d2a1d6c0f384e516f2030c5c1467390721e540128021002a19cc04681c90f72219c078807d01c22da2339c79510721464151883d004e19cc36785af0f2a20e41ed80910fc6210424281231ffa1a2c338872a8ce719cc1ed80910e56072241ec2e30a3120e6225820710f520d628c82a307b607344d38302906701f43f847e78b8220f43f4425f8fc2009c3f641c98a320b8c01383db01220bc43f687bb0ff61f9c3f1849b0b82048c0d38dc70a6a19140e486c701f61a542c2825f04d61f7a417c20705cd112e225879487c7173c1f18ec490371244097881a905b12440428383074120ae0258e8c905312147e64823902e05c240fc61f1c09206e0d88d3e903302a401444f9886238b42ca822a89ef00f474244a789f2129c27b44e989d23f5a35cc6e703890f161e28100802f005c35c43b7802e0eda057c017015d04ce00b81328a27005c2894817802e37f2409c0171fe9203e00b8ff69017005c6eb4807802e3e7a402c0171ded200e00b8dfe9003005c7c547ff802e38ba04dc01701351ff600b8e6a8a7f005c29f47ef802e38423f5c0171b4914de00b85368fbb005c6b647d9802e35a22e3c0170b8d1f5600b8d288fa3005c69547cd802e241a014c0170051132e00b84ca8f8b25a450947c38f521f1c070883e8f7f0d843a047b7861a1d040178d9a8f632dd40f38bf88f5f06b46ca47ad83823efa38ac71507451e8623c85de8f2f164422a86b0855719141554139856604e2153c405054d1e4e05089e08f1b11547f547899d961462236c56b08d90a3606a828c8de3172c79f453d89b21bc210ec10304390e1e29e83868f03005c0f683db1b451d3615a89428e970bec461471d881a) (ReplayFast.packedGroup 6 0x14142e8c5d109951ece377859909950d8e475827713bd0d765dc88db19090d5e1ab8c5906ba318a1abc36306ae31aa3d6cff108bd1d963b28a6c8f530cf4276477d943e1df453347a7815e3d92235c46b14910ffe1ff841517451e961c28d868f472db45b983fd16dd17ee2fd82128f3f2e442d28b928f371e6c2088413196d1e6e659841519911e662078bcc880f102c206840719ed165e2cd859709951e5633b888c8f2302bc3c7c13308f51e2e260822e829f053c4f147898a12132a356c0170d591e1e62f8bb9082231fa1f6c3ed02ba054c38447858522068a3c1c5f30bf2084a3bfc56d0bb11df613b89028ef70b24484477581063d6a04dc7cd013601da39ac7750e6a33842d48cd88e6b169c2d58cdc8e5b1cd439647798ca61dde40985b48eeb32b465485a5194d1d9e27685c6862f01a418b81d880cf019c04647659d2628923b1c25d0a591d8632686008eb718a430f85b48eb30f7c24b472b80620c4a384c10d03451bfe270831284bb204c12e46f7989a0eac625434b88520d2a189c4d3062519e626986790e811bb61218c568dd32e242d38b8c8177033401440b3817602cc0d1469d8d3a2242372c2e71df2093a371c9eb14251b363e884388d8704cc23c46c1815e11d235ac24319091ab674a824e8d5328dc74886e28d3b2c144cd46738a123c9a332c3c71575198e1e389568cb727f450183c7142118f6057847a8c770e0c23b4633970231b40f38c168c5b306c5c381e7191104d609a81310051030e10d82cb0185189651e850907450c6e2b98487063518563c081fa8c1f1344697404f808a013c02182848c1702f40d145ef9e060fa22f6c4d91b5917a60a881a28bab10d408280f48ba7174c2ea8bed081e2f522eac3f707f22f722e9cf0f17e917262e682cf0c0516be03881a28aeb164422a85ba8287050c41544e9828613a204bc143012d15a60a187668a07050c2814471828611c22b1c1430ded14d60a189f289f3050c37444e58286196a263c1430dd90f460a183d088cf050c23344bd8286400a251c1430f6512760a18f82890b050c802443d8286403a20fc1430ad10fb60a18e5e87b3050c6ef43858286393218cc1430fdd0aae0a18df48537050c3ba428582861d6212fc1430b9109760a187dc84b7050c2ea4259828634da109c1430c79068e0a181a2842304842e183848103204c2db400b8016001404041ef8ace09a20f0cd5915f1072655683c7151d05b60b68ed4837334f457c41a995f20eac1ec86e4828718cc31285b51b1e18cc3128b110b6e050a0c6c113129106061378a1e829700d407741438946239a013c0271511049e5448aa3004e0f1c458805714e9047e384841e821f004400f80f481ef0f2c5444015802a2852063c7650d8a1d8c383818081870c6478b82690c3e131a04bc5570dfd02562908527099501fe291852b1025009e1e58aa2804b13e40828432802b24e42428a0e801b030c28c82a307b603dc012879f0efe0b6414d82dd0f0e1e143bd877d0352048400686c30d9e369c6f0400d804a030c3bf80f70f3e0a6c3c281c30d1a1c2400a800d0426031c3c18d4d0aca1e3c3bc8e6f0f35005601280f70f3e030c3bf877d07b60a6c3c281cd03860704607400d8372009407b879f0a32030c3bf877d05ba1dec0e182a30eee008400a808d05b21e1c0d483db05361e140e68121004e025c04a810f00fe003435a869d023e030c012877f0a3203dc3cf82d90efa0f6c14d8785039a07b40e0863b183d047e0e0851517f21eb412b81e1038d043e0a3809981ba093a013c02501861dfc28c80f70f3e0b743bd829b0f0a048416c877d03920f6c0e6878703520bc40e181c1004e1e0c04c8c931652327c12d818c81330f6c17881c10132063412e8259192902660e08b2504ae2caa013c02501861dfc28c80f70f3e0b743bd829b0f0a048416c877d03921e1c0d483db05e2070c6a682650f1e03ec24e818c804b030c40880250a320b641ed809903da391c106402581ee146401281af034e212416b87d6804b03dc28c8025106e009c16882cb0fae1fec1ed80910e5621dc3eb81230ff601f428c82a30cda1a1c0a584830879009607b87fb07b6024404c8519039a050c08f8121024e1f5c43b82d71092009433586710d4e1b340f7860f1ae500961ed809101621324012801500f20dec6ee8491021e3f520a1c3db0122072402d83db05e2070c0c680fb0286099441341c987b6073428c82a30d5a1b0c0c5c1ef0c2a37820a1c0fd0f7103de3ca80c30a3203dc0a182d71021050e10380c30a32050c0e482cb0316190c43d418b8fe221ec28c82a307b614cc28b818b106107262ed8519102a1f6c17287bd0c86145c01388291019050e0108015011a176c04c84b7098a11fc2f7837b108e0e9207bc5db0186026428c866301ee050c17180270bdd050e28c814305a220420a1c47f0a320a8c1ed87f1108620c40e481af0c8a0c0c71186c7147621c2087c21108ed03de331809901ee050c2488e231bba16fc42180990a320a8c0d7810f1bcd08463168d868287210c43881af0c8a146415183030d8e1afc1ed84c9096e131425f87450a2a050c16888311cb61fca0a1c2110edd03de04c87d30a32176c17180270546070c0e080f70c1616fc2f485c105421fb408f856281ef14642ed82e301ee210c0a185190546)) (q (ReplayFast.packedGroup 6 0x30f46088bfd00c230fa0f2cc4703ca30e236cc4d70db235c2439c87304a52b7624283e495b709347568252837f06fc53a4ad9942611344754ad7815a096256ac50f0bb11d3e3a78c4095a714ec10490171c2d2b463c18d8883af075c0fd46098a8a18240558e60951f2a3c5e2840d196d2b362a784a69597165c13543499e060d2475c84eb04d52b0e725885c958315145604a3d947a320a560c0ab03f52afe01c80b301d602140144ab7842613a42cf4ab1801e2b5a556c59704cd2aae78188e6863f0c7c229444b971a112c61041e583ca304254cc4d309ae332a547c40908162f3a2f7c5ef1d292a360b58b1281673d2c58980cb019202cc70b457d8afa311a3c8c0d5045d16ce3c88d908b072a9c2268abc8afb16cc61c4447957a111c55844a98b0612a42be48298a2e190c414479f8f3e2e52542c33711cd29ee0348a6d83ea3dfa51ecc1903ca313a51dc7ff0d011d3e6278241190911ce3ff83bc880f1d3c203446f88de11cc1d048f3898223ca4bbc977069d27ce64189f3170928de66d854f19b11406609850117fd28d67678d6494570fcc2068bb6944b11641b74a1f8bc226c655d88bf07962a5a43ec0fd14551d9e7f18e030ecd04e636487470d8e1afc4d88a1f027229446e78ab28273145c09c887c943f29546e78ab6936326c46e78984943331dc5dc8401190911064ad8441119127de22a8fde93e707a4627484596ee21124f0c65d0665269e2a78c6293470fcc5ce49978c862a9a4bbcd7909d1142e28583a288cb048c232415982ca05640d1496d826611f20b0c1c3102d055e0b081570345185e30b845892a708b42a384a292a31f4421a836b0871035606880d4885b10b4212836e925f1ea42e347bb812a1ee629c84ec8ba71ee42e984130f7519e6270867891bf2f6c49788de9217242c4fd80df12a525265089011112d250e13f8f6092770b2415e89f69267110450648579b72215a497cbdb17e6104468b492d8c9a1dda3e1c64d0c051e163c282c68a6b0bdc3e1413f974a04fc5f74083810614d242acd8705f9189625c84b109821892255c4ab10a9214e017885292470b440db490d878615c6318862b0ae21ffa235c3a308d60e9a484c3f71a11198e4aa866312bd241e326808091f70de44b548f3896614b2470c3cb148d237e67c841319e9236e0d280e1090e1d3246ac3df08b1230e2cb880a90672ee40168b848ffb0d8433c404f8032013a063c481018d144e28c8512857720cc15d477584121dd20f7c56f03dd09d632482748c83191c320463b826e18ea081c1031b99172632885c8812b0254104800c89b301540288057001a00a2143c4d9050d1fc63be8fa087cf0b541f3420b859a082a154c44d05510f667ab87fc82c73a2c37c83d902c60e7a3a7c4030fe1101e46184070e9d230e6788cf308262f5a41ec83d1831230662d8c0118b2018460a47f188121fc2146c24f051a094a453c2691eae1f523ddc3fb0f7633ba445c26504d6070c2cb480b9eae202a443c27d14c121fe13d827912291ed613c890e8efb21fc7cb87b484db229c3be41818302221c475826d11ed221e139827913bd22164ed826d04f223ca441c27314592206513890d04e6295a06ac0d5034521f671b8a4e8533088414c424793aa27044e989bf048e270a43dc7d108691ee66bd87b91b3a174a43cc5911be51fae79788df1ec22652377c5250c9e1fac2e386ee90ef117c5864875841e39c23d9c8dd136a09fc4c842c78f66084a160c975058225b2092c2a502490aee15d82c7132d1816327860490e7093c169822e90df21bc46a42c18582248a41ac5cd106921c607580ed005121be47082c111810aee15d82b9125d210640b88408a1715643b7850a90db14640ba8177006a205a3c8c33d067e1e42433cb8703c6306a432c2971bd1218e0cb80770fa921864198933057e24ea039c01f00e60d5a42fc3e905f921766278b8503c6306242dc36b0629216607e87ae8e130964078435785361c221a8c8fb1c9600641a8435586ae0d5242bc4bd200e132a42ac4d3157e0c72429c03116d10d7e1af8d4a90a31664276484d89961ea62cc87a89097125c2ef47cf82ce1f3c17348498c4e18e42ac46758c4219d2423c8e71f751f3e12487ce908b3f2c5c581e3183d210e0f48c4a908304d4171483f80e604cc1c4483d980a31a40308c708a03313462580618a0201841d58ebb15f120e628781da83cf2e240f38c1c8697050c1a581a2906f117c7dd48358c9e1802419c2b705860b144a848318ada0932415c5910219209e11182e0904b06ac4474821893a35ba40ec03d1fa501c60388ee0902709bc51a480d84ee09f44ef47fb803e07623fbc07103bd1fd647189cf13a519063208aba8fe70bf448947f1880e2fd23f7c21b05c51fb62ce88008fd3317c64283fd18ed174617a821304b7096c2e847858c6a067c21b44e58f0a13923f3c50700ed140e281852c8faf143c3eb47e38bae37ea3f0ced11e3e31aa3efc5a718411f7629585230b2d1f6e09881a301a20a82262c4c5096e14b23ebc29303b51f4e2428d868f9f0a8417147cb86fe1a7a382c7051a8d1f2632a82028bf706c40b845f58bea17ea3e3cf1307c91f0e2cb8212847b08f462447c18b260de23decc3d075630fa012c17900491eee20885d28f73174c20a8d7a830327c40c089028a0b) (ReplayFast.packedGroup 6 0xe441e082f9073a0e5c00a800d12d623cc7b4815f0c6d22e610688b9072208341e080f3165d22e61c883c1072e005424a896b11e63da478188e51882183c433c241135a08ea431c74f12911d964318aca8e931d9430788e704821d2472e47658a0a355a3a5c7650e9504a67ed8801020e021409447ed997a32e46528061192d1f7e19d8b188e4b26cc58088908d770e841b383bc8bc336240c8865105e6172413083b30bc1185e02a86368bc309ac263456d90ce3142266c2611eb50a1657284871361005600a82851552094a211c91304ee28b21f7c91304ee25ea142c28508b20054006879d11e6094c0fe80ed07de021472b86bb0fda2b6a1f7c285002a1e74479896b08b200341f784db072e0d9c45c8df10c2e2b6a1f7c459050a00541298fe501d6093410780ed0c4618fc3ce841708760d4c006805106d61f2c78189b1163e108c5fe8c3d16f60fbc61d44239cd22c7c37484230b4e15cc2664423981a31bc63383ef866a35643a04285802a0fbc22c8423001a3f6c04287d1041a094c17c800d101e0a12211c01507de05dc0758fdb08b20834781856d0846098426c80750c2915b61b683a08847196422c820d1fc20be400a83ef02ee03ac7ed800d0ada178459881f50845178673489b10e4a09b461c85e118911c963ef8c428adb122c61c8c43143e31221f7c49511e60e741c88459002a0034129824d1d6208340afc15f01d63c0c407822f158a0754585417592e224dc1648a0a8253205c0ba4015802a04a407943e787de09aa094c1291c9e04a42b68395002a056c0428039092a098439283e71fdd1c966c08725041a0f044a447258476083439280a703f515b60948e4f166604a400a84951a4a0ecc11d80cd041a09ac72e856d1593075426c4a3f85922852436c0111a7505ce15b82ad058a28fa094c01501e604a400a886d00720e5422c8e8502e521b6564812908b225247f0820d00a221b2598c9e300ea1be404e8fd900520cec7334ac9825223cc00a8391092211646c8817392920cdc1ba4129802a382411d4015802a0e5c1b3838d025209841de8b2e825300541c6836709b600344798473165d00565988b3708b2090400a8395166900560068129129225cc1d0833706f6005413090091b1104a60bb8e4f01162b240d98de511e605cc3108129025e205c1f58fa2802b24e444b8a15002a01f41648b98966f0904598839108b22cd64a48dbb066e064c1de862306152cce22c820d1fc22522598c459041a3f84597c24112912cb606484388adb03342b64b2b9a4232da2b6c9ad0ada089a554c0350c6d1f7e37487df03c62cac62b47df8fbe3072545c5091b1637a2459caa911660f2c54541f983f23cea0fbc1f704191bb64f48a0f141a0f144ef460f95b2281a122c5a70c1d090612282410dda2eba120c241047e2f02122cc39189209145d64a618c422982595c5a718a524be282829e8b4b332466185a5198d1d263a48d4c90af215c4978f0b058d28ae06a82268c7328ac63e83f5178106860d086390d3d04ae19c8541077901de095807696531a7c1df8541069d2c9e2b780d9150d2c4658889fc950f20643ffc7ff0d3d10065f78d110802341a47ac8f5025e2a1a592c15d02a60a6a591c0131e012c7e2c08c6709a2318a2b5c56b086121b60d9886c963320641e14b15819a1362588ca11079a225a3d1c1330f451f2e01488190f952c3e233816e899b244c55284cd14592c2e07687d102a92c1e0d98512960b2c144584ab5957a120455a4b05917e120445b4b03954a2a7e4b0848715790a9e1f482a704a12a1e6c688f5097618f2457ca87115e0f2c54f4af9889a238a3eac10f01ea1f54066826894bb0f2c52e4aed911a24441e5891a9033029440c42618c460982276c62309d90ece31083b284330864627415582be05540d147498e92351a562c15501da068c03b87d08807100c58149338b8e180a2b6c56d1aad24be315892e921324245768932854f12146c6409f813e0a9a499cc5d18cd24266458fff18c1027e04f8909081e24ca484c09f121233ca201cac5080610146694ac599ba103c66743f18c422be2153cac5054e33dc1f88d0a9607335c66f840919a111de097847695ff258c240895c95f318a431882c68e933e743a4876a81af035c7e14aed881e0fdc63e421998ee30646388219185d2ba66268ea718251b9e3738af295cb257c44783cb12ad298631486310c6a0b1a499c3f919d5212e503893311d51e8642587a1072211f230bc6171a9928be4ac807d11611e8e057847c87ff1e8c1ff8fc1173d286e327811d0ab1276e06385e4917322e475284ca8fc73a542eb8f9c8fa70b8c12487e28b5f0bd43e9818880db01b42d748cd80263b72462c0cd09451dee3bd88cd11891dee15e877a88e328bc1398a608847108c23848ff803602b406a488593b6221447f826f14352b5619c834308ad2966771855882231914088483190622372466c2bf1199295e14b8ad4929f3b8c73b4831932209cc4be47b590622b6a3cdca591c021ed450946b98d720cca3ccc79b178a1e645e7493d9f0e295a3a5c74b127a231413b894e94b33e6c52c4863833a218a3b2c2c9057a1d92189c31318752b8e19e8505058d299e5728a6715c6240a533c27d04f2299a573cf0308b12b9650989f104fe23aa571c27b12392b860d3888c95bf))))) (q (q (q (ReplayFast.packedGroup 6 0x12bc095832b0a820ef40d0812b0d020d1c2758529012e155c44c8541077a0f040d0812b0d020d1c1a1869f0332064c0ce80a5040e12bc25c84bf09d62b2c1d0812f088611b4203849112ee05bc0b5828f05a20bf41ae8a0682df38d40b74407892e357417184070f6a26244b9463d9c6a094a097c541077a0d0c095845a807704bc1bd839f0c7a0e9401d83d68903009c4d88481160a2a441e58ab28deb1c7420046f3988a0d6c61e43cf8de60f3a317cc3b06c231122cac5950f4d0f2644b83c9140505c60cc819302e10b063e882c0855b0ab43494607917226c415f872487fb0ff45958cc887fb181c65f83fd1965181e69083f919610bde3ad845885e72034409416982d2181a0cfc0cf1a3903a60748d388337067c31a8b0d11ce3b6c1b4843681d301e4424819b073603a20cdc84904122a2c17b8e8f0c5e066c17987cf04990bde17b82f311ca2bda28ec209194626e4366861085073b645048e83096e12cc256845f08ae1d6c28e828307d6377473e442989ae10a20b9c02507d104960b986f50bb6049415982bf13c907e61de81f9077d2a2e31a82831d111ce60cb819b09c9179e09983ea8557146409a82aa8b47153c622455384a60904509418380b6145c32385330566170c2a985a30305154e2e186471cfe1ce43ae85530b4e179a24dc2ed0935075e265853f03ad216e315885b1afd18762b08d668937171424d861c886305a405943f187e210c23e7c5290f9d29be00f801103aa1852388cd4904861c4436d45ed882a17b2532c0371413011c1b48058940b136c74149ef83da1be2305c0b50c15279e2c8875b20160de432a8ec88e67133c27987331aa9221e16389ba90ff244c4f3887f110d279e509827f13dd156632785588893112418249bd9db63e624b8c8e708b2310244ac971112a26f45028a090d26279a09dc2cb0275297612782e494af361c04f46098c120832415c2bb0e6910f621e882a939716342c78094815f0dec1d08e2102560c9c0574989958627ca4bdc3a30e771be47df46b78d6e371a2dbc64d00fe16da366c2091372082465182730e7625ec513451d8b221b32287c2490d6510a62f1851c809710a402540db8332036a0a2ca6f139627220a0c1dd03b2143c4c4413f8282051409f414197a22e5c0a08cd6947328e4635410d8bf217cc29182c68097012c0864a3f98d6302460e806118e528a620f8a570425287e27181c690bf217c12749a39902153c64145438a86268a4ddc4e9069d085e12b821692eb0fa4127483f907e0e8a4a5cf33137625d2396c4cf0a9e1cb4380492f9e42094a493c9b7090e24aa161c519125d0b06530843885770aec16042b98586249c15c898a85870adc161894a90c3219c32d42c190c20b024c7c2431d5526362d58f728f170a2c3c58f2689ab263464684d5191d263626884cf19212606519897b878e28a24bcc1e91711079e0f38c8c9207112448181ab1149036e0ce80db103106960d28ae092071124481493b830e02c249bc5390f510096716802491eb134c18e486192762182470c33708e522e64528a5d14c90f164c68979131e0f144c04863857e379a42cc0650159215e4668f4a8f0b26c42b980268ad729842b58784902b238452844ed8c4213b23eac1af1b6602c23c4c0f51d0a2cb2142c285004d1d26203886704760bd420f461796262b5c07845b1940e28542408a0e880f397412042a58876101a0b9c173054914360548e0c899b0b346f843b18c8a3fe20ebc0a303ad0be616783b083f314340fc40bb838602ea0e0c1c10f11063600682091029058e72b81628137014c04d415f88160632094c27310b103b657f8958802b0be4194815f0c6e0be4076815f0736003400a879d11e604a200ac2f909b603b400a815f099a0e341cd817701d63494194800d041a18542848ac715960ecc79585b1086a239c2f0c26d1881057e17c83290736136c07680150bc207f430b815f1171185e6f485c9158d178617c838d0652005410683c102be218a17cc0ed001a0be4129824d019a1d2417985e111e61f5409486168fab014455f4749841a0be430b80ed04a60934066800d1fb61d243ea85b1105a13623eac0ed002a027c013c02711611d262a284038fbe1f2a17cc01501da1d240fe82f91cae100c07982410c1e1e1c50344039bca393c045861f02be355c3a78973142a281c20182b313d10be600a80ed0e9207f41d086f90faa03cc120860f05f11f5617981b31a4605dc12c810f09b11d2600a820d0e920e541e088630c1e057c01c82408e93083400a80ed0e92183c473815f048208ec7f08f03002203cc2ef8ea513591d265338c408e231cdc25441299fca06cc6f8862102522b6a10cc8f5096636320afc60f0482276411d40ed8432185c0af80150432094c12680cd001a3f94076862300a21f2c211c4231cd2175638885ab0b52323a211cc410eda39a210cc15f03fa00541798397073a003402880550432148c29586511c9e36242ea80f30c1e064450989731596215c42e8c410846217c5454219802a08642ea8a130e6a24e451f89728bab0904359823a843323cc4b582f3073a0e440068de5036612443a48b070c42119c2588d9101ea17543ea84a1019a239c433885d04311d26563839d001a1d2445cc74f05f321744b9415f9172083402a815f092a18da0afc24d04a6) (q (ReplayFast.packedGroup 6 0x1464401407f80fe084a29bc209001a14da29fc3310ddd0f6e0f683db0a7d1efe0088e528ccf07d47b7405b80b6199a3d3c05b1ea91e9602d8e7e8d2f016c34b476980b61da2393c05b0e4d1a6602d86988d2b016c34a479185ba094a3c3c89113360f344d947838b9a3cf2022c0451c6917a62e685e88efb005422f416982ce05a2152c2a50f0d1dee21d876d8b723b6a3b1cf1105cd1d3626c8e9c8e87138460147398eb6272c04b43c7808a010c1e3471d82ce02ca384c02f1ae11c0e03f83788deb207c6ad46ef9cce0832373c04716310656489819512b11ade01483df0d850976771825c8d17220c4894401884a068a1eec40107ba3edc5e04689930e0de2338c36d1db10c0606f812300fa0c02200c3dd08022f041fc8be882df05bc74e8aae8ccb2ef40188c62807f00fc3c84663807e1c22039c03f00e518d601f8b248c5f00fc443460b807e182a1f8c03f07e1043601f810c8c4f00fc4dd4617807e28a2306c03f145517d601f86168bd700fc58742a7807e0a9a0aac03f02a917a601f88c48b2b00fc56e4591807e2ada06ac03f01a9056601f81588a0700fc2814569807e1e920abc03f02ad020e01f80828acb00fc3774563807e1e0a163c03f058d139601f84e486af00fc1ab4547807e17d21f6c03f07d9097601f825c8a8300fc3b144e9807e13a204bc03f012d147601f856889f300fc2b144c7807e131a233c03f08cd12f601f84bc894700fc251449d807e1272242c03f0909129601f84a4883f00fc20f4385807e0e1218cc03f06310a6e01f829a84bf00fc12f44f5807e1f6212cc03f04b1084e01f8212834700fc0d14143807e0544438815b028503b624b839312d9023e0768d19011e2a7215cc411057113ae01f8953003e23fa205c8a914ee29045398693138d02b601f8ea9015a13e212dc62904b50af6204840b178107e673386f903f10ae62078bc0847f0ae44b789ed057a24d20f4cb8d18ae07a4648406d807e01b2119c233047e2eaa25fce790e9a1d7406e86bf10ea093a256c1a7029a1a24345867f0ce224ec08a44718baa1db4620419b83363b0c489419b88e2245201fc6270c6a16d401f819a88df169c5e0419b9db621da01fc03f06da189c31a85b5033500fe58b8af715fa00fc0178aef09c62c842d3836108db134c27a444589a61efa218cb2301e1101e40c83be87f703fc43e43dd8dea1c7420983fb1a1107c6269874283af14cc0f840218042075a197c1990e7103a6074843085eb0bd43ed42af803a0cba0f1c4c903c5013e074804e85330b3c157413182620a62046c509094100e601c808d078f056c07485e886bb0bd4571434b8fa60b9a197c00f0fbd070e0e18b26860b03a441041e389761652059c0e90165073e3bd886e837f1b9c199406d80da07720d6c8cd0bbd05167f78fc6826b2e2460e81e318a5046e02b81bf060a073c084819701f602d405e80b9028a04d40e48209194608140ff89b90d9a06b4197834b1196101c365867f02360d3621d85b886970d341a5887912d50cbe4bd862f13350c167408134839f02d405e80b9028a04d40e481bf0412015c305804d00a608140ff86cd039e0e14237830511960fac427899b0976130425985470ec625ea182ca5b069a108425c887912d620fa0e7c057041206fc0e4813500a601342c8843914b60d3425c88fb107d051678181be826b06fc02b813506923e54716413580ae08247d48ca3009a014c10281ff13723e3436682eb035a0c1436586c70cfe1af409a811b01fa260451341358d4e08247d48ca300b639943be8f1b089e27240a28533144e07340e585891e2a290c34a820f026a073a0e4c1bf00ae0cac2578ed70392117c4de8e2d065d07260df8f0300ae16e421d81bf0b2216d432a863f03920cac2578ed708723a0425984b1041202f405a860b0a3a0e1478380dd045e1fdc14689e710c1072602b81bf0412328c07d810b040a26e436681ad039226f42da85b90c7e10ec6ec432f840a1b3209dc2d7027507262c884ad124906fe1978057040a1b341048ca3137209fc7d482790cb61f040df83c70cc6072407f83dd06ba371c365867f0e7a03842c98267041e086c35b8a4a87bb0cbc02b82050d9a082465189b904fe3ea42c982790cb61f041e386631502099c107821b0d6e290a1e3c05704120f1c10289b8878f082402b83c7065e328c0e480ff05f606b413c827f0d9a196c7d481bf0f822a040ff899b0d460ec410d86cb0d8e19fc35f873d01ba206c4a043c780ae08246518205137206b402b82090392328c222808903620cbc07f82fb04f209fc366865b1f5215943e0835d07ba0ec436586c70d9219fc35f87470e7a037471f820910360afc32283c714a22acc0ff8f5e878f206c04481b1078e145c52285eb009a014c23f882287bb0f741e389a487bb08244d9432f8412015c65181c9040a26e423681ad088a372433f86cb07ba082402b8ca3039208144dc846d035a11146e4867f0d9619ec38180ff15261834197446d80ae082410289b9194606b40e481bf1b9219fc365840787ba29f20e4c1c914f106fe65181bf088a07221aec665152d0d1e01b836d00b1068649389a882df04bc2a083bd15aa16e2097c541077a0d1c340812b025e2264257832b074504be2a083bd07820684340869f032613ac25c84af025e14b4568820c825f) (ReplayFast.packedGroup 6 0x10f616a8834865f214c2ee418f831e0cba157c01b055d078e25981e28863261c3b343cf86b60f3a1f6cab10be90c5626986908077124401d4217887a084a039c43b0a8501be037807282a71054388410d8a56043207cc23110cd023601a8a050e3a054c810843106d60c5412480f101962c4c006845912a218a43188599042e06dc331808d05420b8c2fe80f90aca18242ef4217956209240fe82d9060e17d41de837b0722023c6218c8b190e169c10b4315956209242d0875b1dc60c541f681fd05b20c1c2fa84b707790fb607880cb036e198c04682a10ee60b8a0a9c2490e3a0034502803501d618d40b58e350052054c22a86a307da01bc1d041538c6a38d4006803501d600a40ae816b02a60b5c124871d054628141d0806f034603ec21d84591a9a10b43d7c26d07fa1dee48987af14bd1dce006825c84cb086c132459b8b36090239ac2e705c60a3c12744a386120b6c7f283ad094608b42aa84b31eb51bde11b8243175508d65e08c37046a08f22d1c5a3188d1bbe3e4892e878f090c5df415b80661f3c6f183c702b509ee535894311da09ec49046e7864e0dba31bca8f1881163e2c787b880ff193403f44b786f60e440478c43042f322c6038c3118c2085c63c434d96f22e3411b8b7a805b0e841d18083092d00ae42985dd00560e2c771802d0d0229941de402d8c6e214c2ee834d10663b8c73b836d00d900ae31b88530bba0d34419836d00563b8c3ad8fe3005a0e9473b84b706f601b225bce83096e0db4047806d0dde006c37346ef8f962134591402d970e00b45dd463790a617741a68a05106517de15d82e7009d17c61b48e9c8bbb2dfc0168bb083171a9c35f818a8aa70b2c491437784121f6200cc5931015003e00c800f06ee02e4773829a8a4b028408380531e06202c1bf8b288a0319243238992895f252c4d544078cea1ac218bc3bd080e03342b841c98482094c588406d823639f2027c04f00da0da41b68c4f06a6314c1c68c390dee14042d581f90b722a52027c1c916fa12bc036804f071e3154629803706d2015c1a9815b0dee21dc2a7877282b714646c9806902a2056c05d8029062e07cc12c41c998aa01e4629852500da0da41a984cf0a9e0724422857d108616ac27084f10e521a6c5ff81a9038a27bc626452580da0db462744af80da0db404444a586da16e2233c9070a590726036836d03910a0e57280e115d907262dc8f45189d03261be8472811316e439a855280db00dc7e98d33095e12c40448baf019207241418e9d017202f410281ff108a3c0c129857d00da239477485b88393119c06480371fa602e442281f90391119e0648089175e00dc141c0bd017201342898253119d032601b8fd318aa0324532828307163b8c04482530482314c62586f7077a0d6c4fc428381122ebc120825301921d6c01b8fd30ec2315c62885dd0826282a064cc5701122ebc1298c53131e30e2044c0370112026e31b80f28113026c0448038813700dc69984b1095e3f4c28c8283009a06c40ff88030dde0e2c252819d0192119c014809b040a076c3bd868302363a6434f8ee91dc631044f9848a894b0a0c28c8803036212940e4428385061dec6274283806e2c8c141445b82f6116a28fcbaf187208d4612434f98a625e464641b586c6284a041c34f0a3e14ac29185f10bfa14642fb81b50a6a1f741cb809708ae0204083862706aa020c0fe83db1d6a1e6a041c5fd0a3206d43ee8529010608345318d888a3f3c0c0dac39d0a52020c2fe81b5069e07f4427877b0f0e3b644c4434f8bfa14a42958523010614642fb8777002906d62958523012e17f428c892d04d9020e02b851f0b72148c29580970bfa06d428c80830b2e09b2041c39700ae17f40da80970bee17c4041879b11ca0d5408384e91e060d3a0e6c1cd1215025e04b85fd0a3217dc291852b0eee149400a80570a4b17dc29185fd0a3214ac3bb89bc8a3f17dc3d640979122147c29285fd0a3217c404b8a6110de1162448cc410a3e14942fe85190be2025c530886f11cd0d7e620835f06ca32d2443c8cf01e62eb2441cf33178121f60a9815d03451cb62ee84ff0e5921de37b8ae8909b06c4411482b8482094c4158a12907f1ea453085d090431654242884c8ed3009c2268e688d5f23346a086148b3b1abc3b4459b851608f21d9c57917810736410883f118d007600e81cd041200341bc886f0ce9073600e81cd0f820de42c683b31ca2166c16e8adb1b02390c1108ac88b37007472787c103010ece02b81cd88c600760e68495003a022c04280890766261c045808510150ece00687dd101500760e683b30c6216742cd88770fba00740068057069e21e6198811a90ef0ecc24a8986876707341d9849510ee09ac0c887be90ef073424a826b101600d475743b3892a0b747ed83b3020e0f640428d2504d521d62aa811c839b393c136418b824207340c5486f8a3e149449648638a2e218a430c3e91e0605e212ec52b0a460972427c77d0caa1eb2424c1fd0df120fe07080e511d1208607080e312690fe61fc8b0890372eec1218c8a902725bc500851713fd00e676c80451c6a010c01c47f79772105464247df841200343e547db84120034170825b1d911f6676c803311323b9c1bb829a8a3b205c28e456b8ad6132a1e4c3c913f91f4e2be81e50f9f01a471d46ef9ce6))) (q (q (ReplayFast.packedGroup 6 0x30c2230c24f184630dc5d5898f0b7208d44fd8361140a309a1fcc6bd12d623cc2628c3707f2309c1cb8c3108c22eac12782350826281a230c39718620e3426d8c3708c210145028c2e88c330ac6188057184630dc2d386bd0e2230b43608461012e2a821fccc3718460d4c26886bd11e60fe45bc802f06421b8636b865f0d9309145fd43f980ae0d4c61b84d11846169c1ca839d185630c420788f50daa1b6c37087370d921c5461683f915f608ec6f18c0e8e2b0e546118c370b4e1af4388c0571b1a1f2c1fd88b28d9330c461b84d11846169c5d5824f046a263c1fc83fb0eb61f1c61646bd8d7a2814104800d0a4e14846118aad040e16e413646bd8d7a2de46118c27088a0d8436b865f0a92129c2d38c368d7b0e6c6138361073a30c435e854903e22fea35ec40f186d1896312871480c331ac60e806118111a9643c811b04da1a041bf890507b118e631c8a188a8f151c0ac8496857b0af43fb8c5e8d1703cc5d6819584f20652338c44308ba31022dfc24f13ea1fec3c54447888e247a280c64b0a0226522d9c7b1181512d606785b31b0d05fe102817e82b702e40ad429785821162149c29705260932224c057002905ce0b983dc81b7036c3ff43f58ce238ea15ec2bd1762103463343b38afa16ac1a7435998660d64614437d8dc63e221b9c4b5188d0cee129824f05963a52185cc41175a0fd42068cc08603038c1d942bf95b2286215bc2fd02fd08de6178237190909e67bd80e101c624e2128ca3d1d1627ca0f5c4c106fa238206fce6912922b9457680df0ebd075652b809f019e0a92098c2d31069025e0bf809711622a8c1e58fe71511025e0bf81eb012e04c455385cd05a61d8404187c2826325644588aa3135220a41e58a9d104a2a2204bc1eb02fe297c04b8aa702620afc4d4409785a2007432685cd012d04c60bf88b114be06bc5518db503d60dcc01388b1001a26a436386a70d961af416881af0262072c0fc8d75066e0cec4e68a9b03aa21c4128820f043628b43458e2682630b446c08fdd02622a9c2df862b0806218c23f8fda83d705fc106802703d60dcc055854503f60754081c10309b107ae1b981eb15363f8401341eb922628b4551817f14be192c503827908921b2c35e8e27041e2a8c52f864b116209e422486c90d4a03dc1e08ac106f6072c54e89a9056e0c044ac8e43154e145c0f5430184f20c020bfc711108625643e488b1154620cc5538655135220a454e80f7079a0dec53a883d14960b2c185817f0322034a41ec9a9059204842e1883c90671f2400688328f93210c50380f312b2244c06f8bad04de1f24516484391622a8c4d4865503fa19841d689cd0546292c34980f7153a1d6c6ee483d916238644d4483385b21c0c3b348259b7e0832411c2cf1b110f5e19b837b07ad201e2f785d290032c4c72547df9f6224aa3dfc08f18fd02b63df80ac8f9f287444c47cb866e08f23d2c4e308d9189e02386268f1b152c6c24773834a20923b3c64d15d51d7e13e8bac8e8f0f7450347278906283a37bc6570edd1ba61db8f6a8d3b09f462040818caa020207ec0b90f9d016e07e805a8d07121c03e8f2c87c3297c489827f154901665918ed9001a01644008819008e0f8233dc66108bd18d61a9869c8bcf0d4c03644bf9cce01b21fec75f1c690cc61a9820900da0cc4771835308be0d520a5cb231c6a18d40a540f581ea21521c2c1a3070a179a1fdc4550b710fbe47383bf90fe3102182c519126509a64738c4083570814472411585a21a0a04bc601012e180a046c23d1cce07e439c800d06de3a641bd839100a2015426c826901ba005c05d80cb041a38cc182875b1dc60a841e18193077e023408b836f087616d42ba8585022a2b3c4848a06822b2c144848913139a2a9c1fd8aa3132e06ac29981150cf61e94525430586de38cc06e843b0a2a0054151808d060a16c44eb83ef04fa2ad455243ef87fa04645538f2315490c1656781b5188509a639c823d00aa01441c8837b072a399c006851504d20f0c0c98823041a0efc18486e906de023c22c80b7060a237c3cc85d31f3a093c11a8eab19150c16151891307de310c5038959154a0b2c0d28aa70c820c1425f889c8dd31e3404785950ba626a45178b8687df256406f8bba877f0c2c32a801484d308f474c84d900aa01441c883951cce07e40068727077209a41b1c307041909a641188071e12297211ec739077e0ef405287271dc60dbc02a84d9047a0fbc1de8ee306de18ac286800d06c609a21f7c08d1b5d0d8e46a896c84d30dbc1de8ee30c620efc0ce826906c608d2134c3bd1dc60dbc31883bf033a09a41b1cf9d1f4a1162182c9130dd20fbc13b807d127d09a61de8631077e06740fc835304d2093c509836315bd08f615183bd0c5618c41df819d0326066473381f907ae0e841828459087202dc7ce82a1049e08d444a8a1306c61e6211ac23d0dee08d239cc00d09b60e341df83bd08e6029431886230652003428680291cf607e41a985b511ce116441e47279dc60052388c1fd139905f66e3817d1b851a8e06c824a8d2f1d4434b451d801a1472348c44d1399198e133821f0f75182627084e31939086610c84768bfb1d1c39345f58c661bfc24c45dd86fe0e8a2ccc3610e2d1596329873914b1150e08383d8811b015c04644b78a761f7a12dc61f04b5) (ReplayFast.packedGroup 6 0x81c04a85570aaa14842938209001a132c20f824d00aa2104100836b01ce0b8c1ae850506a20a82073c0db0aae1554290852704120034265841f155a0254126824f090a1de4103816b013e09b46208c450e1a2a9204ac5210a4e082400687790aae155429480db040e0154073841f012a1ea4092813f0b2e2b2c40587bb032e06440ce836b02e221b44154171810a17aa09fc5270a52148406d85550aae081c104800d0ef2039c20f80950f5204940bc88e5135a1d2430c8a06824b0b8414784e91449039e06d805500a214842938209001a1de42ab85550a52081c55688e5024a0dbc09f84cb01ce0b8441f845881cf0aac073413f8aaa049442880db06de14842938209001a1de422c41258a42149c104800d0ef2081c55688e501b615541a9854906d6310409284df0f5238c461d83151889049602a80510a42149c104800d0aae155429482070402132c07382ab06ba0d443ed40e785c2049461c40df8c26074206dc4a506da039c1cd83970a520e342908209001a037c6de804f01b6081c79a8dc51a4a08642e78cd481b70e346de8253048205dc06d81750ed60afa073c38d041200f206fc329073614a41c685210a4e08242aa8557040e0db41b4800d10420fc44738c4104da165c3b28617155900f61b6802709b600dc290800d0b720e6c1b485550aae081c100803d04da310447389370ad500f63b287d70a69009e7e2801589b600547518738802b00543118631072e0e6c1c6803d0e4a0da41b685b51cd22bb43b48c41003a09fc13e80df1172252458981fd05b2262200ac027007a148c00684db125a00541b683290a46136c2f985f9021a14d44738c41003a143c12d82d904d9009e01e838d01ce1a7c3928027031a148c1cb839b001a136c1b4836d08ce037c3c8817281bf2b94734802715da0a0c06f8769175a2f945b88bdf027e09fc03e83ab05b2228a073c18d007a0e5c1c681991b563e741b4836d077a0f74013403d815200f43c340a992d6136c2968f5b071a003405481eb0be20ef2054c725007b0e3426d8f93072e039c6e2839b158e14b47ad800d03421a7c1c380a902e221c401e89d904b5068628a802713621204645856d0f0a15e41518e6912923fb416889031172379c3a2823881cf0e5c26d8f931eb60e34073808f1c420a12073c4db071a23cc56383970736039c0d08f5b191600dc7e981c1004e1f2c35d85b911ce31fa0e0c39b072e136c7ad838d1fa6070435d81c307b907063c284a51cd10686006803d019a2a1c01389b115ca143c243856c81cf0e5c26d8ac711e63e4c1c6800d035608cc01e81a101ce0d9c25a85b908ea023c6458c7f18f216a41f98aa481cf06ac1cb81c10466096c0d0824d04f6159407382971916081c1a5808e852f169c103834b011e321a073caa5153e136c290800d072e00f45028c7f1626039c16088e684f70e5c0e08739004e26c4572848719161e147348a050b7106861cb81c104660e6c1c6827b06d228141a985b918821fb458181a10f3e31242028a2e84f7136c0d581c104660034563856506d2142426d803d1626039c160897084b706ac27b82330382003401e80ad09b6096c1b3838d062e2524290856504bb043c14b425b846606ac2dc84f703820e5c056838d04ba25243e587c5188203cc00e825a84bb0e340d585b909ee0e5c056852904b7284c079860f08ee31042d88964846720740d541c18356015c40e41ab81b6093c05684db0a4606ac5098811125906ae1c681ab01b606340e085a1015a093c294820513d6136c32d8f8f0d0208cc2778a0504f63102119c8090f3615c43388421188106ae06d838d03820634294824f015a136c32d81ab1889070606d818d0a5208ca0c6c18d071a015c12780ad12920da411e418d8a52036e06d855704ba0db4028824f015a036c2dc8a1306d200dc2a4818d09b6155410385f7102e070425c87a90f72165c4b485e083830db42a4818d09b6096c02782e10fb617440e083970ace1d1a12dc2a3024a096c14e425d81b60e34104824f015a0f245328aae81b70e3412780ad09b6131447980db04ba28ec32d425d81b608ce127823281b70e5c26d88f31f2613141c6824f015a015c19489490f961f1c06d42398b86293a119cb11015b08d4502881d06d208c427b80ad103a0e3402b800d0b7200f426d83170845054e28f8233175a08e461140ad815a082453240ad847608d41cb823109ee08241c6839b0a5200f400684db062e054c0ae82010159054e118882e819f30cc61186bd06c2148c29580cf184e0e3412e800d02a624b461b83f90976169c2fc85f31cd213a4239425d819e309c1b0838d0a561af46118057186e169c0d582051f521f0436641ab8d0218c43ba8ee304ce06aa0a9c0cf184e0e6c5bc8361071a14ac29186bd1846003412e8c3707f2169c73489b50782083416d88f0819f033c1b085db184630dc2d381531756007405940cf89a60d840418c310a56148c2ed8c2316f2104c2fc85f3186e169c20781530a7a2eac36d86d7003a1cdc32f84a90af608c42ad8561185a033c1ac867d09950d6627483590d91104e1b0852b0a46308c1fcc519186e093411d892d1d550d8620983f9184630dc40e8c2706c210541ce8b790dc2111220ac3f9082620746138361186e30c42078a7488270fe461b8bab08c210542098c27072e)) (q (ReplayFast.packedGroup 6 0x21e447c83790eb607fc08d86810df20dfc0508a23017a0814026805304121e4c4b584c51d3a1f3427a82f505c6023c4948c5081f73b8c05ac057137a081405a8057127a0cc408d826d120a149205ac0fb040a02d453380b5040a046c026803700ae1a94318852481f7081413680b5840a02d4622805706ca3e6205ac0b5017203ea05ac057127a02d405e80b903fe045412c883b13161f340ab8d991881055e502857d151a068208ac0b5017a09640ff80dd00ae082454181151882184450287ab11ae15f40d08a8d0f99045602b81150baa243a08ac0571eed03ee0268057127a0454104815702c226743f2898b133e1404401805711ae182c07d85d51bb505860b081b103fe013c02b893d041202d47df84e501f60cac25881db13ea0b542cd8813140227fc47489ed1426190c4778dda82c300dc0d5839702c217ea0abc057127a0454027815703fe059a0d0c73b0749059e5d680371fa60cac0e68fbf049e12c4793415780ae24f43ef8bac822b013405e82a30a3200dc02b85131976251411f88050b9a27d414f406381721f3a019c049004d003e00780330342018c1038a6680c704bc00781a11882239c08a80330c1e3d1402482090cea018c02a8a650f12009411a400f840e003c0978033009219d41b5836d06a615240ab83a90a7640b473383c303f2029402a880b11ca25ec0f28c3d1876059c5d6803103821bfc36a89e11931055e019856514ce159422c812f001e0db4031c049041208040e1897b1e4a04140ab816303c9003e024894f040e04bc0248675103e073c031825f092a1814007845880c700cc1048ae712061fac21d8062839f00cc3f580490a7615642578c48822b012401140338066159443481151e8a063a08ac43b027e21a410489030066159422c8f030916018e4c889b5135226dc03186cb0ea2045209fc049027d04562b9827512f900ce43480330aca04540b9cf0304d900ce097817318820db401980eb038704bc024820109b202144bd4033825e0454781817318820db41b580490cea070a007c36d041200340248f6b074e01ac019800f0d6e0e220e1c86904a6093c15182d11d2a10e430c80fb0ef505ce08a8f030aca21a41368201025e014421d81150092008c104817310b204bc02a8051022a08240068049010a19d426c88710fa221ec0ab86a282e708040248fbf0afa1be40b9816b074905ce10080491f7e0454781817283832a6438f41158aca11644738869188209b408a80490cea099c2f781c1154a080412882490c7107062b2845908e106b66208fbf135d06660cc81da83370a940cd419984be0b8a0a0c0491f7d04be0cc8edb0332081c0a0812f031f1ecc62041418412050401c8199009220dc1048141007201140cc8201040e3b6402481d908be31044f9814b04ca09b20a0c1990412081c76c804902821f640c7893d04da3c0c0d6845d08861ecc7dd8a7109723a741aa41ad8412081c0cc818f04da3b6402480370cea202a0c7c1991f3206b410481410fb206641008ed900921b8c7328fbf03b21be40c7855305363bc41d141ad841205043ec81990402081c76c8049035a07047328fbf0b3607620e0c199040e3e640d6c23111ca3c0c22e844302a71ad45dc4141848205041048ed91646066412982070092299c33889731e06079411584c114e105060cc82070496054c533820904023b6402489730fa605040f241998332068602484068333115c329900a831b012440f417785463cd415d81cf1e2e1d2c4bf417580921dba0b9c5bf04a505c6006878f1b8a28720b7c6230a6e16d4193893c827f0b7450d407b803e06b200ac0570029012603d8049025e04fc097876c809301243f08527065504fe2dc8c41040e24f2097c56508bd03e627084e319350126024836b0aae1eb204ac36b0426109c3134089803a09a2024c07b012a082404485b900923a740238757097605bc1c8844303aa18f43a78a06809316e40448555071a0124097875681130254103820920523c0c0238089096603e431e837c8113011c1048e35011104964c4848a811314a404a820720520cac781825301122684472835e81cf042c0f78d46812b01ec04a40db843a209c71940959f8a155c4688207008e082400685270a4218bc04a807b0a52082400680db05c61cd40db82951db20c6206dc565012a18ac30f807b01b6039c092816b08be13e417e83e0824b1594315861f08be13e404f83e081cf14a403d80db06ee159431485d709220b841d0837b04da0d2433140db8aca26f204ac07b04122c8a03dc5210a520824006835301b6155c1008207012a039c25d84df024a13a41a0833d10b601541b5813f00f603c410e826c81e300a40b880f10e6905c6168882d0bb101ee104854918821fd43ca8447135e240404886450faa01ec1898c44827f0494073836b00aa155c274885b067a025410382010a42149c104800d027e0e441ce88e7049a3104432876510ba122a09fc12501ce0dac02a855709d2216c19e8341012a081c2aa85210a520824006825301360a9c473824d10e218ec620826d04361dfa092c0e701b615543d4858f1449039e04a80db040e08042ab85550a4214a42938209001a132c3bc841f090a093c12682a3155a014402a884101ce0dbc21d812502d6116425e80fb0f5d0496171850510020a82073c52900a2) (ReplayFast.packedGroup 6 0x1641a0811705ca16e404a8bf704560a3c78184431b0e108404e87be822f010c1a08059009201c404a82a70946045c10640958092010c02c814b068d016602c805702c23104024807112d616e44798341012a3a74781892f04d9025602b85b900661f842388a7e80b3015c0b08c41009216e40368043006a0d0412583b700b20cac04a804704da0d8c662813b04710586024828300ae16e47bb40959cce011c1db4071808617cc2fc85230a5601241a0807106c6083441182d90296025416384c707e5025603880950086012410682d902960d8c04188230826015c151803307420a941bd83b50fc20852038c0430682092c038814f8092045e560806c80e317cc2fc85230a5612840388e4b03ea2bc40fe810d058e0b540db835680870124021820d012a399c02383b703910256024806c8087010c2918057049607f40ee8e4f1daa14ac02480811db621741f84043808601240e44043809223cc02b8045006a0d1412583b70086011c2dc84750c62188c3158a6d0fe209ac6f28d5715b63e2202bc057009225ac22f8095022e1eb204ac095072211ca04ac45f00ae2814024814f1dc61d6c1d58413029625ac02982e7041a3abc23781611d3a02540c081ac875701240e48477076d053e22f834100ae012423b83b7075625ac47986ef041a11bc76b814f158111de22f8ee30092010c0238475878601b2239c46f07823b5a237c049097d10861c88efa87e701241278347846a0d221a2cab1076d0ce62d2898d1a2e16a468742bb847e09fc19242a78ce607f450b42738382074413981cc842b0fcc4cc41ad8b72115432a8ee3175a025c77284210a7e01b2092c36b1ccd00a619f82bb0eb200a202fc46f1759008e092804900461bdc29d855900be40b40d6836f001e0ce410a8c4105420abc2ee82a6855f003c0248fbb0dca27ca153c48b0fd608743a642a1a02e3b5210ac049205a049401188e6835b049402480230dee19d429d8559205a00dc00783690bee0cf418981f9003e06b42a1884709150496024902d024a085422c833707262aba10ac215024a0d9c1c58aae842b003c024853b0ab2347a092c0490a760abc02a836b068e003c19e8313074d017e15081750cae1884024902d0a760abc10a805f11ce00d425b8201001e007c0668c41114e2b4c092421582ea1884024902d0a760abc22c8215066e3a6400b42a182ea195c327861f009214ec1578035054e003c10082e705c62b4c12482a10df207e41b483a2855b00bc5c540bd91c6246415688fc8097012c05e4033809600ca013c04b004d02a602580a88507012c1a2407b809601ea01ec04b007905c6025817084bb012c141400d801a0972078c00d01e10fd602583f488cf00343b242b780960ada02cc04b00b11146025845081030034040446180961dca04bc04b012d117602587ca88b70034374444780963bc221cc04b0c69052e025814a847b012c11e4385801a0e121fec04b07f90d8e0258362811b012c046443180962222217c04b0a39109e025860680ff003403f40c9801a03220e4c04b0391108e0258f24883f012c3b4441580961aba01cc04b0071104e02587d8881f012c42c43c980960f22022c04b0089102e0258a2e880f0034381440380961df21fcc00d12190fce025840a87e3012c3c343ed809613aa076c00d01d90f860068870828700340a143bd809612021a3c04b068d0ede0258e348757012c31e43a580963e0201dc00d00750e1e0258a6486fb003449640af801a02ba086c00d02190de600685b686ef0034218436180961e121afc04b1205069602581a486bb012c45c41f7809607da1acc00d0f1d0d56006840286a300344b6434b801a1b0a1a4c04b16210d060258b22867b003458c4331801a1e8a195c00d10310c960258aec8633012c4574317801a2982189c04b11990bd60258a1c85df012c4d842e180962522163c00d0a690b060258ae4857f003446142bb801a21ea155c00d058d0a9e0068840853b00343ee429b801a1ab214bc00d0eed0a56006854080cf012c03341178096045a142c04b0e49005e006801684f700341db4133801a04ca13ac00d101d09a60258fe684cb012c33b425b801a3d1a12cc04b1dcd092e0258ed8847f012c7344239801a0c62119c00d0b8d086600687d0841b012c10641b7809606da109c04b112d00a600680288413012c44f4205801a132a0ffc04b112507be02588ac83d7012c45e41e5809622aa0edc04b1169076602588ba83a3012c44d41cf809622c20e6c04b1119070e025888e8383012c45241b1809622fa0d5c04b116d0036025800c829f053c1e041a19e0615a41f484c1096613245564167809600d41f641619e06116a0abc5170169046e12b8041143d039e0978565001e04541048399009213742ac853714f614e4327817510ae0d4c1c985db0a92046c7b480e7040e09b45d68c410c6e2a9461d88ef0062328436c411b88b229ec1a98393040e0dac781826d15bd045602486f481f7117c19240bd810a06dc24e40b9809219d205ac12f14f9028662d86f91829016e177805a80af3fcc22f405386121eb2026c54f0b31012e05c80b5040a015c08d80a1017a07fc07d887914461a0447c837f0df214943ad85b906f2013402987cd009614642a3842f074d014e12c80d5046a093c764884512e5013605a805701f6)))) (q (q (ReplayFast.packedGroup 6 0x1240068e67041a00ce328900b002600cc01085230a560c5c041800d0032012422a83371fc2083422e83d700e2112472780b70ac60c1c04e860d07f2035c2004021801a01240218015866e0232009c013002a0222009c015009223cc0108015002601241f2804300ae11647f6817f092e00f4059807a807b094c2e9838d007901ee021801500ae1164024801300423fb424b8b13140a0dac04685de80af010c00983e5002a012405485b9004200540098057092e027c016405780920b5c224402d8b72023c19c8aa4804301241068043002a0124479801300420f942dc8a05024a00b451a8126805b004c02480210b72049400a8ee300ae07ec52481cb00a228143ad815b005a0e8407583e108fe055453782170c7e109c1af8049002a004c14282ef06ba04e41d84057804216e40928055140a10ec00a8013033a1e040bd805704ea125c03d405786be005402480130a2a094c15182ef06ba0c941de8745025228c2010c04300ae012400a896b11e6196401084d9043a0352010c057009200544b588f3015e008206ac59f0a0602be26d84591ed1015e024801512d623cc32c80ab0a8a399c34f837f04d22b04149874d043a164200ac52b002a148c02b409d80920ee41dd823c802b027400a801905b20b4c0248268813b012420380998892010a00ac0150092148c295837d089201b200ac00d00920a8c16c82dd080e3dd404c89b306ba012400a804912be2a4c0ec807d0126372a04cc00d05b201241ae82a3001a101c04e82d300260bac3258db50d9e1b1c34686bf013214c41e5820903d606ac0ed85c50b15026600682dd05a60a8c4ab8a4703de2a44090807d1ac2051c1078098813b0124142401b8092009c151800d102a01f4090814701ba093c10788071ac20c6200ac6491571004e0098043002a006c044809d0706093458a8252813b01244798f130eb6112200dc5cb00921f0c22440158086004c00a801b06d6004c02180150036010c024808d001a004c479805500a20bdc712834b09b2027406c40a5902a082200dc01b06de0064024896b01aa18ac2eb82e904d2288c05782d7014a3b5206ac04912d60ba402a805106f60d6200dc04911e60e3426d8f931e25005602180490b96148c29585f906fa006c16c820d1b7e035406d84e9002a3da206dc36f071a00dc02881330de1036626c805500a2087414d834a81ab148c295805786fa116200dc4590031004e247804911e6006c0098d8d07d2093c044401f89b2010a00dc0570032007c247804911e6361c00d4057891e01244798d870722116422b875b08fa04dc26c401f8922392200dc01307220624247804911e612441cb824f04a608bc15182e30612015c00f82b70035007e10184588037217c5524013891e0e4400d801306a20624044801f0c520f643da82a30eb60e5c473845900ae1fa4552409d84423634127405780921904248839d08fe027402b891b1226073448b88fd119215cc2c383cb0f4e24442998dbf11c5015e04e88d30b42116462080490c82118413f8057128e08245258573130a01f45d34057809214541768e790b861d7402b895b129a257c2c381fd0d2a14cc49840578a2a374446d8056813b234c2d08459188201244b18abb0362247c52a8aa7034a09fc09080e114d205240fe8685136e27543538e288113010c00c800d00920dac046403388be0062006c04900da003402488f3011200cc00c809d08aa0bbc09383250602363408784d9019a08ec6d78908813b01240938049001a11241518089003210ec28a82ef064a08fc071827d1e460462044c04905c1003602482e1009201b4044852b046a006406a8523013a0064024806d052e0154742800c81ab01241b5806c813b01242fc80d481130124036809d011203563268448811302740418088813b020c29585230bf201240198019052e08fc192827d013a02b63cc8126813b0a8c21d80dd012a046404e867f06ba3e3436582fe813b208c0fe83ec812b0c1c0ae81b68113090413085e90c05006600c808900860274056809506dd027611b8c40812b16e40248471150a08fa044c5b908e2284a02bc40b1351006600c8057045612cc26084bb009202247d982948113006402b822b044e05e402488f301061724472820d0086112414582d501e62b0402c40718106172202cc0490616049a02bc3410b72033400c81790092015c10688e518820c2c47381cf1dda3f8407b40578032012422480cd02f20c1c06a81fd084606144738c4102a606d200cc0490086015c0fe807101123c0c04a8013003e088c06c80cd0032202c3108449060e239c1f68c41011a0da417e80590fe50256021804900ae01c4781809509b6186c2248055094603bc07a8d870fe601644b840958092015c038822d01122b1c10580f300e2010c02b8049011208b404a817b08922fdc1358621158e082c29685071eb63e4c78188e710c216bc620842107ba023c40d8a06812b0124563896b032e098c16183090a050226295852311160644068870e80e3015c02488f30ade0de40418e4f1a8e239c0798c4107ba244c02ccaa504fa281a02bc04300923c0c10685b90892015c04488f3054e036c02c84db06523d6c30a405980b205ac4738855077d01660ea83ee80af0b7c17382250b9a14ac291829d0bf20f4410240438092015c021807111e6) (q (ReplayFast.packedGroup 6 0x12600489d08087002455c403380122aea011c1f91491007e1e38c90803b08c400cc03f0b71003e14881a28013081c00e8019031a02e400786b1003e00242fb826d02ee099c3f7804e803f080400c812f003a003c00f81b701721ac4011804902ce00cc7a288e7013225ea019c6b1055e063a00fc12f001e06dc0288055004600640c6804904023b541898067081e01ac24e839f01da10b400f401d825e008c00c818d0092080400e800f00aa01441b68ed5062606dc033840f00ee012c0768425003f06841ab401d825e0d4c0248201013e15241b6836b003a007c27087fd18ca300439981a90141007e62c809f0a921ff42718c02803b04bc1b58b81009204bc1b6886b06a6027c2a48ebd025e003c0db836d00460d4c39786dd009221ac007820102ce0cbc1908b7e803302e40248201013e1524073864f08d2097c0ba8019016a0d6c00e88d10c663dbc538801f008604741e4886d13ba3bca00ec64f00fd00662348ee3031a00cc00e80190c9e05d40738049091e027452480090745027624a80e70282221a00ec019017211a40738049040204fc43a8043022a0a8c0cc847f1f7e26d4495899113520aa446e4019817211a4327825f01ce012400e826d14ce3de433381150512028c04e8019043e2c4c12740a386520c9c1c58466813f04bc1a980b9031a081c622800f0aca09b41338a67043e086c04f846902de027204fc17705c6314a04ec04908d2137429b40998f2e05ca047c08500da03ac26c408d816602141f0408b801230ea044c31704b50026044808b001217546204009811200246208c3f188a0d9456687290d3600342d18c4506ca02d41b48c3d011a13fc60884fb00ea07740f681c517f90236622800d0a360e3c7df8bfd0df61be2004cc41001a13f42d18c45099e0d94046836506e21ef461e84e1079e13c4375872906221974004830e811b0da405a408b988a153c1b680b5070e1bca044c00d188d021e2a280ab03f60f041348075020501fe0ba8438807f118c01f84550876159403f89a90c9a003403d82d90aca0a244d982dd12560b4c15187c10d1211fc1e2864b11ba20c477e407f80f600fc16982dd05b2003403f80970d1211fc0ec807b054607040e181cd041236dc0708f4e80ff025c03d803f05b20d7c16982dd08aa0034151864d0d1211fc03f894712b625344af8db50d9e0a24362872312b901fe03e800d007e1a2423f807b05b210ec151820d00fe037409284ad064901fe03d864d0b6a16343e082dd05a621cc12783131d2a0db41ff403f887601ec01f82db040e05fc4b9821300fe24e4151807d032a12b4475407f801a193423f85ff0b961c9c49c403f8f8200fc0c0868a807f115421d864d007e00343e0807f0d11020e13482e080ff11fc24986ed140d01ee006876680ef0e9c18982f508b501c6103817e80b3003437e405780e20be2021c049026100462588010807f00343c1403d801a05a2019c0491ab500b6006900c8053033c61a4027801a2282010c04708a1007e024843c8037003416d86511ac50066024850a802b0ad410840138562062a008c4c10191003600c80130092010c00a804300220064009804908aa112400d800d0a2a08fc09382ef05820c9432086d311b60d7416580a48023010c009801f033a006c0248011072a0e6c1ce80b31b760a9409340118026007c08284d9003201244798013003e042c0848105032e006c00680111626008425884db0b721124216892f01e20614210819b00b100860ce819700922b1c3f3852c803f006c0109021002610d4314801b0086008458980b3003e0cdc00c836909b2032c3d040218086004c00f8019009223cc00d800d0042351c21a862906d20a3417e842108f200b2010c013001a0084781833a8043007c0218369002610ac19f833700320124479801b041a06dc02a838503ee028c3c0841500520f7c2ef401f803201240218013003600344fb84331c5a10dc318844920420cec3b1820d05c629bc26c401b801a012400d82d10132004c1fd804280370034024801b041a0b5c6f2861f0c423fb40d9801911e6004c00f8395073a022c0428171144208641f584030869007e00c804911e6003400d820d1fda0b5c6f286210366004c201801f144234942618f04803f0034024801b041a0b5c00c88f31fda12440248449001a004c56d80fb0499006e0fe8019001a004c00d8f03009223cc56d401b80260124781801b003223cc006816502d6007c0f9803f049d007e00d8391073a004c010819d020a01dc00f4021803605ac1c883c100263c0c0ac80a70146010c1fd8397001a0a6c13680490c32049a00dc01b00260fec7f08019001a012428a844905460b5c1af8f03047e0d74177832504da0d84088841f01bd006e00c814f00922b1c26d81448033006400985cd001a3c0c2f987b48033012400c864d0bf2026200cc5230a56004c15580830c06006400682dd1eea0b4c1518049041a151429583db0a46004c781808306fa008412481e3047e049c1ae82c1050a3e3418186cf0d8e1a3435f801b086206ac2418c42804301240138049010602b4295852306fa004c0b98019801a0b646c481930092101c328852b0106004c1828449010e01b2006c013004200cc024820d001a00f400c852b068608cc2a2807f021a100a019c0130066008201ec0130042) (ReplayFast.packedGroup 6 0x16c4ef402d81ae03740128fe100530bec0504025941e035c06e83cb079a1684506802505f61f1450383d5005225cc0508e6707820cb41b884190e7e1c2c49c86d1004e127c50a402987aa161c38c871b0e0e1aac20d81010832061c1968e67037e075c4df402593e22834507800d0c8e168450383d5004a3ccc50a86511c9e0be449c89e90906126c297854b0a9a16546864025940e16843e289f1141a161c5078647004a393c50a80c70bca145c4b94025940e16843e28a0d0b0e283c32389390906009450a80290e46126c38c854d0b5900a64f8805713d1009624185870c8e176c06384970bca2d9c3c64023855a3192002c007000620340024017800e09c400180058b720012005c0070006003400b82bd004a007c0058022804b005c001836f065a0af40068471000e0d4c012808301d9009601282bd00522f045df854f09560a1a014c025057a1354014800b192100a601883230dae197c36d87130e6e18742bf80f50aba157c4d1854f0a9a15440af811316361a64060811f08a5009615e84d51902318c5de8c8f0cca057c3b88113018a0c7c05f855b1d6e31ea00bc3690006001c0068017046208d400f80250046153c07683e90c71008e5de8243191d005e00b800308e216e40118bbd0052323a011ca13001a008c5df8c91005310345524023849e0da400380030a9e03b431c83e91c5a0cec0654017800611c400685b9000e320c5dc86b51902284c2a780ed06d200dc001800d002e028c0fc8fbb1369005e1278253071e0e6412c83dd12ea3e7471687e308f5002e2a780ec800f001c00685a301d9001e045800318821024624400594260bcc48e400380a20dac1b683530006038c006800518c631ac6228c0909ce0104003806909b23b540308393190e005c076400798c621ac5c483a303ce1d0400586f8800b0034001805100aa0dac1b6835309ba0014014802f000e0e4c011802d007a0ae418a81f10e8500b66328c5918ce31843968c14800f21ac0038c59005a30040dc8c5a800f001c38f86d70062197c38b80ce800f2efc5d48bb3176a001c026402f86a60db41b580550006003426e8051000a00a4435802f1ed612440768ed501fa3b1c74c88c101de1c5c02c8bbe805f01ac1c9827b06f60e0476a80f7040a137c27684f3052e1cbc05186dd00be1c7c04585a718cd00a6071832f074617d437c81f900ea278c28881fd0c4a0afc4fa80c90d15001607180ed000a026c014808d01d23a14484402987460e9c42284910045001643580050e3a2bd41d387290e5e05ac32e869b0dba00a419981c5075207b40738166805331b462c8709170100166008c091d8e1c7407d400380060dac1b683530a9e0014006886b1ed60e8c0418c6d18ea03a45df8c0b03c21c7a002c005001a168a005c1ed1d990016001854f00a201541b58353001a31b46058005171601ac13d8ed5005202ec0fe81b3001500a639482451921002e32e869b0666046c1d4802901a210ba002c36b0006153c0068c6d181601041b6805d061a001401784450daa02ec0de81fd0df2307a002c00306d60db41a98005017e002c26c405d801a020a005c37f0a9e00340418c0b18da1384222846d0daa1a6c579827701b5000e1b5836d06a6318c6358c4500062e242c087410daa1b7c32e869b0cd2302405d833506662bcc0fe8417079628e412a86f900ba02fc00584d9026a0c1c037405d86d60db4631858100062e246228c6b181201040dd83530e821edc36a805d0176212460e4003988a0dac1b68c6300a20d4c001806909b23b5409e8061072a0e4c4358c8d190e145c00b831d0db61c842464061981231ac51c8c73037e1ae4030825703da07e4619840f01a2058a034c06b00d228fa001c36b000601ac0428e99147202cc49588d90ff22ef2001c003001a3232001c36b18d60db4631805100aa0d4c28a84d71812000c6438017063a1b5432e8333075202e2001cc6302da000c0fc80b8802f10441fb8bbd002e31ea001c00318a502ee1a980f8800732340308c1d18e613fc1c98c870bc610a43a987310006199435081d30176260a07dcc030cf22dd207cc65d0d3601042738333038e0f2c12a8272819f300c60587011811020e4d38c6480b32ecc0038bb4807b18243958bba805b03e427940279c9e009c041800d092a00b41c784dd007900b601680270106003402c8327017218b422580d7019e10142bb8fbb01460d9c1bb4027892a009c4f140839582028201ec06b072a028476a84d9004e278c07b83db007a00b44c383e7010608a411a40f789820f8c1c44047808e122207ac2431d7e169c58e405380a60db41c7806d01e70f04050405386da014c1fa836d0cf5035606a80ce81e3055c54040df81e2037a06ac0d5090e0362047c3cd03d50026004808e814b002405240838012020a078c0090575021e004808681df002412e40ed80122a8a04bc009012d039e004836281c700244d940e180120fc206fc00906b90376004834881b7002419240d980120bba06bc00905c1035600482c0819f002409340cb80121aa2064c0090ea902e60048284815f00247c840ad80123c6a055c0091de902a60048eea814f00242f3406d801201b2051c009047d0286004820c813f0024549409d8012257a04cc009146501fe004891a80ef00240ec406780122842025c00914a1))) (q (q (ReplayFast.packedGroup 6 0x5e02e80070072028402880de802707f4013401183fa0092005c02f001600ac001807d001a004406c82c90026029401d801d002e0b2c4f9804f108a07a4235807301d9007601780110026029401d800b01b201f400685171715004e005801101b201f40d3813d0026145c32180d51ba1004e005801100fa069c09e809f012602c4336868701aa36c2008c07d034e00441408e63003a024400980b0802300ac09e802f00fa002c0188011066e0da4196800306a600340d381fd004a00740038091016219bc33587070d4e35d40eb81cb004600ec1508a4d1f661074529402383ce12647dd85ab0a9e008c3d24011800600341b781f9006e1b9c74c801101120e940408846806300cc02582c90076005c1658b7c802f000c00a8017008607f40318024802f186c00b8098805f00ac001802e801700ac001800b005f001c2dc8038801700ac03e800d027a194417c800b0c0200c4004884503fa20e2005c00b05b2005400480350d660d32014c1fd0039004e009866a804f028400dc02500fe237400d80271191006e0e6800d0f3a006c24a8015053202f2013c5db001a007401382f911f9009601488dd003a01fc29981cd05e2247c48e86430a2e009478188f70b12011447e803b007e232441480db005e246201fc4cd0922244c48c85730b8217f42f2402580fe247c28b8643039a003448b8587008a23f401d8025007e232426684911226234c48c857313b500fe03e8dee804b247c28b8003001a0b2c01289128053007403f81cd0caa00a446e80030b76186c2c2891f11ee011447e82cb002f005c00a402991ba19546f288c90caa000c2dd858500fe0734006801d00fa247c28b82c9008a2e6c01d88fc803b003401489c5007e007417c89d4803b017c4e68029138a00fc024800d12ce145c00e82c9058a24c400a86610186274c4e0857311c609dc666401d80be273401489c5007e07fc024800d0a2e00ec5cd807d126200743308cdb15f2274a02fc9cd0052271401f81ff00920a8c16682cf059624c44ea801512ce01f424380e50af205343478e54807f238c01f89d512ce01240ff805f079a272202fc05f13a6018416c801500c709f400340619386393c49882b10006017c4e980490d22003451b405f8b42017c4b3403f92ce00fc2d0805f801e017600185b8807f07fc4b380490a2e274c02e8931007e273202ec5db13a6270c4b382b30092145c006801d00ba0b5c66d8cab0fea09dc78189c080bb274c00a805d04fa273c620405d8e0a091a02dc2d7002901667f6801480af000c22f85a1001e0382029c02b01c10146043848a809b25642268960804f247c15881cd00fe1a4c0138918808b14cc17886430b861674714404183d601ec0d8403f85920c6c3478682803b000c00e4039814200ac06f808704d900ae00e8471001d008600683b313e5007e16c8014803b3a84007c0210056007c026834104960104007803f0516077c25c84c1045e3c0c2c981071d3a111c3f0400f807202840f9802b003a0084022887d012a003c171404d809a010401f8039004200ac2318a16809b052c01040478362145c03b40418072028400f8ac1014d00f61658014807301440154021803e008401c8053008e1f8201cc5b900550086006801f004227cc1b2834e80430034422801f049629b4018803500420d0419e80a68057007c0478042803f29fc015801f0142003401e8041008a00e413a817b10fa22042be4041805629fc00f846301e200346468bbf001a311c60580a103da324412287290e5e1a6c36e81c50bda31b41c38c64807b028423180f1001a00544d0803d06e6315450b8040807b0034022803902f6052c442857c803f19840068fed08c603c400a814b003d00ae53f80b5001a3b8c2dc803d00ae0d1401f802b00b200c400e89dd009a153c0f34059814200f400680f1009a094c3b186e503ce16cc30a87a5006e319202bca7f00a319541d7404d802a0ff400fc01f188d0106560806c807f093c11a80148013002400a8d4f007e033411d403f9a5a002605981b305ae37940a880eb0c4600240328238801302140a183c3001100f60018062807700ec165803d059a0c4c2de403d8076002c209403b807604b41d6861f053e056c018403b816600c61208253002900be1bd83371d320dd41ef84d8805b1e7400a4027891e003406d8e230511005603380dd0006009c00a8a130c36037400288ea804f00c4367802d0d8a009c49c80151426025c4f880d701ba0dc41bd8a0f02fa120c50a8465007e00ba016c0151426025c013827911d600c4365867f13e2035c06e802d141a212c07f873c8063009c49c89f1002a284c6e38db7142a0a8c03d402781ae009c079402f87a60f540c28a0c804f084c06b837b141e27c40d780dd12e6009c50a85b10b82218a016c0d3033a36ea012c5a11e6610fc68a40158426191c2d0800d01ba035c012837b02561434503801506520c9c099803b06621bc427b802d1429005600680d7140e0dec1d1839f00f211fc248848f127228540d38f33002a27a40c4819f005b0654441402581ae03740128fe1137e14cc1788a0f0c8e1684503802d13e223ac307802f1c9e28542e08031101a277c2c486971e9900c606e802501ae0cdc05b402f8b42009430788eb01ae03747f089bf01220cdc5078939034e048c0ca80b7101a) (ReplayFast.packedGroup 4 0x1600b802f001e000c28b85db0022003400480050c362aaa007c0170036003c00c8e4f0065006e00b800f0032393c1e68a80801f015c017800f0b42002400d807f015a1a7200dc02f001e168476d802f0a2e015c006c00d19050066015802e8023004400b40158b06247a004c0170052015c0178009002e00542ed801f0082073400c844d039d006600b801f001a008a00ac017001a011c2dc81eb002a079400d8c8304ca3c0c0e88277188d005603b800d09de344c22781cc8013005c0178057005200640188017006a006c0058009005a0132004c017006a006c005800700aa044c01b8039002a188c00e80270012008200ec00d00862af428b80a3177e00741aa4039801a02744b189610a2e16ac6464037802e016c01e809d12c625840c18946806b002c00b800d006a007c0114035802e0034641802300b6258c28b809c8063006476d8017005e00a402b8017001a00ac02d8023802e00d40114019802e00bc00580570b42006432a8059001e15d40188962806b00ec4f94031802e002c0388441001a027428b8c82805f00bc7a28030804f009c003403180ae038c00689a2805f015c2dc402b801625541e6809c802f005c0294027822616ac5de401b83da006a002c23100090096118868a804707b412840159fca005200ec0eb0029)) (q (ReplayFast.packedGroup 2 0x393c012400d800631042d080148017004c00b4005802e00bc0058001000a2af47278960800b01740074001801e00140008003001201fc13e80a918810006002800f00fe000c004800704de000400680af1e0602aa006c0170c360262000c353180a320425384e30e521a6c0e38af3000231a43d2836918bd) (ReplayFast.packedGroup 1 0x14c0008005000d00060298007000200240e6826f002e014c001800103d6186c0e840058002002413e81cc8003005c0028001001e0024005827d001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24562 : (runProg 6 (evenMask 217) (s24562,get4 s24562 0) p24562).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h40 h48 h68 h76 h84 h86 h88 h102 h104 h106 h112 h116 h122
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24562 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4344 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5550,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2146,(R (R (R Z7178 u18 18) u82 82) u83 83),Z2146,Z2146⟩,(R Z3225 u122 122)⟩,⟨⟨(R Z270 u38 38),(R (R Z4716 u48 48) u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1447,(R (R Z5785 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2354,(R (R (R Z7284 u18 18) u82 82) u116 116),Z2354,Z2354⟩,Z3436⟩,⟨⟨(R u15 Z531 15),(R (R Z5005 u76 76) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1629,(R (R Z6198 u18 18) u82 82),Z1629,Z1629⟩,⟨(R u49 Z2719 49),(R Z7807 u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3703⟩,⟨⟨(R u15 Z731 15),(R Z5352 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1905 102),(R (R Z6908 u18 18) u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z2990,Z3996⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4454 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1267,Z5605,Z1267,Z1267⟩,⟨Z2217,(R (R (R Z7201 u18 18) u82 82) u122 122),Z2217,Z2217⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z335 79),Z4847,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1499,(R Z5845 u106 106),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7426 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3517⟩,⟨⟨(R u15 Z621 15),(R Z5054 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1735 u38 38),(R (R (R Z6230 u18 18) u82 82) u122 122),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u102 Z2782 102),Z3746⟩,⟨⟨(R u79 Z754 79),(R Z5381 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u102 Z1972 102) u104 104),Z7022,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,Z3071,Z4048⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4534,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1301,(R Z5665 u106 106),Z1301,Z1301⟩,⟨Z2246,(R (R (R Z7233 u18 18) u82 82) u92 92),Z2246,Z2246⟩,(R u63 Z3265 63)⟩,⟨⟨(R u1 Z408 1),(R (R Z4905 u76 76) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1516,Z5935,Z1516,Z1516⟩,⟨(R u113 Z2534 113),(R (R Z7677 u92 92) u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3591⟩,⟨⟨Z689,(R (R Z5123 u48 48) u112 112),Z689,Z689⟩,⟨Z1801,Z6583,Z1801,Z1801⟩,(R u127 Z2849 127),Z3832⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5439 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2027 u104 104),(R (R (R Z7052 u18 18) u82 82) u122 122),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3127 63),Z4138⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1364,(R Z5736 u106 106),Z1364,Z1364⟩,⟨Z2300,(R (R Z7253 u18 18) u82 82),Z2300,Z2300⟩,Z3324⟩,⟨⟨Z472,(R (R Z4951 u76 76) u86 86),Z472,Z472⟩,⟨(R Z1548 u86 86),Z6135,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u49 Z2597 49),(R (R Z7731 u116 116) u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3642⟩,⟨⟨Z711,(R (R Z5188 u48 48) u112 112),Z711,Z711⟩,⟨(R u40 Z1830 40),Z6683,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u49 Z2920 49),Z3875⟩,⟨⟨Z1075,Z5518,Z1075,Z1075⟩,⟨Z2125,(R Z7144 u122 122),Z2125,Z2125⟩,Z3196,(R Z4266 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4382,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5569 u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2150,(R (R (R (R Z7185 u18 18) u82 82) u83 83) u116 116),Z2150,Z2150⟩,(R Z3229 u122 122)⟩,⟨⟨(R u102 Z288 102),(R Z4738 u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1471,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1471,Z1471⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R Z7288 u18 18) u82 82),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3454⟩,⟨⟨(R u79 Z556 79),(R Z5011 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u88 Z1647 88),(R (R Z6210 u18 18) u82 82),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2733 113),(R Z7836 u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3722⟩,⟨⟨(R u15 Z737 15),(R Z5362 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1923,(R (R (R Z6914 u18 18) u82 82) u116 116),Z1923,Z1923⟩,(R u63 Z3025 63),Z4008⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4468,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1283,(R (R Z5628 u48 48) u112 112),Z1283,Z1283⟩,⟨Z2224,(R (R Z7218 u18 18) u82 82),Z2224,Z2224⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z344 79),(R Z4861 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1503,(R Z5850 u106 106),Z1503,Z1503⟩,⟨(R u49 Z2511 49),(R (R Z7640 u92 92) u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3538⟩,⟨⟨(R u79 Z645 79),(R (R Z5081 u86 86) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1751 102),Z6299,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u102 Z2793 102),Z3793⟩,⟨⟨(R u15 Z761 15),(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1977,(R (R (R Z7037 u18 18) u82 82) u83 83),Z1977,Z1977⟩,Z3087,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4550,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1320,(R Z5688 u106 106),Z1320,Z1320⟩,⟨Z2256,(R (R (R (R Z7237 u18 18) u82 82) u92 92) u122 122),Z2256,Z2256⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1520,(R (R Z6035 u18 18) u82 82),Z1520,Z1520⟩,⟨(R u113 Z2538 113),(R (R Z7684 u92 92) u122 122),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3615⟩,⟨⟨Z694,Z5136,Z694,Z694⟩,⟨Z1812,(R Z6597 u122 122),Z1812,Z1812⟩,Z2859,Z3848⟩,⟨⟨Z943,(R (R Z5469 u48 48) u112 112),Z943,Z943⟩,⟨(R u40 Z2037 40),(R Z7110 u92 92),(R u40 Z2037 40),(R u40 Z2037 40)⟩,(R u127 Z3152 127),Z4158⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4676,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1390 u92 92),(R (R Z5749 u48 48) u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2319,(R (R Z7260 u18 18) u82 82),Z2319,Z2319⟩,Z3380⟩,⟨⟨Z484,(R Z4969 u76 76),Z484,Z484⟩,⟨Z1553,Z6155,Z1553,Z1553⟩,⟨(R u113 Z2632 113),(R Z7747 u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3661⟩,⟨⟨Z715,(R Z5327 u86 86),Z715,Z715⟩,⟨(R u68 Z1848 68),(R (R Z6884 u18 18) u82 82),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u113 Z2953 113),Z3880⟩,⟨⟨Z1096,(R (R Z5528 u48 48) u112 112),Z1096,Z1096⟩,⟨(R Z2133 u106 106),Z7158,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3200,(R (R Z4286 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4406 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1236,(R (R Z5581 u48 48) u112 112),Z1236,Z1236⟩,⟨Z2154,(R (R (R Z7190 u18 18) u82 82) u92 92),Z2154,Z2154⟩,(R u63 Z3235 63)⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1481,(R (R Z5828 u48 48) u112 112),Z1481,Z1481⟩,⟨(R u102 Z2383 102),(R (R (R Z7292 u18 18) u82 82) u122 122),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3460⟩,⟨⟨Z577,(R (R (R Z5032 u48 48) u76 76) u112 112),Z577,Z577⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6216 u18 18) u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),(R Z7845 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3727⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5369 u48 48) u86 86) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1958 102),(R Z6977 u92 92),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u127 Z3050 127),Z4030⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4498 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1288,(R (R Z5643 u48 48) u112 112),Z1288,Z1288⟩,⟨Z2236,(R (R Z7223 u18 18) u82 82),Z2236,Z2236⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R (R (R Z4885 u48 48) u106 106) u112 112),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1508,(R (R Z5859 u48 48) u112 112),Z1508,Z1508⟩,⟨(R u113 Z2526 113),(R Z7646 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3553⟩,⟨⟨(R u79 Z656 79),(R (R Z5098 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1786,Z6535,Z1786,Z1786⟩,(R u63 Z2814 63),Z3810⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5408 u48 48) u86 86) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 Z1984 40),(R (R Z7043 u18 18) u82 82),(R u40 Z1984 40),(R u40 Z1984 40)⟩,Z3096,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),(R (R Z4576 u48 48) u112 112),(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨(R (R Z1339 u82 82) u122 122),(R (R Z5702 u48 48) u112 112),(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,⟨(R Z2263 u48 48),(R (R Z7244 u18 18) u82 82),(R Z2263 u48 48),(R Z2263 u48 48)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z4939 u76 76) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1532,Z6079,Z1532,Z1532⟩,⟨(R u49 Z2543 49),Z7693,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3619⟩,⟨⟨Z702,Z5147,Z702,Z702⟩,⟨Z1817,Z6623,Z1817,Z1817⟩,(R u40 Z2876 40),Z3860⟩,⟨⟨Z1037,(R (R Z5503 u48 48) u112 112),Z1037,Z1037⟩,⟨(R (R u40 (R Z2052 u38 38) 40) u48 48),Z7123,(R (R u40 (R Z2052 u38 38) 40) u48 48),(R (R u40 (R Z2052 u38 38) 40) u48 48)⟩,(R u127 Z3163 127),Z4172⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4694 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1398,(R Z5768 u106 106),Z1398,Z1398⟩,⟨Z2338,(R (R Z7267 u18 18) u82 82),Z2338,Z2338⟩,Z3395⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4980 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6174 u18 18) u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2668,Z7759,Z2668,Z2668⟩,Z3689⟩,⟨⟨Z719,(R (R Z5333 u86 86) u106 106),Z719,Z719⟩,⟨Z1871,Z6896,Z1871,Z1871⟩,(R Z2961 u122 122),Z3884⟩,⟨⟨(R Z1154 u24 24),(R (R Z5538 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2138,(R Z7166 u122 122),Z2138,Z2138⟩,Z3211,(R (R (R Z4298 u48 48) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4420,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1260,Z5597,Z1260,Z1260⟩,⟨Z2210,(R (R Z7197 u18 18) u82 82),Z2210,Z2210⟩,(R u63 Z3242 63)⟩,⟨⟨(R u15 Z320 15),Z4827,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1494,(R Z5838 u106 106),Z1494,Z1494⟩,⟨Z2401,(R (R (R Z7340 u83 83) u92 92) u116 116),Z2401,Z2401⟩,Z3465⟩,⟨⟨(R Z589 u4 4),(R (R (R Z5047 u48 48) u76 76) u112 112),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6223 u18 18) u82 82) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2774 u38 38),(R (R Z7852 u116 116) u122 122),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3737⟩,⟨⟨(R u79 Z748 79),(R (R Z5375 u86 86) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1968 102),Z6988,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u127 Z3061 127),Z4038⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4512,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1294,Z5653,Z1294,Z1294⟩,⟨Z2241,(R (R (R Z7227 u18 18) u82 82) u92 92),Z2241,Z2241⟩,(R u127 Z3261 127)⟩,⟨⟨(R u88 (R u68 Z391 68) 88),Z4896,(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1512,(R (R Z5869 u48 48) u112 112),Z1512,Z1512⟩,⟨(R u113 Z2530 113),(R Z7656 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3563⟩,⟨⟨(R u79 Z660 79),(R (R Z5111 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1797,Z6555,Z1797,Z1797⟩,(R u127 Z2837 127),Z3826⟩,⟨⟨Z811,(R Z5415 u86 86),Z811,Z811⟩,⟨Z2019,(R (R Z7048 u18 18) u82 82),Z2019,Z2019⟩,(R (R (R Z3121 u92 92) u116 116) u122 122),(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),(R (R Z4636 u48 48) u112 112),(R (R u68 Z189 68) u76 76),(R (R u68 Z189 68) u76 76)⟩,⟨Z1344,Z5715,Z1344,Z1344⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z7248 u18 18) u82 82),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u65 Z452 65),(R (R Z4944 u76 76) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1539,Z6095,Z1539,Z1539⟩,⟨(R u49 Z2549 49),(R Z7724 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3635⟩,⟨⟨Z707,(R (R (R Z5174 u48 48) u106 106) u112 112),Z707,Z707⟩,⟨Z1821,(R Z6663 u116 116),Z1821,Z1821⟩,(R (R Z2906 u104 104) u116 116),Z3866⟩,⟨⟨(R Z1070 u86 86),Z5510,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2108,Z7133,Z2108,Z2108⟩,Z3175,Z4188⟩⟩,⟨⟨⟨Z247,Z4708,Z247,Z247⟩,⟨Z1406,(R (R Z5775 u48 48) u112 112),Z1406,Z1406⟩,⟨Z2344,(R (R Z7279 u18 18) u82 82),Z2344,Z2344⟩,Z3420⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4988 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6190 u18 18) u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2673 u20 20),(R (R Z7767 u116 116) u122 122),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3694⟩,⟨⟨Z723,(R Z5341 u86 86),Z723,Z723⟩,⟨(R Z1896 u38 38),(R (R Z6904 u18 18) u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z2984,(R Z3974 u76 76)⟩,⟨⟨Z1171,Z5543,Z1171,Z1171⟩,⟨Z2142,(R (R (R Z7173 u18 18) u82 82) u83 83),Z2142,Z2142⟩,Z3218,(R Z4308 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4354 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1218 88),(R (R Z5562 u48 48) u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2147,(R (R (R Z7179 u18 18) u82 82) u83 83),Z2147,Z2147⟩,(R Z3226 u122 122)⟩,⟨⟨(R u102 Z277 102),(R (R Z4718 u48 48) u112 112),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1452,Z5786,Z1452,Z1452⟩,⟨Z2355,(R (R Z7285 u18 18) u82 82),Z2355,Z2355⟩,Z3437⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1630 u24 24),(R (R Z6199 u18 18) u82 82),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2727 113),(R Z7811 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3716⟩,⟨⟨(R u15 Z732 15),(R Z5353 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1906 102),(R (R Z6911 u18 18) u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z2991,Z3998⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4456 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1273,Z5606,Z1273,Z1273⟩,⟨Z2218,(R (R (R Z7215 u18 18) u82 82) u92 92),Z2218,Z2218⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z340 79),Z4851,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1500,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7429 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3521⟩,⟨⟨(R u15 Z622 15),(R Z5074 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1736,(R (R (R Z6231 u18 18) u82 82) u122 122),Z1736,Z1736⟩,(R u102 Z2787 102),Z3756⟩,⟨⟨(R u79 Z757 79),(R (R Z5390 u86 86) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z7026 u122 122),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,Z3080,(R (R Z4058 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4538 u48 48) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1304,(R (R Z5668 u48 48) u112 112),Z1304,Z1304⟩,⟨Z2250,(R (R (R Z7234 u18 18) u82 82) u92 92),Z2250,Z2250⟩,(R u63 Z3266 63)⟩,⟨⟨(R u1 Z414 1),(R Z4908 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1517,(R Z5943 u116 116),Z1517,Z1517⟩,⟨(R u113 Z2535 113),(R Z7678 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3595⟩,⟨⟨Z690,Z5125,Z690,Z690⟩,⟨Z1808,Z6587,Z1808,Z1808⟩,(R u127 Z2850 127),Z3842⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5450 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2028 u104 104),Z7069,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3128 63),Z4140⟩⟩,⟨⟨⟨Z218,(R (R (R Z4660 u48 48) u106 106) u112 112),Z218,Z218⟩,⟨Z1383,(R (R Z5743 u48 48) u112 112),Z1383,Z1383⟩,⟨Z2312,(R (R (R Z7254 u18 18) u82 82) u116 116),Z2312,Z2312⟩,Z3325⟩,⟨⟨Z475,(R (R (R Z4962 u48 48) u76 76) u112 112),Z475,Z475⟩,⟨(R Z1550 u86 86),Z6139,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2598 49),Z7737,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3644⟩,⟨⟨Z712,(R (R Z5189 u48 48) u112 112),Z712,Z712⟩,⟨Z1832,(R Z6691 u116 116),Z1832,Z1832⟩,(R u49 Z2921 49),Z3876⟩,⟨⟨Z1084,Z5519,Z1084,Z1084⟩,⟨Z2128,Z7146,Z2128,Z2128⟩,Z3197,(R Z4270 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4400,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1228 88),(R Z5571 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2151,(R (R (R Z7186 u18 18) u82 82) u83 83),Z2151,Z2151⟩,(R u63 Z3232 63)⟩,⟨⟨(R u102 Z291 102),(R Z4740 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1478,(R Z5821 u106 106),Z1478,Z1478⟩,⟨(R (R Z2372 u38 38) u48 48),(R (R (R Z7289 u18 18) u82 82) u122 122),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,Z3455⟩,⟨⟨(R u79 Z557 79),(R (R Z5014 u76 76) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1655 u92 92),(R (R Z6211 u18 18) u82 82),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2738 113),(R Z7839 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3724⟩,⟨⟨(R u15 Z738 15),(R Z5363 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u102 Z1955 102),(R (R Z6915 u18 18) u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u63 Z3037 63),(R Z4022 u106 106)⟩⟩,⟨⟨⟨Z35,Z4470,Z35,Z35⟩,⟨Z1285,(R Z5632 u106 106),Z1285,Z1285⟩,⟨Z2229,(R (R Z7219 u18 18) u82 82),Z2229,Z2229⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z346 79),(R (R Z4864 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1504,(R (R Z5853 u48 48) u112 112),Z1504,Z1504⟩,⟨(R u49 Z2515 49),(R Z7641 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3540⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1762 u106 106),(R Z6303 u92 92),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u102 Z2796 102),Z3794⟩,⟨⟨(R u15 Z763 15),(R (R Z5401 u86 86) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1978 40),(R (R Z7040 u18 18) u82 82),(R u40 Z1978 40),(R u40 Z1978 40)⟩,Z3091,(R Z4082 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4564 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R (R Z5689 u48 48) u106 106) u112 112),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2257,(R (R Z7239 u18 18) u82 82),Z2257,Z2257⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z437 65),(R Z4919 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1527,Z6063,Z1527,Z1527⟩,⟨(R u113 Z2540 113),(R (R Z7685 u92 92) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3616⟩,⟨⟨Z695,Z5138,Z695,Z695⟩,⟨Z1813,Z6607,Z1813,Z1813⟩,(R u40 Z2862 40),Z3849⟩,⟨⟨Z1023,(R Z5489 u106 106),Z1023,Z1023⟩,⟨(R u40 Z2040 40),(R Z7112 u92 92),(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u127 Z3153 127),(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4678 u48 48) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5750,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2326,(R (R (R Z7262 u18 18) u82 82) u116 116),Z2326,Z2326⟩,Z3392⟩,⟨⟨Z491,(R (R (R Z4975 u48 48) u76 76) u112 112),Z491,Z491⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6159 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),Z7754,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3663⟩,⟨⟨Z716,(R Z5328 u86 86),Z716,Z716⟩,⟨(R u68 Z1853 68),(R Z6889 u92 92),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u113 Z2955 113),Z3881⟩,⟨⟨(R (R Z1098 u18 18) u24 24),Z5531,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R Z2134 u106 106),Z7159,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3201,(R (R Z4288 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4408 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1247,(R (R Z5582 u48 48) u112 112),Z1247,Z1247⟩,⟨Z2155,(R (R Z7191 u18 18) u82 82),Z2155,Z2155⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z309 15),(R (R Z4809 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1482,(R (R Z5832 u48 48) u112 112),Z1482,Z1482⟩,⟨Z2384,(R Z7294 u83 83),Z2384,Z2384⟩,Z3462⟩,⟨⟨Z581,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),Z581,Z581⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6218 u18 18) u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2750,(R Z7846 u116 116),Z2750,Z2750⟩,Z3729⟩,⟨⟨(R u79 Z744 79),(R Z5370 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1959 102),(R (R Z6979 u92 92) u116 116),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u127 Z3051 127),Z4032⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4500 u48 48) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1289,(R (R Z5647 u48 48) u112 112),Z1289,Z1289⟩,⟨Z2237,(R (R (R Z7224 u18 18) u82 82) u116 116),Z2237,Z2237⟩,(R u127 Z3258 127)⟩,⟨⟨(R u88 Z382 88),(R Z4887 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1509,(R (R Z5863 u48 48) u112 112),Z1509,Z1509⟩,⟨(R u113 Z2527 113),(R Z7648 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3557⟩,⟨⟨(R u79 Z657 79),Z5104,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1788,Z6539,Z1788,Z1788⟩,(R u63 Z2815 63),Z3811⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5412 u48 48) u86 86) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1989,(R (R Z7044 u18 18) u82 82),Z1989,Z1989⟩,(R (R Z3118 u116 116) u122 122),(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),(R Z4624 u106 106),(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R Z5703 u48 48) u112 112),(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨Z2266,(R (R (R Z7245 u18 18) u82 82) u116 116),Z2266,Z2266⟩,(R u127 Z3295 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z4940 u76 76) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1533,Z6083,Z1533,Z1533⟩,⟨(R u49 Z2544 49),(R Z7696 u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3620⟩,⟨⟨Z703,(R Z5150 u106 106),Z703,Z703⟩,⟨Z1818,(R Z6625 u122 122),Z1818,Z1818⟩,(R Z2881 u24 24),Z3861⟩,⟨⟨Z1048,(R (R Z5504 u48 48) u112 112),Z1048,Z1048⟩,⟨Z2083,(R Z7127 u122 122),Z2083,Z2083⟩,(R u127 Z3164 127),(R (R Z4174 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4696 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1400,(R Z5769 u106 106),Z1400,Z1400⟩,⟨Z2339,(R (R (R Z7269 u18 18) u82 82) u116 116),Z2339,Z2339⟩,Z3397⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4981 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6175 u18 18) u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2670 u20 20),(R Z7762 u122 122),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3690⟩,⟨⟨Z720,(R (R (R Z5336 u48 48) u86 86) u112 112),Z720,Z720⟩,⟨(R Z1892 u38 38),(R Z6900 u122 122),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z2977,Z3885⟩,⟨⟨(R u88 Z1158 88),Z5539,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2139,(R Z7167 u116 116),Z2139,Z2139⟩,Z3212,(R (R (R Z4300 u48 48) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4422,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1262,Z5598,Z1262,Z1262⟩,⟨Z2212,(R (R Z7198 u18 18) u82 82),Z2212,Z2212⟩,(R u63 Z3244 63)⟩,⟨⟨(R u79 Z328 79),(R (R Z4834 u48 48) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1495,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7353 u83 83),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3498⟩,⟨⟨(R Z590 u4 4),(R (R (R Z5051 u48 48) u76 76) u112 112),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6225 u18 18) u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2776 u38 38),Z3738⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5378 u48 48) u86 86) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1969 102),Z6990,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u127 Z3062 127),Z4042⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4514,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1295,(R (R Z5659 u48 48) u112 112),Z1295,Z1295⟩,⟨Z2242,(R (R (R Z7228 u18 18) u82 82) u92 92),Z2242,Z2242⟩,(R u127 Z3262 127)⟩,⟨⟨(R u88 Z393 88),(R (R Z4898 u48 48) u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1513,(R (R Z5870 u48 48) u112 112),Z1513,Z1513⟩,⟨(R u113 Z2531 113),(R (R Z7657 u92 92) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3572⟩,⟨⟨Z669,Z5114,Z669,Z669⟩,⟨Z1798,(R Z6559 u116 116),Z1798,Z1798⟩,(R u127 Z2840 127),Z3828⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5417 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2022,(R (R Z7049 u18 18) u82 82),Z2022,Z2022⟩,(R (R Z3122 u92 92) u116 116),(R Z4126 u86 86)⟩⟩,⟨⟨⟨Z194,Z4648,Z194,Z194⟩,⟨Z1349,Z5716,Z1349,Z1349⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z7249 u18 18) u82 82),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3317⟩,⟨⟨Z455,(R (R (R Z4945 u76 76) u86 86) u106 106),Z455,Z455⟩,⟨Z1542,(R (R Z6102 u18 18) u82 82),Z1542,Z1542⟩,⟨(R u113 Z2573 113),Z7725,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3637⟩,⟨⟨Z708,(R (R Z5179 u48 48) u112 112),Z708,Z708⟩,⟨(R u40 Z1824 40),Z6667,(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2912,Z3868⟩,⟨⟨(R Z1071 u86 86),Z5511,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2109,(R Z7134 u116 116),Z2109,Z2109⟩,Z3177,(R Z4258 u86 86)⟩⟩,⟨⟨⟨Z259,(R (R Z4710 u48 48) u112 112),Z259,Z259⟩,⟨Z1407,(R (R Z5779 u48 48) u112 112),Z1407,Z1407⟩,⟨Z2345,(R (R (R Z7280 u18 18) u82 82) u116 116),Z2345,Z2345⟩,Z3432⟩,⟨⟨Z512,(R Z4989 u76 76),Z512,Z512⟩,⟨Z1606,(R (R Z6191 u18 18) u82 82),Z1606,Z1606⟩,⟨Z2700,(R Z7775 u122 122),Z2700,Z2700⟩,Z3697⟩,⟨⟨(R u15 Z726 15),(R (R Z5345 u86 86) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1899 102),(R (R (R Z6905 u18 18) u82 82) u92 92),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2986,Z3978⟩,⟨⟨(R Z1181 u83 83),(R Z5544 u106 106),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2143,(R (R (R Z7175 u18 18) u82 82) u83 83),Z2143,Z2143⟩,Z3219,(R Z4310 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4356 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5567 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2148,(R (R (R Z7183 u18 18) u82 82) u83 83),Z2148,Z2148⟩,Z3227⟩,⟨⟨(R u102 Z282 102),(R (R Z4720 u48 48) u112 112),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1469,(R Z5817 u106 106),Z1469,Z1469⟩,⟨Z2358,(R (R (R Z7286 u18 18) u82 82) u122 122),Z2358,Z2358⟩,Z3451⟩,⟨⟨(R u79 Z551 79),(R Z5009 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1631 u24 24),(R (R Z6202 u18 18) u82 82),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2731 113),(R Z7814 u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3718⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5359 u48 48) u86 86) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1911,(R (R Z6912 u18 18) u82 82),Z1911,Z1911⟩,Z3018,Z4002⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4458,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1274,Z5607,Z1274,Z1274⟩,⟨Z2219,(R (R Z7216 u18 18) u82 82),Z2219,Z2219⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z341 79),(R (R Z4855 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1501,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7430 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3528⟩,⟨⟨(R u15 Z632 15),(R Z5077 u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1737 u38 38),(R Z6235 u83 83),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2790,Z3763⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u102 Z1974 102) u104 104),Z7027,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,Z3085,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4540 u48 48) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1307,Z5682,Z1307,Z1307⟩,⟨Z2251,(R (R (R (R Z7235 u18 18) u82 82) u92 92) u116 116),Z2251,Z2251⟩,(R u63 Z3268 63)⟩,⟨⟨(R u1 Z415 1),(R Z4910 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1518,Z6031,Z1518,Z1518⟩,⟨(R u113 Z2536 113),(R (R Z7679 u92 92) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3613⟩,⟨⟨Z691,Z5128,Z691,Z691⟩,⟨Z1809,(R Z6591 u116 116),Z1809,Z1809⟩,(R u127 Z2852 127),Z3845⟩,⟨⟨(R Z940 u20 20),(R (R Z5460 u48 48) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2029,(R Z7108 u92 92),Z2029,Z2029⟩,(R u63 Z3140 63),Z4142⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4664 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5747 u48 48) u112 112),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2317,(R (R Z7255 u18 18) u82 82),Z2317,Z2317⟩,Z3328⟩,⟨⟨Z478,(R Z4966 u76 76),Z478,Z478⟩,⟨(R Z1551 u86 86),Z6147,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2609 49),(R Z7740 u122 122),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3645⟩,⟨⟨Z713,Z5190,Z713,Z713⟩,⟨(R u40 Z1835 40),Z6695,(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u49 Z2932 49),Z3878⟩,⟨⟨Z1085,Z5521,Z1085,Z1085⟩,⟨(R Z2130 u106 106),Z7147,(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3198,(R Z4274 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4402,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5573 u48 48) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2152,(R (R (R (R Z7187 u18 18) u82 82) u83 83) u122 122),Z2152,Z2152⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4747 u48 48) u76 76) u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1479,Z5823,Z1479,Z1479⟩,⟨(R (R Z2374 u38 38) u48 48),(R (R (R Z7290 u18 18) u82 82) u116 116),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,Z3456⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5017 u48 48) u76 76) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6214 u18 18) u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),(R Z7840 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3725⟩,⟨⟨(R u15 Z741 15),(R Z5367 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1956 102),(R (R (R Z6916 u18 18) u82 82) u122 122),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u127 Z3045 127),(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4484,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1286,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1286,Z1286⟩,⟨Z2230,(R (R Z7221 u18 18) u82 82),Z2230,Z2230⟩,(R u127 Z3255 127)⟩,⟨⟨Z349,(R (R Z4879 u48 48) u112 112),Z349,Z349⟩,⟨Z1505,(R (R Z5857 u48 48) u112 112),Z1505,Z1505⟩,⟨(R u49 Z2524 49),(R (R Z7642 u92 92) u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3542⟩,⟨⟨(R u79 Z647 79),(R Z5086 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1765,Z6331,Z1765,Z1765⟩,(R Z2801 u86 86),Z3795⟩,⟨⟨(R u15 Z764 15),(R (R Z5402 u86 86) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z1980 40),(R (R (R Z7041 u18 18) u82 82) u92 92),(R u40 Z1980 40),(R u40 Z1980 40)⟩,Z3092,(R Z4084 u76 76)⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z4568,(R u84 (R u68 Z173 68) 84),(R u84 (R u68 Z173 68) 84)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u122 122),(R (R Z5694 u48 48) u112 112),(R (R (R Z1336 u82 82) u92 92) u122 122),(R (R (R Z1336 u82 82) u92 92) u122 122)⟩,⟨Z2258,(R (R Z7240 u18 18) u82 82),Z2258,Z2258⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z440 65),(R Z4920 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1529,Z6067,Z1529,Z1529⟩,⟨Z2541,(R (R Z7687 u92 92) u122 122),Z2541,Z2541⟩,Z3617⟩,⟨⟨Z696,(R (R Z5144 u48 48) u112 112),Z696,Z696⟩,⟨Z1814,Z6611,Z1814,Z1814⟩,(R u40 Z2865 40),Z3854⟩,⟨⟨Z1025,(R (R (R Z5490 u48 48) u106 106) u112 112),Z1025,Z1025⟩,⟨(R u40 Z2049 40),(R Z7114 u92 92),(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u127 Z3154 127),(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4680 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1395,Z5752,Z1395,Z1395⟩,⟨Z2327,(R (R Z7263 u18 18) u82 82),Z2327,Z2327⟩,Z3393⟩,⟨⟨Z502,(R Z4976 u76 76),Z502,Z502⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6163,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2645 u83 83) u116 116),Z7755,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3665⟩,⟨⟨Z717,(R Z5329 u86 86),Z717,Z717⟩,⟨(R u68 Z1859 68),Z6891,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u113 Z2956 113),Z3882⟩,⟨⟨Z1129,Z5532,Z1129,Z1129⟩,⟨Z2135,(R Z7162 u122 122),Z2135,Z2135⟩,Z3202,(R Z4294 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4410,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1256,(R (R Z5583 u48 48) u112 112),Z1256,Z1256⟩,⟨Z2156,(R (R Z7192 u18 18) u82 82),Z2156,Z2156⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z314 15),(R Z4819 u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1483,(R (R Z5833 u48 48) u112 112),Z1483,Z1483⟩,⟨(R u102 Z2394 102),(R (R Z7295 u83 83) u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3463⟩,⟨⟨(R Z587 u4 4),(R (R Z5040 u76 76) u106 106),(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6219 u18 18) u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2753,(R Z7848 u122 122),Z2753,Z2753⟩,Z3733⟩,⟨⟨(R u79 Z745 79),(R Z5371 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1960 102),(R (R Z6981 u92 92) u122 122),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u127 Z3056 127),(R (R Z4034 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4506,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1291,(R (R Z5648 u48 48) u112 112),Z1291,Z1291⟩,⟨Z2238,(R (R Z7225 u18 18) u82 82),Z2238,Z2238⟩,(R u127 Z3259 127)⟩,⟨⟨(R u88 (R u68 Z385 68) 88),(R (R Z4890 u48 48) u112 112),(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1510,(R (R Z5864 u48 48) u112 112),Z1510,Z1510⟩,⟨(R u113 Z2528 113),(R (R Z7649 u92 92) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3560⟩,⟨⟨(R u79 Z658 79),Z5105,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1789,Z6547,Z1789,Z1789⟩,(R u63 Z2826 63),Z3813⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5413 u48 48) u86 86) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2015,(R (R Z7045 u18 18) u82 82),Z2015,Z2015⟩,(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R (R Z4106 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4632,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1341,(R (R Z5704 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2276,(R (R Z7246 u18 18) u82 82),Z2276,Z2276⟩,(R u127 Z3297 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z4941 u76 76) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1536,Z6087,Z1536,Z1536⟩,⟨(R u49 Z2546 49),(R Z7722 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3632⟩,⟨⟨Z704,(R (R Z5153 u48 48) u112 112),Z704,Z704⟩,⟨(R u40 Z1819 40),Z6655,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u88 Z2889 88),Z3863⟩,⟨⟨Z1063,(R (R Z5505 u48 48) u112 112),Z1063,Z1063⟩,⟨Z2084,Z7131,Z2084,Z2084⟩,(R u127 Z3165 127),(R (R Z4176 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4702,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1401,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1401,Z1401⟩,⟨Z2342,(R (R Z7270 u18 18) u82 82),Z2342,Z2342⟩,Z3417⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4984 u76 76) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6182 u18 18) u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2671 u20 20),(R Z7763 u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3691⟩,⟨⟨Z721,(R Z5339 u86 86),Z721,Z721⟩,⟨(R Z1893 u38 38),(R (R (R Z6901 u18 18) u82 82) u83 83),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z2978,Z3886⟩,⟨⟨(R u88 Z1159 88),Z5540,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2140,(R Z7169 u122 122),Z2140,Z2140⟩,Z3213,(R Z4302 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4426,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1264,(R Z5601 u106 106),Z1264,Z1264⟩,⟨Z2214,(R (R (R Z7199 u18 18) u82 82) u116 116),Z2214,Z2214⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z331 79),(R Z4842 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1496,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7366 u83 83),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3505⟩,⟨⟨(R Z591 u4 4),(R (R (R Z5052 u48 48) u76 76) u112 112),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R Z1733 u38 38),(R (R Z6226 u18 18) u82 82),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R Z2778 u38 38),Z3739⟩,⟨⟨(R u79 Z751 79),(R Z5379 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1970 102),Z6995,(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u127 Z3063 127),Z4044⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4524,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1298,Z5661,Z1298,Z1298⟩,⟨Z2244,(R (R (R Z7229 u18 18) u82 82) u92 92),Z2244,Z2244⟩,(R u127 Z3263 127)⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R (R Z4899 u48 48) u112 112),(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1514,(R (R Z5871 u48 48) u112 112),Z1514,Z1514⟩,⟨(R u113 Z2532 113),(R Z7663 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3575⟩,⟨⟨Z671,Z5116,Z671,Z671⟩,⟨Z1799,Z6563,Z1799,Z1799⟩,(R u127 Z2846 127),Z3829⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5424 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2024 u104 104),(R (R (R Z7050 u18 18) u82 82) u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R (R (R Z3123 u92 92) u116 116) u122 122),Z4134⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4652 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1355,(R (R Z5728 u48 48) u112 112),Z1355,Z1355⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z7251 u18 18) u82 82),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3318⟩,⟨⟨Z459,(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),Z459,Z459⟩,⟨Z1545,(R (R Z6103 u18 18) u82 82),Z1545,Z1545⟩,⟨(R (R (R Z2593 u82 82) u116 116) u122 122),(R Z7726 u122 122),(R (R (R Z2593 u82 82) u116 116) u122 122),(R (R (R Z2593 u82 82) u116 116) u122 122)⟩,Z3639⟩,⟨⟨Z709,(R (R Z5183 u48 48) u112 112),Z709,Z709⟩,⟨Z1826,Z6675,Z1826,Z1826⟩,(R u49 Z2914 49),Z3873⟩,⟨⟨(R Z1072 u86 86),(R Z5514 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2121,(R Z7136 u122 122),Z2121,Z2121⟩,Z3194,(R Z4260 u86 86)⟩⟩,⟨⟨⟨Z261,(R (R Z4712 u48 48) u112 112),Z261,Z261⟩,⟨Z1410,(R (R Z5783 u48 48) u112 112),Z1410,Z1410⟩,⟨Z2347,(R (R (R Z7282 u18 18) u82 82) u122 122),Z2347,Z2347⟩,Z3433⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1627 u24 24),(R (R Z6194 u18 18) u82 82),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2706 49),(R Z7786 u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3699⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5348 u48 48) u86 86) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1900 102),(R (R Z6906 u18 18) u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z2988,(R Z3986 u86 86)⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5547 u48 48) u112 112),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2144,(R (R (R (R Z7176 u18 18) u82 82) u83 83) u92 92),Z2144,Z2144⟩,Z3223,(R Z4312 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4368,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z5568 u48 48) u106 106) u112 112),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2149,(R (R (R Z7184 u18 18) u82 82) u83 83),Z2149,Z2149⟩,(R Z3228 u122 122)⟩,⟨⟨(R u102 Z286 102),Z4722,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1470,(R Z5818 u106 106),Z1470,Z1470⟩,⟨Z2367,(R (R (R Z7287 u18 18) u82 82) u116 116),Z2367,Z2367⟩,Z3452⟩,⟨⟨(R u79 Z555 79),(R Z5010 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u88 Z1646 88),(R (R Z6203 u18 18) u82 82),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2732 113),Z7833,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3719⟩,⟨⟨(R u15 Z735 15),(R Z5361 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1913,(R (R Z6913 u18 18) u82 82),Z1913,Z1913⟩,(R u63 Z3024 63),Z4006⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4466,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1282,(R (R Z5613 u48 48) u112 112),Z1282,Z1282⟩,⟨Z2223,(R (R Z7217 u18 18) u82 82),Z2223,Z2223⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z343 79),Z4857,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1502,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1502,Z1502⟩,⟨(R u49 Z2509 49),(R Z7638 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3536⟩,⟨⟨(R u15 Z634 15),(R Z5078 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1750 102),(R (R Z6283 u83 83) u116 116),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u102 Z2791 102),Z3774⟩,⟨⟨(R u15 Z760 15),(R (R Z5398 u86 86) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z7030 u122 122),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,Z3086,(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4544,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1310 u18 18),(R (R Z5683 u48 48) u112 112),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2252,(R (R (R Z7236 u18 18) u82 82) u92 92),Z2252,Z2252⟩,(R u63 Z3269 63)⟩,⟨⟨(R u1 Z426 1),(R Z4911 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1519,(R (R Z6034 u18 18) u82 82),Z1519,Z1519⟩,⟨(R u113 Z2537 113),(R (R Z7682 u92 92) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3614⟩,⟨⟨Z692,(R (R Z5134 u48 48) u112 112),Z692,Z692⟩,⟨Z1810,Z6595,Z1810,Z1810⟩,Z2855,Z3847⟩,⟨⟨(R Z941 u20 20),(R Z5466 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z2036 40),(R Z7109 u92 92),(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R u127 Z3151 127),Z4146⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4670 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5748 u48 48) u112 112),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2318,(R (R (R Z7256 u18 18) u82 82) u122 122),Z2318,Z2318⟩,Z3366⟩,⟨⟨Z483,(R Z4968 u76 76),Z483,Z483⟩,⟨(R Z1552 u86 86),Z6151,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2610 49),Z7744,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3649⟩,⟨⟨Z714,(R (R (R Z5323 u48 48) u86 86) u112 112),Z714,Z714⟩,⟨Z1846,(R Z6697 u122 122),Z1846,Z1846⟩,(R u113 Z2952 113),Z3879⟩,⟨⟨Z1086,(R Z5525 u106 106),Z1086,Z1086⟩,⟨(R Z2131 u106 106),(R Z7151 u122 122),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3199,(R Z4282 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4404,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1235,(R (R Z5577 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2153,(R (R Z7189 u18 18) u82 82),Z2153,Z2153⟩,(R u63 Z3234 63)⟩,⟨⟨Z300,(R (R Z4764 u48 48) u112 112),Z300,Z300⟩,⟨Z1480,(R (R Z5824 u48 48) u112 112),Z1480,Z1480⟩,⟨(R u102 Z2382 102),(R (R (R (R Z7291 u18 18) u82 82) u116 116) u122 122),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3458⟩,⟨⟨Z568,(R Z5019 u76 76),Z568,Z568⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6215 u18 18) u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),(R Z7843 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3726⟩,⟨⟨(R u79 Z742 79),(R Z5368 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1957 102),(R Z6970 u122 122),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z3049 127),Z4026⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4496,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1287,(R Z5636 u106 106),Z1287,Z1287⟩,⟨Z2235,(R (R Z7222 u18 18) u82 82),Z2235,Z2235⟩,(R u127 Z3256 127)⟩,⟨⟨Z353,(R Z4884 u106 106),Z353,Z353⟩,⟨Z1507,(R (R Z5858 u48 48) u112 112),Z1507,Z1507⟩,⟨(R u113 Z2525 113),(R Z7643 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3543⟩,⟨⟨(R u79 Z648 79),(R Z5087 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1770,Z6335,Z1770,Z1770⟩,Z2806,Z3799⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5404 u48 48) u86 86) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z1983 40),(R (R Z7042 u18 18) u82 82),(R u40 Z1983 40),(R u40 Z1983 40)⟩,Z3094,(R (R Z4096 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4574 u48 48) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R Z5698 u48 48) u112 112),(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,⟨Z2262,(R (R Z7243 u18 18) u82 82),Z2262,Z2262⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z4938 u76 76) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1530,Z6071,Z1530,Z1530⟩,⟨(R u49 Z2542 49),Z7692,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3618⟩,⟨⟨Z697,Z5146,Z697,Z697⟩,⟨Z1815,Z6615,Z1815,Z1815⟩,(R u40 Z2871 40),Z3858⟩,⟨⟨Z1027,(R (R Z5495 u48 48) u112 112),Z1027,Z1027⟩,⟨(R (R u40 (R Z2051 u38 38) 40) u48 48),(R (R Z7117 u92 92) u122 122),(R (R u40 (R Z2051 u38 38) 40) u48 48),(R (R u40 (R Z2051 u38 38) 40) u48 48)⟩,(R u127 Z3162 127),Z4170⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4692,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1397,(R (R Z5764 u48 48) u112 112),Z1397,Z1397⟩,⟨Z2328,(R (R (R Z7264 u18 18) u82 82) u122 122),Z2328,Z2328⟩,Z3394⟩,⟨⟨(R Z506 u76 76),(R Z4977 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z6170 u18 18) u82 82) u83 83),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2664,(R Z7758 u122 122),Z2664,Z2664⟩,Z3666⟩,⟨⟨Z718,(R Z5330 u86 86),Z718,Z718⟩,⟨(R (R Z1865 u104 104) u116 116),Z6895,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R u113 Z2958 113),Z3883⟩,⟨⟨(R Z1153 u24 24),(R Z5535 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2137,Z7163,Z2137,Z2137⟩,Z3203,(R Z4296 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4412,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1259,Z5587,Z1259,Z1259⟩,⟨Z2189,(R (R Z7193 u18 18) u82 82),Z2189,Z2189⟩,(R u63 Z3239 63)⟩,⟨⟨(R u15 Z317 15),(R (R Z4822 u48 48) u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1491,(R (R Z5834 u48 48) u112 112),Z1491,Z1491⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z7339 u83 83) u92 92),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3464⟩,⟨⟨Z588,(R (R (R Z5043 u48 48) u76 76) u112 112),Z588,Z588⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6222 u18 18) u82 82) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2768,(R (R Z7850 u116 116) u122 122),Z2768,Z2768⟩,Z3735⟩,⟨⟨(R u79 Z747 79),(R Z5372 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1967 102),Z6987,(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u127 Z3057 127),(R (R Z4036 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4510,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1292,Z5650,Z1292,Z1292⟩,⟨Z2240,(R (R (R Z7226 u18 18) u82 82) u122 122),Z2240,Z2240⟩,(R u127 Z3260 127)⟩,⟨⟨(R u68 Z390 68),(R (R Z4894 u48 48) u112 112),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1511,(R (R Z5865 u48 48) u112 112),Z1511,Z1511⟩,⟨(R u113 Z2529 113),(R (R Z7651 u92 92) u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3561⟩,⟨⟨(R u79 Z659 79),(R Z5108 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1796,Z6551,Z1796,Z1796⟩,(R u127 Z2834 127),Z3823⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R (R Z5414 u48 48) u86 86) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2016,(R (R Z7047 u18 18) u82 82),Z2016,Z2016⟩,(R (R Z3120 u92 92) u122 122),(R (R (R Z4108 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),(R (R Z4634 u48 48) u112 112),(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨Z1343,(R (R Z5713 u48 48) u112 112),Z1343,Z1343⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z7247 u18 18) u82 82) u122 122),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z4942 u76 76) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1538,(R Z6091 u116 116),Z1538,Z1538⟩,⟨(R u49 Z2547 49),Z7723,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3633⟩,⟨⟨Z705,(R (R Z5168 u48 48) u112 112),Z705,Z705⟩,⟨Z1820,Z6659,Z1820,Z1820⟩,(R u88 Z2900 88),Z3864⟩,⟨⟨Z1065,Z5509,Z1065,Z1065⟩,⟨Z2104,Z7132,Z2104,Z2104⟩,(R u127 Z3166 127),Z4186⟩⟩,⟨⟨⟨Z244,Z4706,Z244,Z244⟩,⟨Z1404,(R Z5771 u106 106),Z1404,Z1404⟩,⟨Z2343,(R (R Z7278 u18 18) u82 82),Z2343,Z2343⟩,Z3418⟩,⟨⟨(R Z510 u106 106),(R (R (R Z4987 u48 48) u76 76) u112 112),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z6186 u18 18) u82 82) u92 92),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2672 u20 20),(R Z7765 u122 122),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3692⟩,⟨⟨Z722,(R Z5340 u86 86),Z722,Z722⟩,⟨(R Z1894 u38 38),(R (R Z6902 u18 18) u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2981,Z3895⟩,⟨⟨(R u88 Z1165 88),Z5541,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2141,(R (R Z7171 u116 116) u122 122),Z2141,Z2141⟩,Z3217,(R Z4306 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4444 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1265,(R (R Z5604 u48 48) u112 112),Z1265,Z1265⟩,⟨Z2215,(R (R Z7200 u18 18) u82 82),Z2215,Z2215⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z334 79),(R (R Z4845 u48 48) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1497,(R Z5844 u106 106),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7411 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3506⟩,⟨⟨Z618,(R (R (R Z5053 u48 48) u76 76) u112 112),Z618,Z618⟩,⟨(R Z1734 u38 38),(R (R Z6227 u18 18) u82 82),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2781,Z3745⟩,⟨⟨(R u79 Z752 79),(R Z5380 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z7000 u122 122),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,Z3068,Z4046⟩⟩,⟨⟨⟨Z88,(R Z4526 u106 106),Z88,Z88⟩,⟨Z1300,Z5662,Z1300,Z1300⟩,⟨Z2245,(R (R (R Z7230 u18 18) u82 82) u92 92),Z2245,Z2245⟩,Z3264⟩,⟨⟨Z406,(R (R Z4900 u48 48) u112 112),Z406,Z406⟩,⟨Z1515,(R (R Z5887 u18 18) u82 82),Z1515,Z1515⟩,⟨(R u113 Z2533 113),(R Z7674 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3589⟩,⟨⟨Z688,(R Z5120 u106 106),Z688,Z688⟩,⟨Z1800,Z6571,Z1800,Z1800⟩,(R u127 Z2847 127),Z3830⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5427 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2025 u104 104),(R (R Z7051 u18 18) u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3124,Z4136⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4654 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1361,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1361,Z1361⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R Z7252 u18 18) u82 82),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,Z3320⟩,⟨⟨Z471,(R (R Z4950 u76 76) u86 86),Z471,Z471⟩,⟨(R Z1547 u86 86),Z6131,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2594,(R Z7729 u122 122),Z2594,Z2594⟩,Z3641⟩,⟨⟨Z710,(R (R Z5187 u48 48) u112 112),Z710,Z710⟩,⟨(R u40 Z1829 40),(R Z6679 u116 116),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u49 Z2917 49),Z3874⟩,⟨⟨(R Z1074 u86 86),(R (R Z5517 u48 48) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2122,Z7140,Z2122,Z2122⟩,Z3195,(R Z4262 u86 86)⟩⟩,⟨⟨⟨Z264,(R (R Z4714 u48 48) u112 112),Z264,Z264⟩,⟨Z1413,(R (R Z5784 u48 48) u112 112),Z1413,Z1413⟩,⟨Z2348,(R (R Z7283 u18 18) u82 82),Z2348,Z2348⟩,Z3434⟩,⟨⟨(R u15 Z519 15),(R Z5002 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1628 u24 24),(R (R Z6195 u18 18) u82 82),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2707 49),Z7804,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3701⟩,⟨⟨(R u15 Z730 15),(R Z5350 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1901 102),(R (R Z6907 u18 18) u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z2989,Z3994⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),Z5548,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2145,(R (R (R Z7177 u18 18) u82 82) u83 83),Z2145,Z2145⟩,(R Z3224 u122 122),Z4316⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24562 ok24562)
