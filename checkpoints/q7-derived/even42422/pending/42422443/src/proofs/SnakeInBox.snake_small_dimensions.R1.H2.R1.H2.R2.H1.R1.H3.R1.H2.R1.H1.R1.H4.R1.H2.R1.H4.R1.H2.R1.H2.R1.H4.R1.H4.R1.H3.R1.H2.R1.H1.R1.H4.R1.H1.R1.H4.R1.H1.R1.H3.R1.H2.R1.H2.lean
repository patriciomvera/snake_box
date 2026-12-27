import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s39845 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 9002956971651933814852) (lf 57349)) (node (lf 121506572230805) (lf 1008913531129298998) (lf 121506572230805) (lf 121506572230805)) (node (lf 8389107757) (lf 8855274924974350483510) (lf 8389107757) (lf 8389107757)) (node (lf 16040911015) (lf 909804095509331980) (lf 16040911015) (lf 16040911015))) (node (node (lf 1188963496839159812) (lf 3375425) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1499303) (lf 6641602564839673528336) (lf 1499303) (lf 1499303)) (node (lf 7315480589) (lf 1004411577950584844) (lf 7315480589) (lf 7315480589)) (node (lf 1135039063399366828) (lf 1044916484390223892) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1187857) (lf 3342697) (lf 1187857) (lf 1187857)) (node (lf 130853293572238) (lf 8264961083723387158552) (lf 130853293572238) (lf 130853293572238)) (node (lf 1761433) (lf 1004423675531460664) (lf 1761433) (lf 1761433)) (node (lf 139104933028021) (lf 15570108452) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12282159251) (lf 107212584943640) (lf 12282159251) (lf 12282159251)) (node (lf 11437512781245968597014) (lf 8855247897879028072492) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1843423) (lf 9002677715489687502856) (lf 1843423) (lf 1843423)) (node (lf 9298289549712696230074) (lf 1044936275599523896) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1335431) (lf 3293461) (lf 127556905664586) (lf 1335431)) (node (lf 221199) (lf 981897981551394894) (lf 221199) (lf 221199)) (node (lf 1728707) (lf 1116994970223018042) (lf 1728707) (lf 1728707)) (node (lf 16712016103) (lf 111060070252556) (lf 16712016103) (lf 16712016103))) (node (node (lf 2885902347) (lf 3342663) (lf 2885902347) (lf 2885902347)) (node (lf 1400875) (lf 8043591143241168617488) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 1004413777510744084) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211049) (lf 134150351650836) (lf 7584211049) (lf 7584211049))) (node (node (lf 5570453523) (lf 3187075) (lf 5570453523) (lf 5570453523)) (node (lf 102816619585683) (lf 9298239960631389061144) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139091) (lf 1004418178778546244) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130775) (lf 9002893904764476096550) (lf 16712130775) (lf 16712130775))) (node (node (lf 101715094462613) (lf 107212853379100) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825655861) (lf 8265069181109560524844) (lf 3825655861) (lf 3825655861)) (node (lf 843843) (lf 7748515291257270468616) (lf 843843) (lf 843843)) (node (lf 141304224719085) (lf 129754720993336) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483200005) (lf 3227941) (lf 134155988795496) (lf 2483200005)) (node (lf 2214830097) (lf 1135024766928781398) (lf 2214830097) (lf 2214830097)) (node (lf 15503843527) (lf 1135030259721961556) (lf 15503843527) (lf 15503843527)) (node (lf 16040960235) (lf 801722100888141844) (lf 16040960235) (lf 16040960235))) (node (node (lf 1946296333) (lf 3293523) (lf 1946296333) (lf 1946296333)) (node (lf 3020251149) (lf 1134986279256752144) (lf 3020251149) (lf 3020251149)) (node (lf 981902380672499858) (lf 122609640030244) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255332435) (lf 11945787428) (lf 8255332435) (lf 8255332435))) (node (node (lf 46731190542357) (lf 119859854393379) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325524299827) (lf 8264952078723155656732) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725987057755) (lf 1099000918181838922) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872528070710125199416) (lf 120957688315946) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1946378251) (lf 963877534184423468) (lf 1946378251) (lf 1946378251)) (node (lf 12416622745) (lf 9150593961442522431532) (lf 12416622745) (lf 12416622745)) (node (lf 1990851) (lf 666609713080860684) (lf 1990851) (lf 1990851)) (node (lf 14093889000144529899614) (lf 945866977925742652) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 9597689991) (lf 3195187) (lf 9597689991) (lf 9597689991)) (node (lf 303139) (lf 6641512492847125954576) (lf 303139) (lf 303139)) (node (lf 5302214667) (lf 1004410478170505224) (lf 5302214667) (lf 5302214667)) (node (lf 68727060930605) (lf 801722101559345172) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 774704907278172292) (lf 3375457) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 90673421238057828838834188) (lf 6862963498122637312024) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1761367) (lf 1004411579963850794) (lf 1761367) (lf 1761367)) (node (lf 68727597867109) (lf 129749620326436) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 6641530511650192507012) (lf 981874338628845584) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702591025331) (lf 1116978477548601372) (lf 134702591025331) (lf 134702591025331)) (node (lf 8389369885) (lf 5460866824533992112136) (lf 8389369885) (lf 8389369885)) (node (lf 2056315) (lf 7453376416366379712562) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 107214463991860) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816283967642) (lf 981883680853753908) (lf 102816283967642) (lf 102816283967642)) (node (lf 15638241477) (lf 8560054939110678544396) (lf 15638241477) (lf 15638241477)) (node (lf 1056893) (lf 108864805060676) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 90119) (lf 3178761) (lf 9003056050843736145988) (lf 90119)) (node (lf 121506840682637) (lf 1135014320695902262) (lf 121506840682637) (lf 121506840682637)) (node (lf 499769) (lf 1008906378532257846) (lf 499769) (lf 499769)) (node (lf 9076870068535266164902) (lf 1062926485121630220) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10268778631) (lf 3506497) (lf 10268778631) (lf 10268778631)) (node (lf 15503646887) (lf 774698306382430224) (lf 15503646887) (lf 15503646887)) (node (lf 7315628045) (lf 1004418175020449804) (lf 7315628045) (lf 7315628045)) (node (lf 7584211023) (lf 7748515297854340235284) (lf 7584211023) (lf 7584211023))) (node (node (lf 10035172900632860393480) (lf 3441009) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 925713) (lf 9150422813661565763608) (lf 925713) (lf 925713)) (node (lf 16711950489) (lf 122608834625596) (lf 16711950489) (lf 16711950489)) (node (lf 9298276040563618513076) (lf 1098993765584617508) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14429905047) (lf 1008913529116033048) (lf 14429905047) (lf 14429905047)) (node (lf 135802102669491) (lf 7600878308063751618604) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843297) (lf 990866690986508296) (lf 1843297) (lf 1843297)) (node (lf 68727732019261) (lf 107764488110136) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1597579) (lf 3490073) (lf 9002956974950468698186) (lf 1597579)) (node (lf 1319063) (lf 1117005970372755534) (lf 1319063) (lf 1319063)) (node (lf 11953940565910645915652) (lf 9150666026733141884986) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712016101) (lf 9002920912068589207564) (lf 16712016101) (lf 16712016101))) (node (node (lf 10403029131) (lf 3342667) (lf 10403029131) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 9297969740255699828752) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 63228026200147) (lf 1004423673115541524) (lf 63228026200147) (lf 63228026200147)) (node (lf 132507192107241) (lf 8560280123490093989908) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161191059) (lf 3391869) (lf 14161191059) (lf 14161191059)) (node (lf 6863008549520194945170) (lf 6862963500321660567580) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003542139035) (lf 1004413780866187334) (lf 138003542139035) (lf 138003542139035)) (node (lf 16577781975) (lf 127554489745446) (lf 16577781975) (lf 16577781975))) (node (node (lf 88520954912905) (lf 1080953531236483100) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120639543) (lf 1008900880974118956) (lf 8120639543) (lf 8120639543)) (node (lf 106994141370981130044981282) (lf 8707773004689676255240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345131228) (lf 8707854095871248138296) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10000343173) (lf 3162407) (lf 9003056058540317540434) (lf 10000343173)) (node (lf 270361) (lf 1117012567442522202) (lf 270361) (lf 270361)) (node (lf 8486466157489704943750) (lf 9150666042126304673878) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 9932406804) (lf 16040943819) (lf 16040943819))) (node (node (lf 80999653353768227677749252) (lf 3359063) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59927477723179) (lf 9150666003643397701648) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132995625029) (lf 1004396186532397094) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846332147) (lf 101159096746020) (lf 16846332147) (lf 16846332147))) (node (node (lf 46732801187861) (lf 774698303698001936) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538930286629) (lf 819740899725983772) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398294557) (lf 14967079004) (lf 51133398294557) (lf 51133398294557)) (node (lf 16712130793) (lf 828760191998033970) (lf 16712130793) (lf 16712130793))) (node (node (lf 6107127819) (lf 1080958476085461027) (lf 6107127819) (lf 6107127819)) (node (lf 1531963) (lf 9298276000423524368428) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 7748299120674179547148) (lf 7315726437) (lf 7315726437)) (node (lf 2105567) (lf 14093533244) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11208351879) (lf 3424565) (lf 11208351879) (lf 11208351879)) (node (lf 1368227) (lf 8855121781696298680336) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 14966390792) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091627) (lf 8707664924895688933396) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301739535) (lf 3490145) (lf 5301739535) (lf 5301739535)) (node (lf 129753983303820) (lf 8264916047727113371672) (lf 129753983303820) (lf 129753983303820)) (node (lf 12618104422856248573974) (lf 1004410480989077554) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528305913909) (lf 945863679390810148) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 810733704834072708) (lf 1080953530431176720) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134152768102578) (lf 9298140883638609985564) (lf 134152768102578) (lf 134152768102578)) (node (lf 139103322218653) (lf 7231754255613330292744) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615675) (lf 8560199075189475590194) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143888187405) (lf 1008913530995081268) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126002723126591642) (lf 8043744285419708792884) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1099008067021611204) (lf 97865930522636) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8657969249) (lf 8117477227315245695044) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 120959567364166) (lf 77978150488493595035746308)) (node (lf 990879889489084564) (lf 981891933633462330) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1597507) (lf 9298122883533751631926) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044900) (lf 7748515293456293724172) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10268778629) (lf 3195205) (lf 10268778629) (lf 10268778629)) (node (lf 15637733513) (lf 8855211853688846254096) (lf 15637733513) (lf 15637733513)) (node (lf 1695823) (lf 1099000914021089292) (lf 1695823) (lf 1695823)) (node (lf 1974511) (lf 9002893894868871446548) (lf 1974511) (lf 1974511))) (node (node (lf 720655664502898824) (lf 3277173) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 92487031301390908245950482) (lf 981868287690965016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133398278219) (lf 122609640030268) (lf 51133398278219) (lf 51133398278219)) (node (lf 1135043461982748852) (lf 1062977062656868388) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 18143619751945) (lf 1116999920173121560) (lf 18143619751945) (lf 18143619751945)) (node (lf 135801968418983) (lf 8264961094718503436332) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585337444088922144) (lf 8117333079141820743688) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 114852675792889672658419804) (lf 9002893914660080746552) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1089541) (lf 3490077) (lf 120960372670546) (lf 1089541)) (node (lf 1269903) (lf 123158389325908) (lf 1269903) (lf 1269903)) (node (lf 47834057990151) (lf 1008919572671791182) (lf 47834057990151) (lf 47834057990151)) (node (lf 16712081641) (lf 129751768203276) (lf 16712081641) (lf 16712081641))) (node (node (lf 13624270987) (lf 3359055) (lf 13624270987) (lf 13624270987)) (node (lf 102815948431499) (lf 9297978747454954586128) (lf 102815948431499) (lf 102815948431499)) (node (lf 102158438002440724053245970) (lf 122607492284452) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507124990184) (lf 9003056024455457079316) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14161240211) (lf 3539325) (lf 14161240211) (lf 14161240211)) (node (lf 8929061901273685835922) (lf 8264916049926136627228) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 1004423676470984774) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2039929) (lf 97867943788586) (lf 2039929) (lf 2039929))) (node (node (lf 10268876937) (lf 878300894926897196) (lf 10268876937) (lf 10268876937)) (node (lf 66524279119897) (lf 8265105209906579554348) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876163) (lf 129751499767816) (lf 1876163) (lf 1876163)) (node (lf 1139548161054703836) (lf 945863679390810172) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13221666949) (lf 3162411) (lf 13221666949) (lf 13221666949)) (node (lf 794657) (lf 1117015865977405536) (lf 794657) (lf 794657)) (node (lf 1630345) (lf 9298240000213807661152) (lf 1630345) (lf 1630345)) (node (lf 15772246187) (lf 1098959680723779604) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321394720901) (lf 3490135) (lf 86321394720901) (lf 86321394720901)) (node (lf 7315234853) (lf 6715317487938654404632) (lf 7315234853) (lf 7315234853)) (node (lf 46734814781461) (lf 1004410480183771174) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 990893079265738788) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840616371454885892) (lf 878300893047848976) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64325255864357) (lf 837755298235498524) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725987057749) (lf 15839518828) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303956283577) (lf 909824986230259762) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361547) (lf 1116987273641295907) (lf 10537361547) (lf 10537361547)) (node (lf 32439015923739) (lf 837768492375031860) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852630117) (lf 828739301008506892) (lf 7852630117) (lf 7852630117)) (node (lf 2023663) (lf 16375513148) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13356032135) (lf 3522871) (lf 13356032135) (lf 13356032135)) (node (lf 10773348927599370608674) (lf 6641530507245635469328) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1053955576127045770) (lf 1099000913752653832) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507057823917) (lf 101165002326036) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731956871) (lf 3195235) (lf 9731956871) (lf 9731956871)) (node (lf 11476983951) (lf 6715425574329711493144) (lf 11476983951) (lf 11476983951)) (node (lf 16577650887) (lf 14966734898) (lf 16577650887) (lf 16577650887)) (node (lf 112434676557187077582258228) (lf 1098986069003108388) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1677910023) (lf 1135014318145765392) (lf 1677910023) (lf 1677910023)) (node (lf 134152768102548) (lf 9298239962830412316700) (lf 134152768102548) (lf 134152768102548)) (node (lf 1135030266232520860) (lf 8707493781512778776584) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599019) (lf 129754318340146) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569877) (lf 1116991671687995444) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107771) (lf 9150566944242804670516) (lf 8389107771) (lf 8389107771)) (node (lf 7047274567) (lf 7453313345080875483148) (lf 7047274567) (lf 7047274567)) (node (lf 17249050865) (lf 115461874925636) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1335429) (lf 3457297) (lf 8560280150977884684358) (lf 1335429)) (node (lf 270363) (lf 1116999922454822970) (lf 270363) (lf 270363)) (node (lf 680003) (lf 9298239977124063477814) (lf 680003) (lf 680003)) (node (lf 1621361844068098150) (lf 9002893890470824935436) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1187977) (lf 3162439) (lf 1187977) (lf 1187977)) (node (lf 15570616456) (lf 6862999522521609830416) (lf 15570616456) (lf 15570616456)) (node (lf 113813078204559) (lf 1004403881905946644) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958119) (lf 115458653700116) (lf 1958119) (lf 1958119))) (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (node (lf 133602945179827) (lf 9150566928849641881624) (lf 133602945179827) (lf 133602945179827)) (node (lf 104575551798932480008470554) (lf 1004411581708681284) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 7986896951) (lf 11140562982) (lf 7986896951) (lf 7986896951))) (node (node (lf 10330428896601853558792) (lf 878300893853155356) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1107986675685277846) (lf 8264979109117012951084) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 843877) (lf 101164197019656) (lf 843877) (lf 843877)) (node (lf 114852675792886373586534460) (lf 8707773031077955321912) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4630585349) (lf 3490079) (lf 127558113624156) (lf 4630585349)) (node (lf 1826959) (lf 981902379597906006) (lf 1826959) (lf 1826959)) (node (lf 12027736546106338197510) (lf 1008926169741606996) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742795) (lf 8707854071681992327180) (lf 7315742795) (lf 7315742795))) (node (node (lf 7453250302387237781643) (lf 3539279) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8633913990596238000266) (lf 981863889644453904) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410953375891) (lf 122608834625572) (lf 120410953375891) (lf 120410953375891)) (node (lf 1990771) (lf 1062942977795899428) (lf 1990771) (lf 1990771))) (node (node (lf 15944596496403) (lf 3441023) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339638579221) (lf 6715425576528734748700) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956382669815962) (lf 14966931530) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872528070710259515496) (lf 107763548586026) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12416393353) (lf 878301994438541356) (lf 12416393353) (lf 12416393353)) (node (lf 136901614297269) (lf 8265123224305089069100) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892547) (lf 8560280116893024223240) (lf 1892547) (lf 1892547)) (node (lf 1056879) (lf 909835981346619452) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1543577607) (lf 3457325) (lf 1543577607) (lf 1543577607)) (node (lf 10805780625) (lf 1135039060579942512) (lf 10805780625) (lf 10805780625)) (node (lf 1908873) (lf 122604673597448) (lf 1908873) (lf 1908873)) (node (lf 7584194667) (lf 9002758786880050085908) (lf 7584194667) (lf 7584194667))) (node (node (lf 6346382602072256233604) (lf 3473755) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 33538124849165) (lf 9150287705672744402968) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327672045589) (lf 1004418176765280294) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056519836713138) (lf 111055640952868) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321931657349) (lf 878304191582781456) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325524299797) (lf 9297996768450533867548) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725987057693) (lf 1062972121699680338) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018089) (lf 1062947375842558002) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698111123) (lf 1135014320024813612) (lf 14698111123) (lf 14698111123)) (node (lf 11585104750433446281242) (lf 9150422829054728552500) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 7852564517) (lf 91268860657676) (lf 7852564517) (lf 7852564517)) (node (lf 2105473) (lf 1062970465587003452) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9739988966106397196292) (lf 3506491) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368103) (lf 8264843985735028801552) (lf 1368103) (lf 1368103)) (node (lf 7315480645) (lf 1004400582834143244) (lf 7315480645) (lf 7315480645)) (node (lf 9298240007368016167084) (lf 882786895388966932) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13892706443) (lf 3342691) (lf 13892706443) (lf 13892706443)) (node (lf 11409866894) (lf 9150395792063801491480) (lf 11409866894) (lf 11409866894)) (node (lf 9076798001593970114710) (lf 1004411580903374904) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028083) (lf 990902974870536228) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10268893331) (lf 878300893584719896) (lf 10268893331) (lf 10268893331)) (node (lf 65424633258023) (lf 810742496564248620) (lf 65424633258023) (lf 65424633258023)) (node (lf 794719) (lf 7231790284410349322248) (lf 794719) (lf 794719)) (node (lf 16846315707) (lf 909828284765143096) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280076) (lf 927848737836482614) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094074925) (lf 9298167918430513791028) (lf 4094074925) (lf 4094074925)) (node (lf 16040927463) (lf 8560117989505461846028) (lf 16040927463) (lf 16040927463)) (node (lf 1157563659344281824) (lf 134153572876356) (lf 1157563659344281824) (lf 1157563659344281824)))))) (node (node (node (node (node (lf 90117) (lf 3227907) (lf 8707854102468317904964) (lf 90117)) (node (lf 121506572230797) (lf 1080963977066709046) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389107741) (lf 9150422830154240180278) (lf 8389107741) (lf 8389107741)) (node (lf 16577781959) (lf 9395732492) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731907719) (lf 3408193) (lf 9731907719) (lf 9731907719)) (node (lf 1368199) (lf 6715389541134645952528) (lf 1368199) (lf 1368199)) (node (lf 7315628101) (lf 1004413776973873164) (lf 7315628101) (lf 7315628101)) (node (lf 1957999) (lf 1062930883168141332) (lf 1957999) (lf 1957999))) (node (node (lf 1140973577) (lf 3178861) (lf 1140973577) (lf 1140973577)) (node (lf 368657) (lf 8855256894083166552088) (lf 368657) (lf 368657)) (node (lf 16711868569) (lf 1062972119954849848) (lf 16711868569) (lf 16711868569)) (node (lf 136905641205941) (lf 15838576676) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14429642899) (lf 963859940656201752) (lf 14429642899) (lf 14429642899)) (node (lf 11437512780695877238806) (lf 9150395803058917769260) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827035) (lf 74770817515528) (lf 1827035) (lf 1827035)) (node (lf 2072701) (lf 1062950674377441336) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597575) (lf 3326229) (lf 129755928952906) (lf 1597575)) (node (lf 188431) (lf 1008919579315667022) (lf 188431) (lf 188431)) (node (lf 1613893) (lf 1135009369000935482) (lf 1613893) (lf 1613893)) (node (lf 16712016103) (lf 8117477196528920117260) (lf 16712016103) (lf 16712016103))) (node (node (lf 5033385995) (lf 3162443) (lf 5033385995) (lf 5033385995)) (node (lf 10994520700901422022666) (lf 8264952072126085890064) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1728595) (lf 9932890132) (lf 1728595) (lf 1728595)) (node (lf 7584194665) (lf 8117513229723985657876) (lf 7584194665) (lf 7584194665))) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 133603213631667) (lf 9298275989428408090648) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439131) (lf 1004423676336767044) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130743) (lf 108862791794726) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893333) (lf 963877533110681628) (lf 10268893333) (lf 10268893333)) (node (lf 31339772813337) (lf 8855364991469339918380) (lf 31339772813337) (lf 31339772813337)) (node (lf 843811) (lf 8117450172732132589576) (lf 843811) (lf 843811)) (node (lf 141304224719069) (lf 134152767569976) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4630683653) (lf 3260709) (lf 134156257230956) (lf 4630683653)) (node (lf 270365) (lf 1008926176385433690) (lf 270365) (lf 270365)) (node (lf 13893165191) (lf 1117024657037197396) (lf 13893165191) (lf 13893165191)) (node (lf 16846266603) (lf 828743699055018004) (lf 16846266603) (lf 16846266603))) (node (node (lf 3020038157) (lf 3342675) (lf 3020038157) (lf 3020038157)) (node (lf 7315234859) (lf 8855401004873196158992) (lf 7315234859) (lf 7315234859)) (node (lf 1089988771729391762) (lf 122610311200804) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255332403) (lf 990889780730806308) (lf 8255332403) (lf 8255332403))) (node (node (lf 29138736029701) (lf 878285499884830736) (lf 29138736029701) (lf 29138736029701)) (node (lf 29140480991253) (lf 8855247889082935050268) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332555816989) (lf 14093639762) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905775554793) (lf 127554758180906) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959660571) (lf 981891932693938220) (lf 3959660571) (lf 3959660571)) (node (lf 16711622837) (lf 9298167914032467279916) (lf 16711622837) (lf 16711622837)) (node (lf 1990819) (lf 666609714691473420) (lf 1990819) (lf 1990819)) (node (lf 2105595) (lf 990902974870536252) (lf 2105595) (lf 2105595)))) (node (node (node (lf 10134560903) (lf 3227955) (lf 10134560903) (lf 10134560903)) (node (lf 319523) (lf 6715299469142098378768) (lf 319523) (lf 319523)) (node (lf 58829979639883) (lf 1004411577682149384) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194605) (lf 7231925398996240449556) (lf 7584194605) (lf 7584194605))) (node (node (lf 774704907479523460) (lf 3408225) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 130303739125901) (lf 774702704428941336) (lf 130303739125901) (lf 130303739125901)) (node (lf 65426781003847) (lf 11409285162) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867093) (lf 134148203708452) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 702645114753925252) (lf 981891930814890000) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 134702322573461) (lf 1134992876326518812) (lf 134702322573461) (lf 134702322573461)) (node (lf 139103322218715) (lf 630578717038575624) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615731) (lf 108863597101106) (lf 8389615731) (lf 8389615731))) (node (node (lf 1286173) (lf 963877534721294388) (lf 1286173) (lf 1286173)) (node (lf 137451504287914) (lf 1008905279020630068) (lf 137451504287914) (lf 137451504287914)) (node (lf 16443613413) (lf 8707628891700623392780) (lf 16443613413) (lf 16443613413)) (node (lf 8658034801) (lf 7748524331441874059332) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 155655) (lf 3211529) (lf 9003074065242245660740) (lf 155655)) (node (lf 121506572181645) (lf 927848738104918074) (lf 121506572181645) (lf 121506572181645)) (node (lf 499745) (lf 1080963973643927606) (lf 499745) (lf 499745)) (node (lf 1908841) (lf 1098955282677465100) (lf 1908841) (lf 1908841))) (node (node (lf 1122439) (lf 3522881) (lf 1122439) (lf 1122439)) (node (lf 15503646887) (lf 7895981161854204739600) (lf 15503646887) (lf 15503646887)) (node (lf 1495245658788495372) (lf 1004423672578670604) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16175194347) (lf 8117450179329202356244) (lf 16175194347) (lf 16175194347))) (node (node (lf 79724190736521) (lf 3457393) (lf 79724190736521) (lf 79724190736521)) (node (lf 167133283975184) (lf 9297996766251510611992) (lf 167133283975184) (lf 167133283975184)) (node (lf 2039961) (lf 122609103093820) (lf 2039961) (lf 2039961)) (node (lf 1135043461982863540) (lf 1044956066809085988) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 7896026202252887867526) (lf 1080953530968047640) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 819749695819005996) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585337444088922204) (lf 8707610875103090622472) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 68727329366109) (lf 7748515317645549535288) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1335443) (lf 3244315) (lf 8707854105766852788298) (lf 1335443)) (node (lf 1319055) (lf 1135020368882270286) (lf 1319055) (lf 1319055)) (node (lf 15369543813) (lf 9298239979323086733370) (lf 15369543813) (lf 15369543813)) (node (lf 16712016101) (lf 115458116829196) (lf 16712016101) (lf 16712016101))) (node (node (lf 11476770955) (lf 3375437) (lf 11476770955) (lf 11476770955)) (node (lf 12550774955) (lf 819734302656217104) (lf 12550774955) (lf 12550774955)) (node (lf 63227757748243) (lf 1062972117538930708) (lf 63227757748243) (lf 63227757748243)) (node (lf 141303419347177) (lf 8707854076080038838292) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (node (lf 8929061901273753084066) (lf 774704903452196892) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 138003407855819) (lf 13288333382) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577781943) (lf 129753513033766) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715631349909) (lf 1080971123422527516) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524279136281) (lf 1080958476085788716) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892581) (lf 115457848393736) (lf 1892581) (lf 1892581)) (node (lf 1153060609606975724) (lf 9003002001051137835064) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 9003074078436385194076) (lf 13221568645)) (node (lf 6509830169) (lf 1135026965952036954) (lf 6509830169) (lf 6509830169)) (node (lf 1630405) (lf 9298239994716249522262) (lf 1630405) (lf 1630405)) (node (lf 16040943787) (lf 945837291111481364) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720907) (lf 3408215) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403964941) (lf 9298239956233342550032) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672045651) (lf 1004400584578973734) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662547) (lf 882806686598234148) (lf 16443662547) (lf 16443662547))) (node (node (lf 83417800140907063963435012) (lf 774708755769425936) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538930286613) (lf 8855256896282189807644) (lf 33538930286613) (lf 33538930286613)) (node (lf 8389369947) (lf 15570108511) (lf 8389369947) (lf 8389369947)) (node (lf 16712130745) (lf 101167015591986) (lf 16712130745) (lf 16712130745))) (node (node (lf 6107389979) (lf 1080958479508570156) (lf 6107389979) (lf 6107389979)) (node (lf 33539064487979) (lf 819754093865517108) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852597349) (lf 8707529812508821061644) (lf 7852597349) (lf 7852597349)) (node (lf 2056439) (lf 14764703804) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 13355835527) (lf 13355835527)) (node (lf 1400995) (lf 9150269686876188377104) (lf 1400995) (lf 1400995)) (node (lf 120410416439435) (lf 1004418174752014344) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507057873069) (lf 9002812830075578630164) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5301723147) (lf 3514795) (lf 5301723147) (lf 5301723147)) (node (lf 129753983303820) (lf 8855211858086892765208) (lf 129753983303820) (lf 129753983303820)) (node (lf 14430134471) (lf 1004411580500721714) (lf 14430134471) (lf 14430134471)) (node (lf 68727329169461) (lf 990899676335603748) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 810733705035423876) (lf 1080971122617221136) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1098979476296319124) (lf 8855446047466539712540) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138553499295962) (lf 76974940848136) (lf 138553499295962) (lf 138553499295962)) (node (lf 8255135803) (lf 115460666966066) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537319477261) (lf 1080971125033140276) (lf 33537319477261) (lf 33537319477261)) (node (lf 4094124085) (lf 8855401024664405458996) (lf 4094124085) (lf 4094124085)) (node (lf 1892455) (lf 828739301277106188) (lf 1892455) (lf 1892455)) (node (lf 1056881) (lf 8560199085085080240196) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 127556637229126) (lf 1106053)) (node (lf 990879889489084556) (lf 1008913531397734458) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 565315) (lf 8855446061760190873654) (lf 565315) (lf 565315)) (node (lf 13282196226605860044900) (lf 8117450174931155845132) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1122437) (lf 3260741) (lf 1122437) (lf 1122437)) (node (lf 15637880969) (lf 9150359758868735950864) (lf 15637880969) (lf 15637880969)) (node (lf 12322920488879339946054) (lf 122605478903828) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040943823) (lf 108861583835156) (lf 16040943823) (lf 16040943823))) (node (node (lf 79724123619464) (lf 3309941) (lf 79724123619464) (lf 79724123619464)) (node (lf 92487031319405306755432466) (lf 1008889885857841176) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 67626072694859) (lf 122610311200828) (lf 67626072694859) (lf 67626072694859)) (node (lf 2023543) (lf 1099005860212703268) (lf 2023543) (lf 2023543))) (node (node (lf 31337759285257) (lf 1135014318682636312) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968320663) (lf 8855256905078282829868) (lf 135801968320663) (lf 135801968320663)) (node (lf 17248821469) (lf 8707628889501600137224) (lf 17248821469) (lf 17248821469)) (node (lf 114852675792889672658419772) (lf 108863999754296) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 872488965) (lf 3522845) (lf 127557442535506) (lf 872488965)) (node (lf 1826971) (lf 131954482479188) (lf 1826971) (lf 1826971)) (node (lf 56630151012359) (lf 1080977167783460942) (lf 56630151012359) (lf 56630151012359)) (node (lf 1974505) (lf 134149814779916) (lf 1974505) (lf 1974505))) (node (node (lf 11476885643) (lf 3440975) (lf 11476885643) (lf 11476885643)) (node (lf 129205167038635) (lf 837748701165731856) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438020455122562727954) (lf 122607894986788) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663541484) (lf 11140382756) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161436819) (lf 3359103) (lf 14161436819) (lf 14161436819)) (node (lf 1482805) (lf 8855211860285916020764) (lf 1482805) (lf 1482805)) (node (lf 8191345281055680184474) (lf 1062972120894373958) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528440393833) (lf 101166478721066) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416393365) (lf 819749693805658147) (lf 12416393365) (lf 12416393365)) (node (lf 8120639513) (lf 8855401020266358947884) (lf 8120639513) (lf 8120639513)) (node (lf 1876131) (lf 134149546344456) (lf 1876131) (lf 1876131)) (node (lf 1153060609204256988) (lf 990899676335603772) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 882786900221427845) (lf 3244331) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 10805813401) (lf 1135030264486920288) (lf 10805813401) (lf 10805813401)) (node (lf 15637995657) (lf 9298276037806919712880) (lf 15637995657) (lf 15637995657)) (node (lf 9224444023324234301610) (lf 7231871355800711905300) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95117487743109) (lf 3359067) (lf 95117487743109) (lf 95117487743109)) (node (lf 4094009357) (lf 6862891440528599253016) (lf 4094009357) (lf 4094009357)) (node (lf 64327135158293) (lf 1004411579695415334) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315731) (lf 1098979471933243428) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321931657363) (lf 819744752043212816) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325255864341) (lf 8264979100320919928860) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332555767837) (lf 16375513183) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712114409) (lf 11945869362) (lf 16712114409) (lf 16712114409))) (node (node (lf 12550643867) (lf 1116987276527599660) (lf 12550643867) (lf 12550643867)) (node (lf 67623924949035) (lf 7896044232040197341236) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693637) (lf 76969840771084) (lf 7315693637) (lf 7315693637)) (node (lf 2023647) (lf 990907372917112892) (lf 2023647) (lf 2023647)))) (node (node (node (lf 7305658333200028598407) (lf 3359035) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10773348923200854310916) (lf 6715317483540607893520) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053962173196812426) (lf 1004384090159480844) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104396091565) (lf 7748461254658811691028) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1187983) (lf 3228003) (lf 1187983) (lf 1187983)) (node (lf 16040419495) (lf 6862999526919656341528) (lf 16040419495) (lf 16040419495)) (node (lf 14430036119) (lf 1099000916571226162) (lf 14430036119) (lf 14430036119)) (node (lf 112434528969722038816768052) (lf 13288128548) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3691192343) (lf 878287699444989976) (lf 3691192343) (lf 3691192343)) (node (lf 1499191) (lf 9298275991627431346204) (lf 1499191) (lf 1499191)) (node (lf 138553297944732) (lf 666607514057605128) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980599003) (lf 134152364916786) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569869) (lf 1116999922052169780) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504349) (lf 9298140896832749518900) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047274535) (lf 101164465455116) (lf 7047274535) (lf 7047274535)) (node (lf 17249050849) (lf 120959433146436) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1597573) (lf 3490065) (lf 9003002008747719229510) (lf 1597573)) (node (lf 270359) (lf 1135014320964337722) (lf 270359) (lf 270359)) (node (lf 1614019) (lf 8043708259921224646714) (lf 1614019) (lf 1614019)) (node (lf 1621361844068098148) (lf 108861046964236) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1253513) (lf 3211591) (lf 1253513) (lf 1253513)) (node (lf 127555698213000) (lf 7600869285471334072336) (lf 127555698213000) (lf 127555698213000)) (node (lf 1071978770998051014) (lf 122605479100436) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1958095) (lf 120956211920916) (lf 1958095) (lf 1958095))) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 102816485367955) (lf 8855446045267516456984) (lf 102816485367955) (lf 102816485367955)) (node (lf 104576584825608357357961242) (lf 1004413780731969604) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986667575) (lf 1098969576328626214) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330428900450345598984) (lf 878301993364799516) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1107986675685179542) (lf 8855274919476792344620) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 942181) (lf 9127297032) (lf 942181) (lf 942181)) (node (lf 139105067245805) (lf 115461069619256) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1409392645) (lf 3522847) (lf 129757136912476) (lf 1409392645)) (node (lf 999887088542466190) (lf 1008923977362178134) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12027736550504384708614) (lf 1080983764853276756) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742763) (lf 9003001976861882023948) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 3162451) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 1008885487811330064) (lf 1417261) (lf 1417261)) (node (lf 133605092909203) (lf 122609103093796) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255348851) (lf 828760191729549348) (lf 8255348851) (lf 8255348851))) (node (node (lf 46730922074131) (lf 3473791) (lf 46730922074131) (lf 46730922074131)) (node (lf 64325255864371) (lf 6862999529118679597084) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810525) (lf 1004418179181199434) (lf 1810525) (lf 1810525)) (node (lf 13872528070710259515448) (lf 8560172049193664806954) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6789122479188201341064) (lf 878304193461829676) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639129) (lf 8855419034664868462636) (lf 12416639129) (lf 12416639129)) (node (lf 1990891) (lf 8707854069482969071624) (lf 1990891) (lf 1990891)) (node (lf 1007735) (lf 13288128572) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2617319431) (lf 3178801) (lf 2617319431) (lf 2617319431)) (node (lf 15100813465) (lf 1135043458626453624) (lf 15100813465) (lf 15100813465)) (node (lf 127556637982856) (lf 1004393985495842824) (lf 127556637982856) (lf 127556637982856)) (node (lf 8389501035) (lf 93468420816916) (lf 8389501035) (lf 8389501035))) (node (node (lf 702640716170477700) (lf 3490139) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 59927477723173) (lf 9297861658262689251352) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327135043605) (lf 1004423674323501094) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 491556) (lf 2007157) (lf 2007157))) (node (node (lf 99516339658901) (lf 927831143100301328) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987297813) (lf 981870486714220572) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369941) (lf 1099000918718709842) (lf 8389369941) (lf 8389369941)) (node (lf 17249018041) (lf 1098976173398392882) (lf 17249018041) (lf 17249018041))) (node (node (lf 12550627467) (lf 878301994975412276) (lf 12550627467) (lf 12550627467)) (node (lf 11585104750433446215706) (lf 9297996781644673400884) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 6778560549) (lf 6789167508031340363788) (lf 6778560549) (lf 6778560549)) (node (lf 8658067577) (lf 1098999263142838332) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1188959098322862084) (lf 3522875) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1324087979878400006) (lf 8855139796094808195088) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 5033730061) (lf 1004403881369075724) (lf 5033730061) (lf 5033730061)) (node (lf 1080994218402152620) (lf 909808493555843092) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1171591) (lf 3178857) (lf 1171591) (lf 1171591)) (node (lf 15973302438) (lf 9297969744653746339864) (lf 15973302438) (lf 15973302438)) (node (lf 1843415) (lf 12348809272) (lf 1843415) (lf 1843415)) (node (lf 136905641320629) (lf 1062960569982205988) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10268893319) (lf 878301993096364056) (lf 10268893319) (lf 10268893319)) (node (lf 11437233557518980268054) (lf 7896017206044386557996) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 778331) (lf 81372987424776) (lf 778331) (lf 778331)) (node (lf 16846250203) (lf 12348522552) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663780156267462668) (lf 107214598209590) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074909) (lf 9150666023434607001652) (lf 4094074909) (lf 4094074909)) (node (lf 16577798375) (lf 8707691942095406694412) (lf 16577798375) (lf 16577798375)) (node (lf 3162371) (lf 8117513256112264724548) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 9003002007648207601732) (lf 155653)) (node (lf 88521223348365) (lf 1080971125167358006) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570745373) (lf 9297996782744185028662) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577781927) (lf 945832893065166860) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731907719) (lf 3440961) (lf 9731907719) (lf 9731907719)) (node (lf 1892519) (lf 6862963493724590800912) (lf 1892519) (lf 1892519)) (node (lf 6241689613) (lf 9396019212) (lf 6241689613) (lf 6241689613)) (node (lf 7584211051) (lf 1098959680723976212) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140957193) (lf 3244397) (lf 1140957193) (lf 1140957193)) (node (lf 925741) (lf 9150404799263056248856) (lf 925741) (lf 925741)) (node (lf 2040033) (lf 1099000916973879352) (lf 2040033) (lf 2040033)) (node (lf 139104664461493) (lf 16375513124) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282159239) (lf 963877532842246168) (lf 12282159239) (lf 12282159239)) (node (lf 101717107957927) (lf 9297969755648862617644) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 882780298319003656) (lf 1827031) (lf 1827031)) (node (lf 68727732084845) (lf 1098979471933276216) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1204363) (lf 3375385) (lf 134153975529546) (lf 1204363)) (node (lf 10551960966120767406094) (lf 1080977171206242382) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 6778691653) (lf 9298140900131284402234) (lf 6778691653) (lf 6778691653)) (node (lf 1908967) (lf 8560199054298754662412) (lf 1908967) (lf 1908967))) (node (node (lf 5033517067) (lf 3244363) (lf 5033517067) (lf 5033517067)) (node (lf 10994736881380184383522) (lf 8855247882485865283600) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 50033618231379) (lf 14966489108) (lf 50033618231379) (lf 50033618231379)) (node (lf 8657969257) (lf 8560235087493820203028) (lf 8657969257) (lf 8657969257))) (node (node (lf 10403094675) (lf 3244411) (lf 10403094675) (lf 10403094675)) (node (lf 133602945163411) (lf 6641602571436743295004) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003542139083) (lf 1062972120760156228) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577880279) (lf 111061815083046) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094462601) (lf 981891931620196380) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524279136309) (lf 9150512896649229615148) (lf 66524279136309) (lf 66524279136309)) (node (lf 942187) (lf 9002893888271801679880) (lf 942187) (lf 942187)) (node (lf 141304224653533) (lf 8117513249515194957880) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 8707854110164899299410) (lf 4630814725)) (node (lf 6509830173) (lf 1080983768276009050) (lf 6509830173) (lf 6509830173)) (node (lf 15503909063) (lf 1135039055815114836) (lf 15503909063) (lf 15503909063)) (node (lf 15906726091) (lf 81367887282196) (lf 15906726091) (lf 15906726091))) (node (node (lf 1946263557) (lf 3391829) (lf 1946263557) (lf 1946263557)) (node (lf 33538124898341) (lf 9298122862643030704144) (lf 33538124898341) (lf 33538124898341)) (node (lf 1089990970752647314) (lf 129757338239012) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7718199347) (lf 1044932977064558628) (lf 7718199347) (lf 7718199347))) (node (node (lf 46730922074117) (lf 734172510832263184) (lf 46730922074117) (lf 46730922074117)) (node (lf 64324987412517) (lf 9150395794262824747036) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241869909) (lf 14966997074) (lf 6241869909) (lf 6241869909)) (node (lf 16712130805) (lf 129753781469226) (lf 16712130805) (lf 16712130805))) (node (node (lf 6107144219) (lf 1008900885470511148) (lf 6107144219) (lf 6107144219)) (node (lf 16711622809) (lf 9150666019036560490540) (lf 16711622809) (lf 16711622809)) (node (lf 8929278100447367282850) (lf 7231790286609372577804) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105591) (lf 1062960569982206012) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11208302727) (lf 3277107) (lf 11208302727) (lf 11208302727)) (node (lf 352291) (lf 684626313834856464) (lf 352291) (lf 352291)) (node (lf 58829174300683) (lf 1004413776705437704) (lf 58829174300683) (lf 58829174300683)) (node (lf 8389500973) (lf 97866467393556) (lf 8389500973) (lf 8389500973))) (node (node (lf 1171471) (lf 3440993) (lf 1171471) (lf 1171471)) (node (lf 11611226252) (lf 7895981166252251250712) (lf 11611226252) (lf 11611226252)) (node (lf 12617996332616565440534) (lf 1004403883919212594) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727597867061) (lf 909834881834975268) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 810733705035423890) (lf 1008895936393117712) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 134702591025301) (lf 8855401011470265925660) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709890977949) (lf 6789032397843495747592) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389615723) (lf 8117459203021131530290) (lf 8389615723) (lf 8389615723))) (node (node (lf 15944730714125) (lf 981883680853491747) (lf 15944730714125) (lf 15944730714125)) (node (lf 137451504287898) (lf 1080962874132299828) (lf 137451504287898) (lf 137451504287898)) (node (lf 15906676933) (lf 6789203536828359393292) (lf 15906676933) (lf 15906676933)) (node (lf 8658034785) (lf 111063828348996) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 286727) (lf 3260681) (lf 111063962566726) (lf 286727)) (node (lf 720662262378037388) (lf 107214866645050) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1056829) (lf 1116992771199762486) (lf 1056829) (lf 1056829)) (node (lf 66528037642343) (lf 7453367388276404027404) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731907717) (lf 3547567) (lf 9731907717) (lf 9731907717)) (node (lf 12416508041) (lf 8043555114444149587984) (lf 12416508041) (lf 12416508041)) (node (lf 1495254456089526284) (lf 1044957718492545036) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16175194343) (lf 8560172037099036901396) (lf 16175194343) (lf 16175194343))) (node (node (lf 88520417976457) (lf 3482023) (lf 88520417976457) (lf 88520417976457)) (node (lf 1466419) (lf 927825091759816728) (lf 1466419) (lf 1466419)) (node (lf 136354475983000) (lf 778300) (lf 136354475983000) (lf 136354475983000)) (node (lf 1117027414004498612) (lf 1062970465587003428) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1253401) (lf 1080971123154092056) (lf 1253401) (lf 1253401)) (node (lf 135802102669479) (lf 7896026213243641315372) (lf 135802102669479) (lf 135802102669479)) (node (lf 12987084341976450695200) (lf 7453250292487068925960) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329366077) (lf 8117450199120411656248) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1597587) (lf 3375389) (lf 9003002010946742485066) (lf 1597587)) (node (lf 1826977) (lf 117660831105108) (lf 1826977) (lf 1826977)) (node (lf 125357547602052) (lf 9298276008120105762874) (lf 125357547602052) (lf 125357547602052)) (node (lf 1908965) (lf 120955675049996) (lf 1908965) (lf 1908965))) (node (node (lf 13624254603) (lf 3391821) (lf 13624254603) (lf 13624254603)) (node (lf 11611234443) (lf 8855256889685120040976) (lf 11611234443) (lf 11611234443)) (node (lf 102158438020456222141603906) (lf 1099000914557960212) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153054011731837160) (lf 9003001981259928535060) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161207443) (lf 3441021) (lf 14161207443) (lf 14161207443)) (node (lf 8929043885775664726162) (lf 7895981168451274506268) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 120410684874907) (lf 14966898758) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577650871) (lf 134151559610406) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805780629) (lf 1116999920441557020) (lf 10805780629) (lf 10805780629)) (node (lf 3825639449) (lf 1116987273641623596) (lf 3825639449) (lf 3825639449)) (node (lf 1925349) (lf 120955406614536) (lf 1925349) (lf 1925349)) (node (lf 1153060609606975708) (lf 909834881834975292) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 10000375941) (lf 3260711) (lf 9003074085033454960744) (lf 10000375941)) (node (lf 270353) (lf 1080987066810892384) (lf 270353) (lf 270353)) (node (lf 13356277897) (lf 9298167939321234718810) (lf 13356277897) (lf 13356277897)) (node (lf 16846250187) (lf 990873288056274964) (lf 16846250187) (lf 16846250187))) (node (node (lf 95117487743115) (lf 3424599) (lf 95117487743115) (lf 95117487743115)) (node (lf 4094009381) (lf 9298275985030361579536) (lf 4094009381) (lf 4094009381)) (node (lf 51132995624981) (lf 1004403883113906214) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662515) (lf 12348489764) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980732527781374738436) (lf 774698305241579536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 64325524332597) (lf 9150404801462079504412) (lf 64325524332597) (lf 64325524332597)) (node (lf 6241869853) (lf 15571083368) (lf 6241869853) (lf 6241869853)) (node (lf 141303956283625) (lf 9002839868166017318962) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85232590957988797898440714) (lf 1080958476085649452) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 67624059232307) (lf 8855256909476329340980) (lf 67624059232307) (lf 67624059232307)) (node (lf 7047258181) (lf 9002677717688710758412) (lf 7047258181) (lf 7047258181)) (node (lf 2056431) (lf 15570108476) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 11208417415) (lf 11208417415)) (node (lf 1466531) (lf 9297843639466133225488) (lf 1466531) (lf 1466531)) (node (lf 1053962173398212802) (lf 1004423672310235144) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104127639725) (lf 828743699323617300) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5301723143) (lf 3539297) (lf 5301723143) (lf 5301723143)) (node (lf 129753983303820) (lf 9150359763266782461976) (lf 129753983303820) (lf 129753983303820)) (node (lf 16577650899) (lf 1004413779524010034) (lf 16577650899) (lf 16577650899)) (node (lf 112434676557187077582389332) (lf 1044942872669356068) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1237015) (lf 1116999919636250640) (lf 1237015) (lf 1237015)) (node (lf 1098979476296319124) (lf 9298167905236374257692) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123160135155868) (lf 8117197971152999383048) (lf 123160135155868) (lf 123160135155868)) (node (lf 114248065300118170422165562) (lf 120958225186866) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 33537050976269) (lf 1116991671687872547) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094124077) (lf 8265123228703135580212) (lf 4094124077) (lf 4094124077)) (node (lf 7449944167) (lf 7231952416195958210572) (lf 7449944167) (lf 7449944167)) (node (lf 1056865) (lf 8707773037675025088580) (lf 1056865) (lf 1056865))))) (node (node (node (node (lf 1138821) (lf 3375377) (lf 129755660517446) (lf 1138821)) (node (lf 990878240020267148) (lf 1080966176089964602) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 581699) (lf 9150593966940080570422) (lf 581699) (lf 581699)) (node (lf 1621357445551800420) (lf 8560172032700990390284) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10268844169) (lf 3293509) (lf 10268844169) (lf 10268844169)) (node (lf 12349390984) (lf 9297933711458680799248) (lf 12349390984) (lf 12349390984)) (node (lf 12322920488879339945998) (lf 1004393986301149204) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1958123) (lf 111060607123476) (lf 1958123) (lf 1958123))) (node (node (lf 87970662170764) (lf 3252619) (lf 87970662170764) (lf 87970662170764)) (node (lf 102816619602099) (lf 1080947480969510936) (lf 102816619602099) (lf 102816619602099)) (node (lf 67626072694811) (lf 129757338239036) (lf 67626072694811) (lf 67626072694811)) (node (lf 8121147479) (lf 93469628776486) (lf 8121147479) (lf 8121147479))) (node (node (lf 84626873552489231146975240) (lf 774708756574732316) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 828762948696850582) (lf 9150404810258172526636) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101304993) (lf 97865662087176) (lf 15101304993) (lf 15101304993)) (node (lf 114852675792889672658288700) (lf 111063023042616) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1409359877) (lf 3359007) (lf 129756465823826) (lf 1409359877)) (node (lf 1237135) (lf 136352529055828) (lf 1237135) (lf 1237135)) (node (lf 12027736550504854511682) (lf 1008923970718318676) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2040041) (lf 8117513225325939146764) (lf 2040041) (lf 2040041))) (node (node (lf 13624369291) (lf 3457359) (lf 13624369291) (lf 13624369291)) (node (lf 12550758539) (lf 8855274904083629555728) (lf 12550758539) (lf 12550758539)) (node (lf 102158438020456222074355730) (lf 14965768228) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663541480) (lf 93462515236900) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286643) (lf 9150359765465805717532) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956933029675162) (lf 1099000917913403462) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926621122665) (lf 11408998442) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 101715631349897) (lf 819749701120606252) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416639157) (lf 9150548925446248644652) (lf 12416639157) (lf 12416639157)) (node (lf 1925351) (lf 8117513223126915891208) (lf 1925351) (lf 1925351)) (node (lf 1056891) (lf 1062957271447273532) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1105927) (lf 3309867) (lf 1105927) (lf 1105927)) (node (lf 10805813393) (lf 1117024662070427760) (lf 10805813393) (lf 10805813393)) (node (lf 1908933) (lf 1004379691844468744) (lf 1908933) (lf 1908933)) (node (lf 1941613) (lf 91269397528596) (lf 1941613) (lf 1941613))) (node (node (lf 95118293082253) (lf 3391835) (lf 95118293082253) (lf 95118293082253)) (node (lf 7315365933) (lf 8264843990133075312664) (lf 7315365933) (lf 7315365933)) (node (lf 64327672045637) (lf 1004413778718703654) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315699) (lf 107756703416356) (lf 16846315699) (lf 16846315699))) (node (node (lf 99516071190675) (lf 878301992559493136) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538661720085) (lf 8855274910680699322396) (lf 33538661720085) (lf 33538661720085)) (node (lf 8389402717) (lf 16376389748) (lf 8389402717) (lf 8389402717)) (node (lf 136905641238713) (lf 990889780730888242) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698127515) (lf 1116987273641484332) (lf 14698127515) (lf 14698127515)) (node (lf 11584825526706189451290) (lf 8264979113515059462196) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 7315693605) (lf 9395535884) (lf 7315693605) (lf 7315693605)) (node (lf 1958111) (lf 1098993765584617532) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1122313) (lf 3391803) (lf 1122313) (lf 1122313)) (node (lf 10773348927598900822020) (lf 6862891436130552741904) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8634058124478159274122) (lf 122604942032908) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104127590573) (lf 8117396136133673811988) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13892722831) (lf 3260771) (lf 13892722831) (lf 13892722831)) (node (lf 16040419471) (lf 810731501447970840) (lf 16040419471) (lf 16040419471)) (node (lf 16577650839) (lf 122607895019576) (lf 16577650839) (lf 16577650839)) (node (lf 112434676543674628493180980) (lf 990900775847247908) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5838675991) (lf 774708756306296856) (lf 5838675991) (lf 5838675991)) (node (lf 31339772796967) (lf 6715425585324827770924) (lf 31339772796967) (lf 31339772796967)) (node (lf 138553499295900) (lf 6567707497755597504520) (lf 138553499295900) (lf 138553499295900)) (node (lf 16980598971) (lf 882806686598266936) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127537679366701088780) (lf 1135014320561684532) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 33539064438813) (lf 8855446060660679245876) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449927751) (lf 7748461250260765179916) (lf 7449927751) (lf 7449927751)) (node (lf 17249018097) (lf 127556503011396) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1138823) (lf 3178773) (lf 115462277578826) (lf 1138823)) (node (lf 270351) (lf 113262784577614) (lf 270351) (lf 270351)) (node (lf 1630403) (lf 1008908577555513402) (lf 1630403) (lf 1630403)) (node (lf 16175145191) (lf 7748524300655548481548) (lf 16175145191) (lf 16175145191))) (node (node (lf 1138699) (lf 3227975) (lf 1138699) (lf 1138699)) (node (lf 127555698213000) (lf 810727103401459728) (lf 127555698213000) (lf 127555698213000)) (node (lf 1071978770998050958) (lf 1004410478975811604) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1974385) (lf 127553281785876) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 3506553) (lf 3422724115) (lf 3422724115)) (node (lf 133603213615283) (lf 9150593950447406153752) (lf 133603213615283) (lf 133603213615283)) (node (lf 104576584825608357357895706) (lf 13154115652) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130803) (lf 107763280150566) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330428900450345582600) (lf 878304192388087836) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1107986125593821334) (lf 9150422824656682041388) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 876647) (lf 990866690986704904) (lf 876647) (lf 876647)) (node (lf 139105067245789) (lf 120958627840056) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 2483134469) (lf 3178789) (lf 134155183489116) (lf 2483134469)) (node (lf 1318945) (lf 1080981571400237142) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 1080987063388209236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8255266891) (lf 8707908114877520871436) (lf 8255266891) (lf 8255266891))) (node (node (lf 1140957195) (lf 3195219) (lf 1140957195) (lf 1140957195)) (node (lf 3020251173) (lf 1080943082922999824) (lf 3020251173) (lf 3020251173)) (node (lf 133605361344659) (lf 778276) (lf 133605361344659) (lf 133605361344659)) (node (lf 7852679251) (lf 97860561813540) (lf 7852679251) (lf 7852679251))) (node (node (lf 46732801122323) (lf 3506559) (lf 46732801122323) (lf 46732801122323)) (node (lf 33538661834789) (lf 810733700471226396) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332555817045) (lf 1004423676739420234) (lf 53332555817045) (lf 53332555817045)) (node (lf 13872496543863466164280) (lf 111062083518506) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269787) (lf 927848737165393964) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 9298140892434703007788) (lf 16711622839) (lf 16711622839)) (node (lf 1925315) (lf 9003001974662858768392) (lf 1925315) (lf 1925315)) (node (lf 1007727) (lf 990900775847247932) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4764803079) (lf 3211569) (lf 4764803079) (lf 4764803079)) (node (lf 15100813457) (lf 5756068777307456864272) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 1004400582565707784) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 9002776801278559600660) (lf 7584194661) (lf 7584194661))) (node (node (lf 774698310208405636) (lf 3539291) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926403915789) (lf 6641602569237720039448) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262509879364) (lf 1062972118746890278) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727597867123) (lf 120952453562404) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 99516071190661) (lf 107212048072720) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 1008892084881096732) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241820701) (lf 1062972122370768988) (lf 6241820701) (lf 6241820701)) (node (lf 16712016057) (lf 7453367409167124955186) (lf 16712016057) (lf 16712016057))) (node (node (lf 14698111115) (lf 878304193998700596) (lf 14698111115) (lf 14698111115)) (node (lf 102816351084699) (lf 8855364995867386429492) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906709733) (lf 7231889365801174908940) (lf 15906709733) (lf 15906709733)) (node (lf 8658067569) (lf 1099008059235991612) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1188963496369373188) (lf 3277117) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1324114368157466630) (lf 9150287701274697891856) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 7315628107) (lf 122604942229516) (lf 7315628107) (lf 7315628107)) (node (lf 1135039063399415980) (lf 9932603412) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 13892706439) (lf 3211625) (lf 13892706439) (lf 13892706439)) (node (lf 15973302414) (lf 6863008534118911098904) (lf 15973302414) (lf 15973302414)) (node (lf 15101255833) (lf 14966784056) (lf 15101255833) (lf 15101255833)) (node (lf 139104664576181) (lf 14093533220) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12282175639) (lf 878304192119652376) (lf 12282175639) (lf 12282175639)) (node (lf 11437512781245968695334) (lf 8043591158634331406380) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 778327) (lf 7748299118475156291592) (lf 778327) (lf 778327)) (node (lf 16846250171) (lf 945857082320977976) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736230924) (lf 963877534855512118) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8389107765) (lf 9298239976024551850036) (lf 8389107765) (lf 8389107765)) (node (lf 15638257831) (lf 9002839847275296391180) (lf 15638257831) (lf 15638257831)) (node (lf 3187075) (lf 8560235113882099269700) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3293443) (lf 8707908145663846449220) (lf 286725)) (node (lf 121506840682645) (lf 1116999922186387510) (lf 121506840682645) (lf 121506840682645)) (node (lf 95509714816837451367415836) (lf 927841584434233398) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15503777959) (lf 990868890009960460) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268778631) (lf 3473729) (lf 10268778631) (lf 10268778631)) (node (lf 12282290311) (lf 7600833256674315042832) (lf 12282290311) (lf 12282290311)) (node (lf 7315431437) (lf 14966423564) (lf 7315431437) (lf 7315431437)) (node (lf 7584211047) (lf 107762072190996) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731785) (lf 3285391) (lf 2214731785) (lf 2214731785)) (node (lf 7583670289) (lf 8855274908481676066840) (lf 7583670289) (lf 7583670289)) (node (lf 1843353) (lf 122608700391484) (lf 1843353) (lf 1843353)) (node (lf 1135043461982863588) (lf 990907372917112868) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429642887) (lf 981891931351760920) (lf 14429642887) (lf 14429642887)) (node (lf 101717107957911) (lf 6863008545114027376684) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827023) (lf 9127100424) (lf 1827023) (lf 1827023)) (node (lf 68727732084797) (lf 7453367412465659838520) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1335435) (lf 3424537) (lf 8117513259410799607882) (lf 1335435)) (node (lf 1319067) (lf 1080977173353726030) (lf 1319067) (lf 1319067)) (node (lf 5704818693) (lf 9298167921729048674362) (lf 5704818693) (lf 5704818693)) (node (lf 16175145189) (lf 8707773006888699510796) (lf 16175145189) (lf 16175145189))) (node (node (lf 9597722763) (lf 3260747) (lf 9597722763) (lf 9597722763)) (node (lf 10994736873683535806474) (lf 9150395787665754980368) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 63227757764691) (lf 1004418175557320724) (lf 63227757764691) (lf 63227757764691)) (node (lf 13577380161132323242088) (lf 9002956945263654748180) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (node (lf 133603213598867) (lf 6715389547731715719196) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733373595) (lf 1099000917779185732) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577880247) (lf 120957419880486) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416393367) (lf 1008913529384468508) (lf 12416393367) (lf 12416393367)) (node (lf 3825655833) (lf 963864884029325356) (lf 3825655833) (lf 3825655833)) (node (lf 942115) (lf 111059801817096) (lf 942115) (lf 942115)) (node (lf 139104664527069) (lf 9002956965054864048184) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 9463472261) (lf 3326245) (lf 9003002015344788996178) (lf 9463472261)) (node (lf 2214797329) (lf 1080983770423492698) (lf 2214797329) (lf 2214797329)) (node (lf 14430036103) (lf 8855446079352376918102) (lf 14430036103) (lf 14430036103)) (node (lf 15906726059) (lf 882786895388770324) (lf 15906726059) (lf 15906726059))) (node (node (lf 3020136461) (lf 3490133) (lf 3020136461) (lf 3020136461)) (node (lf 24741897609229) (lf 8855446040869469945872) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929206034056095482002) (lf 134155384815652) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 1098976173398310948) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801155093) (lf 878287698908119056) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412501) (lf 9297969746852769595420) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718605909) (lf 14764728412) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905775554745) (lf 134151828045866) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3959644171) (lf 1008913530458210348) (lf 3959644171) (lf 3959644171)) (node (lf 1116994424628740248) (lf 9298239971626505338924) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1876069) (lf 81373255860236) (lf 1876069) (lf 1876069)) (node (lf 2105583) (lf 1098989367538040892) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13355786375) (lf 3326259) (lf 13355786375) (lf 13355786375)) (node (lf 417827) (lf 8264825971336519286800) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 9127583752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110016824881924623630630956) (lf 8560090972305744085012) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1140973579) (lf 3473761) (lf 1140973579) (lf 1140973579)) (node (lf 15839109290) (lf 8043555118842196099096) (lf 15839109290) (lf 15839109290)) (node (lf 12618104422856248672278) (lf 122607492366386) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528306045013) (lf 13153894436) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 810731505810817156) (lf 1008913528579162128) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101167217918100) (lf 8265123215508996046876) (lf 101167217918100) (lf 101167217918100)) (node (lf 139103053766813) (lf 630578718649188360) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615707) (lf 111062620389426) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537051025429) (lf 981891933230809140) (lf 33537051025429) (lf 33537051025429)) (node (lf 137451504222362) (lf 1135006070466052148) (lf 137451504222362) (lf 137451504222362)) (node (lf 16443547845) (lf 801717703512834060) (lf 16443547845) (lf 16443547845)) (node (lf 1056889) (lf 7748542345840383574084) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 155659) (lf 3293449) (lf 115462009143366) (lf 155659)) (node (lf 8117288054694580748428) (lf 963877535123947578) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1441222253529727008) (lf 8855401025763917086774) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 66528037642341) (lf 107761535320076) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10268778629) (lf 3178821) (lf 10268778629) (lf 10268778629)) (node (lf 15637880999) (lf 8264916043329066860560) (lf 15637880999) (lf 15637880999)) (node (lf 1495254456089477132) (lf 1062972117002059788) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16175194319) (lf 8707745989688981749780) (lf 16175194319) (lf 16175194319))) (node (node (lf 720655664502898824) (lf 3178869) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 32439284441139) (lf 9150512885654113337368) (lf 32439284441139) (lf 32439284441139)) (node (lf 1794139) (lf 1826876) (lf 1794139) (lf 1794139)) (node (lf 1135041812513980596) (lf 1098999263142838308) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13745439023113) (lf 1116982327987077144) (lf 13745439023113) (lf 13745439023113)) (node (lf 100617327796375) (lf 8043600165833586163756) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695200) (lf 93467615510536) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329235005) (lf 8707746009480191049784) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 9003074068540780544074) (lf 7158066364012550996100)) (node (lf 1269911) (lf 119859854393428) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 963883575726997582) (lf 1630279) (lf 1630279)) (node (lf 16712081641) (lf 127552744914956) (lf 16712081641) (lf 16712081641))) (node (node (lf 11476787339) (lf 3457357) (lf 11476787339) (lf 11476787339)) (node (lf 15772000427) (lf 9150404794865009737744) (lf 15772000427) (lf 15772000427)) (node (lf 102157552558725185994768402) (lf 122606686879780) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153054011731837160) (lf 8707908119275567382548) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12013756563) (lf 3506557) (lf 12013756563) (lf 12013756563)) (node (lf 8929061900174174208146) (lf 8043555121041219354652) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003407790235) (lf 1004418178912763974) (lf 138003407790235) (lf 138003407790235)) (node (lf 9150697582724241866934) (lf 9002956955159259398182) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 101715094446217) (lf 1135014318951071772) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120639541) (lf 1135001672419541036) (lf 8120639541) (lf 8120639541)) (node (lf 1990885) (lf 127552476479496) (lf 1990885) (lf 1990885)) (node (lf 1153060609606910172) (lf 13153894460) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 13221601413) (lf 3309863) (lf 13221601413) (lf 13221601413)) (node (lf 6509830161) (lf 1080987068958376032) (lf 6509830161) (lf 6509830161)) (node (lf 1908935) (lf 9150666047623862812768) (lf 1908935) (lf 1908935)) (node (lf 16846250155) (lf 1044916484390027284) (lf 16846250155) (lf 16846250155))) (node (node (lf 95118293049483) (lf 3473751) (lf 95118293049483) (lf 95118293049483)) (node (lf 3020201997) (lf 6346382606463792283672) (lf 3020201997) (lf 3020201997)) (node (lf 64327135158341) (lf 122606687060006) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 945857082320945188) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980840614172431630340) (lf 878296495001272336) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 9297978754052024352796) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510321749) (lf 15838576735) (lf 6510321749) (lf 6510321749)) (node (lf 17249018101) (lf 882803388063383602) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537361555) (lf 1080971124496269356) (lf 10537361555) (lf 10537361555)) (node (lf 67624059232283) (lf 9150404814656219037748) (lf 67624059232283) (lf 67624059232283)) (node (lf 7047258149) (lf 765688905285795852) (lf 7047258149) (lf 7047258149)) (node (lf 2056415) (lf 15838576700) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13355901063) (lf 3506487) (lf 13355901063) (lf 13355901063)) (node (lf 10773132750418740527108) (lf 6346382602065745772560) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 981897982089117834) (lf 1062972116733624328) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104396091621) (lf 7231952420594004721684) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731956875) (lf 3162467) (lf 9731956875) (lf 9731956875)) (node (lf 15839109260) (lf 9297933715856727310360) (lf 15839109260) (lf 15839109260)) (node (lf 14430134423) (lf 11946156082) (lf 14430134423) (lf 14430134423)) (node (lf 112434676557187077582389300) (lf 1062957271447273508) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1677910035) (lf 1134996725959720976) (lf 1677910035) (lf 1677910035)) (node (lf 134152566751380) (lf 9150666010240467468316) (lf 134152566751380) (lf 134152566751380)) (node (lf 1135030266232520860) (lf 8559919828922833928200) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599027) (lf 127555295051826) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237020685) (lf 1116991674574110772) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094124061) (lf 8855419039062914973748) (lf 4094124061) (lf 4094124061)) (node (lf 7986815079) (lf 7305739392490930634764) (lf 7986815079) (lf 7986815079)) (node (lf 17249050873) (lf 9002920942854914785348) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1204357) (lf 3440913) (lf 134153707094086) (lf 1204357)) (node (lf 990879889489035404) (lf 1080971125435793466) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 614467) (lf 9150666024534118629430) (lf 614467) (lf 614467)) (node (lf 1621361843598311524) (lf 8707745985290935238668) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 10268844169) (lf 3342661) (lf 10268844169) (lf 10268844169)) (node (lf 15570763942) (lf 6715425569931664982032) (lf 15570763942) (lf 15570763942)) (node (lf 12322920488879339913230) (lf 1004400583371014164) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911055) (lf 8117477200926966628372) (lf 16040911055) (lf 16040911055))) (node (node (lf 87970662170760) (lf 3375481) (lf 87970662170760) (lf 87970662170760)) (node (lf 100617462112403) (lf 1116976278525345816) (lf 100617462112403) (lf 100617462112403)) (node (lf 67626072629275) (lf 134155384815676) (lf 67626072629275) (lf 67626072629275)) (node (lf 8121147447) (lf 891803990382575654) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428900450345598996) (lf 878296495806578716) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1107986675685277862) (lf 9297978762848117375020) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1153045214564941984) (lf 828737102253850632) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 114852675792889672121417788) (lf 8117477220718175928376) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2483101701) (lf 3440927) (lf 134154512400466) (lf 2483101701)) (node (lf 1826967) (lf 138551552344148) (lf 1826967) (lf 1826967)) (node (lf 12027664488512300269574) (lf 1080981565829988436) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925227) (lf 9002956940865608237068) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3490127) (lf 13624500363) (lf 13624500363)) (node (lf 15772115115) (lf 9297996761853464100880) (lf 15772115115) (lf 15772115115)) (node (lf 133605361377491) (lf 122608700391460) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753663525096) (lf 11408850980) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 9297933718055750565916) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224371956933029609626) (lf 13556768842) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66528306077753) (lf 1062942977796046890) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416458905) (lf 819749694678155308) (lf 12416458905) (lf 12416458905)) (node (lf 101717107974297) (lf 9298122878036193493036) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990887) (lf 9002956938666584981512) (lf 1990887) (lf 1990887)) (node (lf 1056887) (lf 1098986069003108412) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1006706695) (lf 3326251) (lf 1006706695) (lf 1006706695)) (node (lf 15100813469) (lf 1135039058432458864) (lf 15100813469) (lf 15100813469)) (node (lf 1613961) (lf 1004384089891045384) (lf 1613961) (lf 1613961)) (node (lf 68727060930667) (lf 7748380189865518874644) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 95118293049477) (lf 3440987) (lf 95118293049477) (lf 95118293049477)) (node (lf 7315234829) (lf 8855139800492854706200) (lf 7315234829) (lf 7315234829)) (node (lf 51132995510293) (lf 14966636582) (lf 51132995510293) (lf 51132995510293)) (node (lf 16309182643) (lf 108856349261860) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339626131) (lf 837759150552727568) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325524299813) (lf 9150422815860589019164) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510321693) (lf 1004423677276291154) (lf 6510321693) (lf 6510321693)) (node (lf 16712114361) (lf 1044932977064640562) (lf 16712114361) (lf 16712114361))) (node (node (lf 12550627475) (lf 1116999921515298860) (lf 12550627475) (lf 12550627475)) (node (lf 11585104750433446281258) (lf 8855274923874838855732) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 7852564549) (lf 1062926485121433612) (lf 7852564549) (lf 7852564549)) (node (lf 1153058960071049438) (lf 1044956066809086012) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 13745036271623) (lf 3440955) (lf 13745036271623) (lf 13745036271623)) (node (lf 88255274414894044026257412) (lf 702640712344371216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6241738821) (lf 1004393985764278284) (lf 6241738821) (lf 6241738821)) (node (lf 1135039063399416036) (lf 9002839851673342902292) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1171595) (lf 3309923) (lf 1171595) (lf 1171595)) (node (lf 16040386703) (lf 8855247886883911794712) (lf 16040386703) (lf 16040386703)) (node (lf 135804116066455) (lf 1004410481391730744) (lf 135804116066455) (lf 135804116066455)) (node (lf 112434676557187076642734132) (lf 13556596772) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5838921751) (lf 878296495538143256) (lf 5838921751) (lf 5838921751)) (node (lf 30239992635415) (lf 6862999537914772619308) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 666607515668217864) (lf 1826911) (lf 1826911)) (node (lf 16846315739) (lf 891813885987225656) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280084) (lf 878304194132918326) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 9150593965840568942644) (lf 68723570860061) (lf 68723570860061)) (node (lf 6912794663) (lf 8117396131735627300876) (lf 6912794663) (lf 6912794663)) (node (lf 17248952545) (lf 129755526299716) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 120959835799626) (lf 1204359)) (node (lf 221207) (lf 963883583041880142) (lf 221207) (lf 221207)) (node (lf 1663171) (lf 1080966172667183162) (lf 1663171) (lf 1663171)) (node (lf 16175145191) (lf 9002902897670079692812) (lf 16175145191) (lf 16175145191))) (node (node (lf 2885787659) (lf 3293511) (lf 2885787659) (lf 2885787659)) (node (lf 15570763912) (lf 7896017190651223769104) (lf 15570763912) (lf 15570763912)) (node (lf 1071978770998018190) (lf 1004411578487455764) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856946281) (lf 129752305074196) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570207763) (lf 3539321) (lf 5570207763) (lf 5570207763)) (node (lf 133602810945683) (lf 9150666008041444212760) (lf 133602810945683) (lf 133602810945683)) (node (lf 121510733439179) (lf 14966882372) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130791) (lf 7748515307749944885286) (lf 16712130791) (lf 16712130791))) (node (node (lf 84122774184073) (lf 927848736091652124) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515577) (lf 9297996777246626889772) (lf 1515577) (lf 1515577)) (node (lf 942183) (lf 107761266884616) (lf 942183) (lf 942183)) (node (lf 139105067180253) (lf 127555697705016) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630618117) (lf 3195173) (lf 129757942218856) (lf 4630618117)) (node (lf 2214830105) (lf 1117010368419266646) (lf 2214830105) (lf 2214830105)) (node (lf 14430101703) (lf 1117015860944044116) (lf 14430101703) (lf 14430101703)) (node (lf 7181262891) (lf 9003074034455920082956) (lf 7181262891) (lf 7181262891))) (node (node (lf 1946263563) (lf 3277139) (lf 1946263563) (lf 1946263563)) (node (lf 4094009387) (lf 1116971880478834704) (lf 4094009387) (lf 4094009387)) (node (lf 1089990970954113218) (lf 1826852) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7852679219) (lf 909824986230177828) (lf 7852679219) (lf 7852679219))) (node (node (lf 29139004497941) (lf 13086916643) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538661834773) (lf 7896017197248293535772) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510321755) (lf 1062972121162809418) (lf 6510321755) (lf 6510321755)) (node (lf 13872528070710259417144) (lf 115460130095146) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1946378259) (lf 107213927120940) (lf 1946378259) (lf 1946378259)) (node (lf 136901614297241) (lf 8855446056262632734764) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925283) (lf 8707908112678497615880) (lf 1925283) (lf 1925283)) (node (lf 974959) (lf 13556596796) (lf 974959) (lf 974959)))) (node (node (node (lf 4765048839) (lf 3162419) (lf 4765048839) (lf 4765048839)) (node (lf 1008894837687255184) (lf 6346364587667236257808) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 6107553867) (lf 122604673794056) (lf 6107553867) (lf 6107553867)) (node (lf 8389533805) (lf 6789203541226405904404) (lf 8389533805) (lf 8389533805))) (node (node (lf 774704907479523466) (lf 3318163) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 59927477723149) (lf 6715389545532692463640) (lf 59927477723149) (lf 59927477723149)) (node (lf 12544308438262509764628) (lf 1099000915765919782) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 66528306159701) (lf 127550328635428) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 99516339626117) (lf 963877532305375248) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740181) (lf 1080949679992766492) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725718556701) (lf 1099000919389798492) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445854497302812360888) (lf 107764085456946) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698373275) (lf 927848737702264884) (lf 14698373275) (lf 14698373275)) (node (lf 138001260109995) (lf 9298086853637220974644) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443580645) (lf 93467883945996) (lf 16443580645) (lf 16443580645)) (node (lf 8658067553) (lf 7453376426261984362564) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1188963496839159814) (lf 3350935) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 10847144912192639614982) (lf 9297861653864642740240) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6241738765) (lf 1004410478438940684) (lf 6241738765) (lf 6241738765)) (node (lf 1135037413930598572) (lf 990873288056471572) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1695887) (lf 3309929) (lf 1695887) (lf 1695887)) (node (lf 15973269646) (lf 819738700702728216) (lf 15973269646) (lf 15973269646)) (node (lf 2040023) (lf 1004418177973239864) (lf 2040023) (lf 2040023)) (node (lf 139104933028069) (lf 14764703780) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429659287) (lf 927848735823216664) (lf 14429659287) (lf 14429659287)) (node (lf 11437512781245968695318) (lf 8264952087519248678956) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 778319) (lf 8117233999950018412552) (lf 778319) (lf 778319)) (node (lf 16846119099) (lf 990893079265771576) (lf 16846119099) (lf 16846119099))) (node (node (lf 86322065875085) (lf 981891933365026870) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094009373) (lf 9298276004821570879540) (lf 4094009373) (lf 4094009373)) (node (lf 16040911047) (lf 882782497342455820) (lf 16040911047) (lf 16040911047)) (node (lf 3195139) (lf 8707809066472044118084) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p39845 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45ce3f285531ace45c612288ed03ee20ce4468832a2df072c3b584a50a3545b604b8259037545ae3ba83e2a26f44dc7748e47099a3baa2c8c5790b2145a6346868b0b89459e0be83949aff09142a98d778af21f942c687391adb239448cc91b1231359e2bc82450aa616326b0cd671ada07c40f98d609adb35fc0f68d6c9acf35dc6b381ef1b3938a623c84871c514596756900509a2411a8b1c4130086053c6da842889871b5c2615161a2ae26b28a9d15316ae0fb459a4f2f83a2033c1064f218fe219cc3d54e599cb23cbc2688f20a2bf32b46ad84d11a4d3f567428fd509a23eda261c133098545760608a6aa2b70fbc58451599c0a370c2688dfea2af0fbc50c5155883e19442e2515387fe0fbc5ce5151844e08bc0dd514f8a0212fa42bc87f10ad453611682370375452e89f8253045e08428a4c1290989451e2c285810a194516198802f056a076c1f351438b06161425f46058c0a18043eb514185560f8a188c267062144fe12981baa27b2d841f78c20a277108409484c2a2731dd41f25137a26e392c2648e4ca26f135c2688f06a26b108426151338be2017430b807d226323fc407c8df101d44be3ba83e6a25b074c109512b8ca202dc15c51298fb61b943ca512784aa035408a4e278b9a185a70bc2fb179f1a6434a85c495f32be45e78e1308f238e25e7caf9179e11dc70b4e0d8b9a10a25e7c47d15f3389c71184831c192bc68378af1074e0ecc5e74af1a0de2be41d48af0a24b11fc23d9002a247099405282a8912b237c44a5121a132053a410c8df104136d644b882390fe208a6d1cdb51b7a133c6d1511f829207da88ec0f30229446e3f0840e8b1f15e43f4858e8f67035406787b300d200ba88cc8511079445e87a87ef0fad445620e85870b0a1122071c25d01c5444e05282a690bf248442f51118cc6197c5e1510f81ea0442886d10d1fee175c821510d8ba2174c7fc510b8b8a1be433b51098266131a883c80b1121441601c80331c1d440e20e806b01fe1122798c26504ce3cc2880c02f20f60c941cc50ff815a11ba87ec1d503a211ba87dc5850d0200bc0e7823aa1f315e42c781f521ef238c417c92b105d43d63b8876f0b89038e079811681bf037c00a80e2a1e702b423850f1a1e23fdc8728fe4a1e343c423d84791c6143c681184871c4143be326847108da009c3bb85c4a1db367c875cdb108f2369a874c7730ace1eba873c1c50a39439624084791c1d12762c380ff0939438e0568472a1c3159c3d850df9b3e36c42438d6aa1bb43747fb84851c61437624184891c1d436e716903b090e3fca86cc5dd0c8a19ea089c0f30225435e44488e991d623a286ac04d211600ba869c76b03960f62868c5830efe1f5a867c6d702660cb210bc6c70b8a1c7c3864215842a089c10b50cd868e136c08e8150a197173c13a50c98bee017c21d50c784e6431603d90c3907e202e491880aa1831a4435950bf86ae0b6c13b50bd80ba063403e50bb83c6143c85cc7830ae542de3ba87d6a16b1fc43d450b3919224d441250b18ffa223a857c2bd04e51e2e3c584d90de942b6130803d05ba09da855c26106ae0b1413b50a981b207fc102823a920b245448250a786ae1e3437a4805900a244437a41a98e5a06241cc419f8352067c11d50a58b8216bc21650a38daa1dfc19750a189a6047c0a8509f8bb20d6c13b509d848a08942c68835126a238284dc1512133210c40fc907103d425e3a1874d0fad425641488eb1239424e115822905fe1f441cd50918d220bfa847c1730e2e0e0439f886b126a245a0b5c7730a6905960b5801702c942363a487590fad1ade20f908c8d631ac43e386b6a11b194405b8470a1170494091823aa11317cc003861710934224424449d8d361272829c5870d3612823d9c1ff040a033c11d812320a51ec63d887c30f65414e13480db005e07fc1029052a0d309b41b19068914705f41db81ba913f237c44f48999242228a3fec7fd1131001e00380010be609f2844c92111f522be48688aea10b106c8424851924221420bfc17f047522fe40288be91fb185c400c80111f9219640288649137200444d484b9096248c43050879246212a842c5e70859420e490884890c7218c429c91510a542062f98616a0ff04a40b4507d91ce206648688188d03060c0c3802e8cfb1a042d6867ca0f706140c0802e82f305ec0bc802ea0f31dcc0ea8534a0ef1acc2ee86b4a0eb21cc49a8926a0e70d7c093832ca0e3020c046802e8e230ab417e470b8e2216bc385506f875e0e841d68b04a0db0b4416782bd1bc541ae2418daca0d3049c366832ca0cf08a41178212a0cb41947c6847b1f2d419623f84851f0d418e8318f99090e3e1a831c48108f63e3a830c41f083641847e284871f594186240847b1f694166115823104253af61c283c684e709841394ebb9d763af482c5057a0ae418419a83491d8141867a983371db5379e6f38dd3068a382a75ecebd1dc60cdc7ad4ebb9d760d3419a83491d8d417e3e1905d83a60f9275ec33b06a23af282dc41f08363edc7e384771fb5416682c8ebba0b60d041ab8ebaa0b73b4c19e8f4ca0b33b247a483451f09415e7a58ecd067a3dea82ac7c900d2414e036823aa0a3013c2164dc1809a05a26b1cd6320a200cc01b8dc0a0a3358c6b9803d1ac1358e01a803b0082358a827c251081d) (ReplayFast.packedGroup 6 0x1f1490c8af124370a041cd82352121486604d829ea39f1fcc8e75217a3ce47f290ac591234a066a909c2f905fe1a5415c521180ea045a907c1c3241b07e441788e31e3d482e4238896a413025412c91e7240f08d40dd52058ed6117c28e5203855e194a900c08d01a6044a8fec0f3073e2bc48fe8281011a0a528ffc40f229e066a8fec39f15e20a0417c82ff055a1f448fdd07b073547e63bf8538a3ef1a448fac6330d6947ce0a08196a3e319c42e251ef81a6033401751ed8aea14da8f5c71b02ee13a28f4c1c30ab20914471882f018207e28f3c09504b2043a8f2c04d01b50c9e3bc8326a3c703c408b432783ae0c9c1f451e181e6477e15582fca3bb026407151db8cbe1f742b081c50ece117c3cb91c70a3947663cb91d7906624c28eac0990225474e31986b0a3a3097407a8116a24f072c3b583da8ec7072c28e443381e6449a0e0c097233506fe3ef82450ab246c44718911115a20bc47088b1018e19948e8848f03f207f424687990f7a1d943b38763044206fc0e084db0de6243c44c883b0ff6119c2198496a3a31f7c2aa866521bb43748d851cf84ae15a42cb51cd83aa14da8e5c22123931a2424a4111846204428e3c87f125d47160ef877f0a6d470e21f9052a3830f6c15082fca37f09148d851bd911223a42c851bb903622228dcc0f305f946de0799124a36b435c8d8519783f245d687b91b0a2df09742cb514f905222228a2c1c50ece129428d51258d220bf2889c69b05f9442e45f8892a1f31d9c28d50ef88f63b9a873c8e5119a139a86ec79721b72444471406391e62382030c06100c608ea866c22511ed432e347849ea15f175c8cb491b8ece246a855c0f705f142a634882fa90f721ec47650a782661b5c197509f84da45123d9c04d0f65427602690a8a11f10848a74e0d8bc6442a49ec579213924ee38a91749273091487c4937806e431a2c6c7e50b191e2e2e8878a926b176485349338756423a495d0dd21b524a62bd916e924b1204892492380723832216c41f0859248631f9112923715ec87349158082427a486c5d9215523ae13090ca91bf107c87748db80864332446c5cf215d09be130826e854b099415242a984ca0aa2153c265054d119e20b8466886b105421a443b882a10ea13fc26304fd09f6131827c84f7098c13d427584c209d2138c26104e10a8e13282a284ef098413b431384ce0c4a258c419096110de20a84368873105421c443d882a10f2256c419095912d620c84b4895f106425745198af6146228ec57b0a3912562bf8494906b223441a488b911a222a43dc88d10f521c64468870844b23ac11248c791d6231a418c8eb106122de47588b690ff23ac46d481b91d6206a414c8eb1051211e43f8846902321fc408486790fe219a008c8df0021230646f88c09217243448548b5921a22d242cc90d10b121a648d8868919b246c4664911925624a246ac92b11a9231649588c4915b24ac4564875925621d2479c93511e5201e49a880691a724d446948c9926a2322458c935116121ce49a887290d724d44354907920e244243ec90710f91db648a876c839b24540e648a5922a2292409c91510252176491885c9077248441d47fb92421fea45dc92111751f0649d87c091f324dc3e048f7927a1f0247ac9390f8123ce49987c08edb24943b645a991ea16a2478c8f30b5123be47885a8907723bc2d4483991f216a241bc8f70b51089641c8224906b20ec112482b906e0892403c8350449073641581cc8023201c0084803900600423ffc7ff00211fee3fd8010a17f09842e890bea36701448d6451b8af6146a273c57d09cd13962be84e489d315f427444938afe124a24bc57f092d12ce20c84b2a36315e42c6458b8af2162a8c6c41b231946262c19188a35f094478f416b8b0605aa828c41b20a145561359154a29310848a451238c7e448a87ec41f21f943fe20f90fea2131b5c88450e3883e438a856c5d52159428e13690a2a1e7107c87950c9882a4322852c04f214941e62b390788943161c25045318b0614c28d6c41b085911d620f847488df107c237446d883e11b2839c26d20e5126e2c3849a893f161c24f44bf884212fa15cc26b05710ca61368328865b09b419644c78842131a260c421098113e62c284f8866309b4198432b84da0caa197c26d065d112620e844888e3107c2384473883e11ca262c421098914e62c185388a6b160c29a45338b0614ca29bc5830a6d165e2c08596a30b10748c2517f877e45fa8a1c421228544ae135912aa19f09b486751ab80a242128d4c6910d69469e0cb91a591ca209e48d88269d9f010c2144ecb9d963b3c021811f1b6b05446da8428a34721bc468c8eb11a121b648d886ca3431a44357519f85560f828cec0f32337096408b519983a608328cbc6f3232b10a48c9c8951225396608e91629ca7394c72c5191841a07542b5518f9042244a8c6c5e50859462e334866f0b8946260ee816aa30f1f5c17b823aa30b01c43038448a30709b43ba876f0661460607d80f7005d10a62098428a2ff1c8c8bec17d07313c7e2bc87ed0b19395e3f685530282359c87b9178898710842614e539ca6395c26d8f1e9ca7134c2678e52a2f703cc848517984860fbc0e181f6a2ef134c7fd4ffd89b6134c7fe51758fca15f48b784a511a6235449a892b11c2232c2c6821b09cd)) (q (ReplayFast.packedGroup 6 0x46b299ac6cb2291439e26b84d121ce46ba999c3fd22354cc63b488f2a65f21ac440532d84d609a417d532b897613e2994c4a508be1514813524f8fea18c435746d58daa493a993c7690f2d4c967388fa306b63b32991c31f026a1b2c1b64711805e46043885321808209ba98fc0c1048207e298ec7f722dd4c6e17e82ff055e0a142e253198c8e19da98bc0370bb20d4498ac07d218609d2989c1df0efe14d294fc7df253d03be07780f1005d4c463b483d8a61f14fc986c45f203d4c2e3e3905505fd4c2638d817707014c1e2ac81f8a60b05d438a84e6a607211c41c5301861a1b6c1b751d99646476458452ff8bb610a28ecc3f723b11efe47288e71232242c39f87bf0d4d21c62c892f710e223b297ad07b005e0c5c1cc50d5815609ac86a5111a5ea44445df52fd87564b7a97dc36d061a0e0a97ccb9325ef0eac0b9871707014bd6888866518a14bce47292f190da0dea977c71525c6247447488d10b22086c27352ed8a82156459752eba25609ac29c80b303b20ae42de802ea5d3062427c52e78ece4372972c24b03354b8e38a873aa5c305cc0ba8b8ca5bf05cc96852dd839e0832815caf9124a3fa4243902a826304c4096823aa5b7198c32f8bc8a5b32bbc32f8aeaa5af19943318b20a5ab084c89681d105714b4e2aa85570a9e2d8a968c7e5242b092c90a52cf84920ff43f083ad081d4b360e9823aa59715942cb528381fa1a3c94152c983a60f9a963c7c30ef21df483b85c4a58b1a6c07f849ea587464c376529582ee4a5243ac87511054b060e99138a57f0e8455752bd8d9a1c3295dc56904ae44b295cc1c50a92447a95bc1d324dd4ad645f84b2a567011c06c52a7a54e076419452b18bc61c2294cc69b25314abe17c823507394a9e86792a706554ab63b38796a557066c954c82910dd4a3694681f6a54f1b5429a50a38f96428c1cc52a583020e52951c8b511cd4a860938328a53f46c486d8794a1bb1f7c86e529da3020bfa94dc421083e14ca94cc0ff05fd4a5e0e98210a52b1c6c1bf5293893a44ac88948b9906a22e2948c1770e364332947c7c50f8e49d28ebd1d703f14a364188878a3b3070c3b491d903f14a2e0d98164a513475c3ca5287809a036228dc1c50a3523be40088eea4db0a0417d82f90fa249b293ac28105fe49b611a839aa4bb0aac889c0ff222521560088854a48f01d4915c2790c160a7290fc2e32181485e3f8921ea3fb1a3c8fa4bff8d224a025fdc25724552fde22c86b49707013c8c64b45809201840174aa7836614324f8d0db236127be118811693db09140a0925d1acd0236553808d04aa49d406a8b83060a2fec0799091022e0a04146809515e23dec1668ecc880b07542b28212811b2a9c5a2808d080a2e0c1ff830517f603cc34887f121221ad490f8281051e09649434405811a101493f8bfa880b2a9c20291dd17ed101655387eb080a2d141218557236243dc9364405954e02345a2824324fe2fec3f5911d04ba2fdc2ab91b1242e0fbc92382e4837f16b42dd870c811b2d1455389f113da2ffc4f78b83018e10143328e031f9e19f4079869105fa02ac32380e10cfe00c404685c701c606fc5fb49ef968a2ffc2018b4517fe2a9c4f78bfb23fa2fdc12e87f7243e2a9a93ad1d5154d47f65a28bff0ac23f2c2c4857493e70ac493a49ef8fc2090c2b08aa713e627bc32f8fcf01e6485c91a8bf704ba038c88e809505c647f417c828d1ef5485e12188e311da20bc445926d081e27cc4f79216a50f2bc47bd5285919a2392941c443093d49f627d84be83eb05040fa523984a6084a90ec8d511c5482e0fc8bd990622222553caa717b20c0c5c14bf1a41610a25eccaa7049a27cc4f7923906122fec348927f17fe4a1490e8bd907e22fc4941521d8d22074c91982ab07ce1ad483b87790efa187c2e24bf1a4fe2ffc3f08bf1236223b44458fcb2236080c90e865505c649f43b0876907ce2f62942c30917f649fc5ff87e10d22093492a8bd907e21da41778655250649f65f890dca4730aec553824d168a0c245fd869124fe2ffc93e80bb24724a0e5fb92818fee47d291cd2350ab248e293ed27f24fa2ffa93fc7f10ce6430293ec4030182380a93dc07508b549e63e691dea4ef23244708590a4eb0c840175273a0e2073c845820ca4e3073c0e89070a4df0aac897526d81e627cc4f780bb247a2f648f082ab0f9a0be41f3828303ae47ba935c0d121f549a6150922d838648b2933c1cf03a200ba90bc0f3242d49960eb823aa45b0fdc916526382e6066a930c1d3225d497e2c8925da34a067292dc7c50f961eba92cc6330d5d495e3ba87aea4ab0aac1724bf18aaa14fc5ff8bf10fe219cc87452538e4a1f5a928c77907ca493e36887d6a49b185c925c801107d49260b98380a463074c918524785562f62922c7730ac61eba921c83d04ed490614082faa47f0aac8ef8231225d48f60e183ef03f147a6120923507ee47a291dc81911ce3c7a91ccb8311c620bc120840323d207e45ec81bd038a0aac5f8877f07cd48de17180dea46b15643ef91b0a4670aac3e187c707ce08c48ef52318556477c917c7cd07cd48b63b483daa4571fdc2cb521f8d2203cc35a921f022d48a61678ddea44f09443f6859082ff16140bf52259222220a911c65523a548860ac8153005d487e1489090a43b0e7c34886330d5e) (q (ReplayFast.packedGroup 6 0x51263989146a88f05d412587df288b469c8d8544380ce4452a20c7cf0f9216042c187ab0ad54ad608f92b4a87f16bc9c3543d900a224a9dbc5ab276d50ee05d822d0466160c09b81ef041e14442668b5aa8731e9ca1854378bca46caa1ac0bb2867160411682330b065062a18c5810b0615aaa17c5830b0e50b605b865108e950ae366832ea8534db43d554278b06161c237846d002a16b48d647b98f7246c2a12c0eb01da1feaa0fc9190e7d506e9128792a80716142c19414a69f01440b3518f824e059a840d18f0de932363e787c9236646ac2f287aa991748943ca4c83806604141678c79a6fa0202639cc8d0b9a31f4641934f18e6010ca0f84291122200484087310086507c21488971022208c8a3818d18f232441ac91630136002c03e8c5498f3178c385870d0f4e1b2c3668c8b191231e40f8811f067e05429a7cc83191a5094a0d942119121734a1394031022225c480842921021324398934f1915509e2c0822d0466160c0b282130f4e15aaa12d421191232342e685810b0a3244a0d84cf0852225c44888111002500c84087310a1950862c28583282d320e641941b808a31d2641c333191a1734641941b0852508444b5423831a451aa0dc333191a1734a0d91470e624204480942198ea211c13a541ba83631d2a0fc4db09a23244644941d8d96450aa0dc3330b0a09d4422880f280631cc1b384d109863222641c3330b9a16042c2822d0466160c63a8275107e200484087312242143464181b319165066106856ca82f04a426053ed8d7e0474214888f112e224c42f882327d950562109108990322444008897102217c402e8615060e01ea63bcc771901500e2c28587031a06c462a93a300fa320402d8c77a30a31da890c5830b0e42ee322846ca10317342c285871c4e32048c2908118ed320e23b8485190542e63ef8798a16f2d8c2a08b5a9b731dfc0ef83e68d871b0c3b483129b5315e42a886e30b1a36466b6873a9b1b1fc485b4d6187760e6a088c22702210b6602f827c858f0b646dc41e583ca012c0288d7a83cb012c0f29415058e361a40fc7730a610b1e26986bd023e10ac025803104c20d6c2ec8da91ac2428440e881f104222ec42189130966245437a82bb058e1e0c33f86470c8a36442888d8c9ac336a4027804b00a235826d4c261006236a2856c6470cf536a66d485d906b6134c35e811f217536ee2e782729b730d540f6909b04ed1e16322847083cb11540258031002a50546c384d30d7a047c1ad85d903ca36fc856883d108a210c45d8821120e12cc850878b0dea143c0f190b91b7107962ec835b09a61af408f81e50f0a36ec89090bb907a211442188bb1042241c25990a121761bd2890c2611b530b3c48a478586b6098426986bd023e07bc850881d103e22ec42184b3122a143c28882c71b52364c0f4c65108e507962ec835b09a61af408f90ad2242500c4228843096212cc410890702ea42843c586f50de607a40f287850e6e066c41288d309021472a0ac04b1b65504e9258272a8230634286540f836e069c11d540d8ad607542ba540b8ad615d4a04c1d50a71501e2f9805b04f9501632c8614a8070d6c461884711d510e62f8805d087150063ba87aaa7ff17c430b53fda10e1ffa9fdc3850659448689090aca7f31f2c3e293f78e0a1eaa9fac0b5016e0f9a974c72d25d14fce02282769ad300f401b8d68a7c3048419e831327c209da95ec36325794fc601280e0a7df147c8a453ed920e4fae18988db07ee1bd29f4c7e7081e4f9e9ec873aa7cb009406e53e38bb21afc13a831127c3217c41e53df8bc61c3a007c00f06254f76322867ea7b71d5c38553d99116247a433c31310ce20e29ebc403173d4f568ca86f4a7a716b49e8c5bb0e0d4f3e22c8296a79b420c13e53cb803a03729e4c017004a036a98ac05b26294f1e2678428a78b1cdc37953c385ba09ca9e0c5f10c294efe8619320a77b1b2c89a53bb808a2fc41395107807210a4883807aa77301149cc4837913e20da9dbc5b50cfd4ed640793a2a76716d433b48cf916a233a9d8c5e30e0e16ec33b53af824e0cc29d6c17525c64eae84a8196a753191487953a78bc61e9c38353a58a3e12fa72cc4db1cb14e6e022939b04e94e8e02e807ca7431cdc046539f8082064c98a539d8b761c229cdc83f1002389a9cccbf104e94e5e32c883aa71f010c214938f11214e469c888eaa72b0b9c06e539385a209ca9c8c5f1107e4e3e400938d8d4618529c5c037068a23aa9c4c83b107a09c2477c8ef0c2d4e1e00b91aca70b20f413a53838b9e49344755381963214fc58e537fa18601f29bed0c304e54dee1d48a62918323044224011802221120a7c041069e064c0a753798c8a438a9bbc01d01b54dd62f091b2a6e717c421a53718a3e438a9b7c4db08514db62f39050a6d721bc4148196a6d3210c48386eea6cf1b2c383536582661b5c19853638c8a19da9b0c5e120a14d7e48286668007000c00282a910c60c4a9aec3a717294d6e04a8af6a6b31b34195535787de2f6a409c81310814d563ab83c6a6a7177c3865351841637029a7c7a70e154d368d19308a697179499b534996760fc45a3414f829e426447553478be2017421d534580824d0e0a7909904e9389e2f88e26a68313ac89d533f8252059a99ec5e7266d4cee13b86f32673241c42153378096) (ReplayFast.packedGroup 6 0xe3e7890d029a182c2e78c6318b608e466f85a30b42131c6548c7700060a7a263c6bd006e131c1ad84d304ea4d0c421818d120e512437945a3806e173c9c682d11202211c6dd45a18b0a161c66e42398f9e182c11c8ca528fa0a7a11ccc6318b608e426884cd1622112c2d042398f9e2434263814f0472219c3e7890d098e00dc2e7934306aa168a631c5850b0613048a1801f0b6e44546964b118b0a161ca2d493d824e05a22d0cd19283234c2272d34d09c9131e08f811d098e316c36b85a090cf063466a47cf88a234b2263c5850b06046408f84c718b505362f585f30be20534486944319d6510c666414d90ce17c42f9814d19be51941ab85a38f9e34222d0c5850b0e318a0a6c5f10be61684a3e8c950eae334ca2e80390bde16642cf85810b0a15dca0e850d18b60634268811f0852223c44b88bb1046204425884b3029a0714040807d0482016402b944b09d116862f885f310ce08dc2c287d30b0e08e466c8cdf0b423294a32833719c246141cd9069199516862f885f3047201d409b914d032617c42f98cd919be334ca2e80390b3216842d185810b06161ca0e914718b61cc4268811f08522c4c5868b11111e225c448942510462044400814d00fa186c0e2854300b21fa449e4cd38be217cc2258cd319d708e4670c8670be251941a48d0899b3219c1a8946499a7334c2258867066617c42f98cd919be1d5c2f3870d0d9a33ac19f8d0899b3219c2f883591a1133562c085850eae1432669c8670be217cc652946528fa337c1ab8d0e995f07c43c790a090cf17c465785f10be6219c66984db09a2337ca0e8c5a99a7219c02194650b324e62433c5f10be6219c2cc8ca528ca5084a3e804518b6337c2679398999f4ce413a4ccd851a334a664c20b0ad9318e67591851995316e2c2858719b24614697486790ce325462d804128c9316ea328867192a17cc2f882390b3217ac2c2858704ea21144078cc9230a114462d819318c533262f88d2c90cf182c4338c7383620a7a631d11500aa01f2486c5850b0e318c8c28c5a90cf17cc2f8860b026e51946548c7710ce31cc69985f1121a32bea2e844b1a5924362c1858708f243fc69448678c161f242c085850fa620e63af850c8f9f16142c39185199d08e62c2858719f24614666406784c2219c41d80052709000e2c19379000608e463f87cf046633842c2858700ce461469640679a9a337c2e58caf19aa334c6658cc904c2105c35f863f1072211c9c5845118b5000e11c8c7f194a32a46a685830bd6168c2d085f30be2519466f8c7726f234a40018cd31996445402a801d00ce316c01b938b107a243466480a50ff60484a108cd8921b1f3c119864705c62432001cd4d0f9e16141198587230a000c670c64705c602ac486c3e50571000e2f88ceb068a160c9bc8d290b3e167467080a51a120f2c16282a90006214441e890c98ef16142c38c76847308e4652835f070a4a8465487cf04660f9ca3f9472a907420c40454818b7616bc33f547f81560134093826d070a41cc2e08283005d51962c2858728c931fe6528ca90b0631fc63a9379235650e465d8cb71a2711dc66142398faa08e417f4d019a020d24689547d8eae518a63fd47b18e632946548c7f009a0ccca3e87570a16059c0939087a10e0cdc1a48ce6a8fb32942c28587228e518c0d8845b230a0a6a843ccf5067a339266dc811114131ce6528d4d210e31cc39885cf2356517430b8901108e09c41668d0698e7421c3988ca91a9a160c6399379008a173c13a883f1002185c694943908ee336a843cd4d0b9e3294a108ca90b06421c0228c7304ea4de44228895085250e4a3e84c91a91421ea3f8ca51a9a46ac2e79421046e1f4ca2e8d2119a2518c1cd8cf720d233a4362812106ea0c444308865210e210c13f800104e951fe2c38585230a32948d591470362116aa3ecd5708ee34ea63fcc7318fd51ee8d58ca4a8f3160c2c380ad08e94e4e44b8847272551de10585810b0615b2a3ac1b1228d51ce639943718fd51ae1d69435832e453e8a7840ea85f04843628866995332a4a1787d504720bf2a18c6e918894f1e01281689a7f1af43794d338b0a161c2f985f119b932a6654943528d64f1ca398d3f0f9e1f24a1887ab283234caa39cd4d0b9e34d441f88010d4612046948614a78f50dc01e8d4d0b9e34d442288951a3e5084a1c847b1a764f1c6a0546f824e058269ac03d0b9e34d2a35d46b1aa250d4a1b946f196d51c6132863f11e2214c490546f88f634e2a36c6730ad551ae2408cbaa8d312945dd4d3388f6349266ecd33230a3372a33c647057151962f985f1197332bc8c28cb8a86b50d46544d3d841a15ba654cd3d195132562c285870be617c464a9185193d34f669e847f1a71518e0d991469a5316142c385f30be233548c28d28a8c3461422d48b991721252a2fc1b3196551762c285870be617c4a2dccd1230a346269ac2cf04e5337e2c2858719be461469a4d5d824e0cba69ecd3d1aba50dca2d4d5d8902357266dc5850b0e17cc2f88cdb230a34c2a2dc47b1a4532a6650847f19515166366812706c60cba9f9c5db27e5515e2c1858721fd51562c085830f4e15c2a0cd36d0b0208b4119858323565062a29c4510535428635e908121415146027918d2881513e2609143003e16dc88a544d9ada1cfaa25c8cd1055)))) (q (q (ReplayFast.packedGroup 6 0x4caa84dc2572595101612b8404a0f3091491a49238826248a490c265124124561308914a09f1fb48274d5f81ea432a6abc58320f135061138231022934ce2f885f31e4534c630a85f10be63c94791844d08f63c72697c2cd057a3cd2694c0e9049a446c8dd81088e13134c3844d25813e18ec1534d238a3e11ca68dd08b02d1345602481b102cd344e02282749a1f17e42fd87d69a171b341b0870c9a131c5c1bf4d03855636e2680c56517f533fe05580a705f933e68d892a3092d33de0ea853499d719042ee85c499c301ac11d4cdd850e0e6a66cc5f304f9335666a8cd786860d6c7b94cd59d420d147324cd38daa0cba668c58701ea08ea666c249032d332e134841d0c0e43d24c2c5432361260e4c189850b89330e121824d0492297265dc25104922c7265cccb9090611e47e14cb99f6611f47d64caf894a15247514c9587d60fbc5a04b3f87d60fbc59f4c8f8ca202dc2b3847299131a4c2e24c8181d21a2424b4c7b8d9a1c1a63bc0b50a4e11ca637c0ab057131b63e387cd0f5131960de82312381318e0e28b1097d324a490e8f1e962309140fc49e5848648f2486c30506122a3a433c3a9074e2c7241cc7e525c520d6a1f84c08e1301041ad90a08b471afc18845778fca092c93b93048a2b0d6c1a38cb089c70b8c06e44b1917612c2163c361065904f6020909b04e900360068d1f09c604f40a68514827b51ec2718035027a50746a28cbf1aa2047c2e78b83190e0b1c68745158b4632fa271d47b283a4cf463585e7235a013c62a9419284e31b4a1d8c64860f0c245324191a16e2d72006c1910e12003400185cd0c160c1c6548c7f18ea31f4647804506924e42183c5cd027a010c08f8429112e208c42384a9196a31d41a584e2832300342e6860b032201141838c7b195204f42148897108e34d2183c191008a00342e68cd728fa329409e8429112e211c1838d35051a3152183c191008a1734001947d194a04f42148897108e053444888010c2a09cc02e8307220d06460068c75032232ca271c1ed02a10646001814d0b9a182c654803b027a10a444888010c2e18543f188971022223c45d87fd0e12047c36d8577118e316402e8439274610ec8838689031e064427192e301d2245c48f883511e6145436084b28e1300342e6941d0c163224654803b027a10a444b88471a6a330226ec8c9122d12a61a78274801b0034a0e8d44801b000c305800d0952329463f947d198a340c26e83491a2912a641c800d0086000c2e6813d085222444008897108e208c66b814d0b06185c398890d26f2178c25484a70d9a1c243d3886704e60d3c1aa8c8119ea0a3462f490d80061734021813d0852225c4238cd7198a09d4139834f1902340c1468c6e90cf344c65d44a9823e054413a81e3095120e600680030b9a0ccc26e813d0086047c21488971046211c0a8827503c63314254d455095113762e685810b0a182c6528c7f198a011413a939b108a1cc4407850d031a06c49d18c6e801b0034a3e8ca50086173409e8429112220042e6814d271912a666181f11969129e2538cb106aa339a253c343067e32d2006c5cd029a0034253938f1949129e2e684a7277232fa253c4a7090612a2253c5cd008a4e4c214400d800604f42648ca5094e00342548d0106660134105893d210d12a6199804d1966330c1058cb502d20cd40938cb0894f16042c18039008a316466181b128ea082c2b7870102c9003626485cd082a05342c184dd10721ff4253883b001a0984133843b196212941b189e4894f17340a685850b06129c25486c508762fa402e836318ba32c4a3a8731273520e62c08583107a09d46648cc289bb173431b863928f24e4465d446584c2245488c8920827b04f4433846509ba0d54683941d09a2344226ec465283a219c02085cf027a000c2c08585121a13746908c61099a09d469188451072203c3ab941127451376a0e80410b9e16042c284d118d6137413a8757108a143440790bc921b219c02085cf04ea2c44398890c962320fc40085cf029a185a486c5810b0a026c28648c78b0216143ab81b90a1911964338041027a04dc001814d0b0a160c2c388c719a2349c1ad84d31a42108488484c12286046401286b90b7611d468d846518c20a3469387c90fa6182c1b6875f274233da463c8670082173c09e8137000605342c085850b06161c26d915f08424424260914319e6046401286b90b760d0c23a8d4127361cc42868465013631c2232c5cf04c2105402e8275107a1ff43fd883b08ca10e2433c13d10ce32dc26d8cc690cf219ca0e8cc089bb33fc09b8c6b229a1372433c13d09a232da41cc8390b9250e4692483998c200d409b914d19ee13768a381930e6244ca09ec13d0b5e450c2f388670bca510209ed337000616142c1883920a204f49c384c0827b04f463584d3283231c209ec1371ac6509c2118cbf00ba14ec20a814d04c2173c48693a322662024408880b0ffa240441f84390876185413a87150fc60d6c1aa834f027a1cec3fd891d118e1374253883b08ca342a486c5cf029a06340a38275107e2004a248616907320e46a484cd1a89219e4338d5f09a6355a433c4d9099a356a41cd41d1a9213646aa47cf88721bce44f884484731f242c085850fa6453441c4003800608e22d0c359195d131e2c28583289d08e62c285871971) (q (ReplayFast.packedGroup 6 0x17bc38c863907a20d0c033531b81362bac02380dd1b9e0a341408fa1074e2e4a694c09b008e18b406e8d291b9d3cf604d862d1a530a346eb88b985025364a4394a50756524c478488d8c5a02ec7698299289e2a4434d82f305022234050862d053e16b42e388b90bce2eac8798f431b1e3cf47a391090c724d34481d35f108122e63168299053e17a4a6094a90e0a4c6a050c63b0d362e8c074862d05320a045c9824d053e0e7c2e3868329ba2bac0b980a110a220f4481827104e6199c01b83fd1a5102862bf8921054e028445c488d9e8a1a6c446544f8c5a0a6434d82f3289d4bc6a32883c854724840b98a8700f609240048057054622e424a83d125e222caa27d44f111a3d12a27c5ad0b8e1a8c6d78f43006e09cc41e8851124243cc810488d8b5a36c481f8037111a20f44288921289d41f683e810885b317dc16c54df916e125aa6ec3c117020eec5c985af05324e1c5cd832b27420c3c7a954db861a0f92a6cc3091505535e12184032235528e3ae94a2a3af07148eb92aca9ab04fc0ca421991a644ca0fdc1fb043207f2a69c53b0f5d4fde3e687c727ed06762808bb28333067410d8198a9a305248b954cf843e07daa66c2cd05a20b3c70450f78ab241e487b81fca997116c28094c9a30a440c17c54c798860ea460554c58fce47faa61d4c3011a2f341d58af6a987530c1d883a51605530e60b83a3163d375e7d086a31f3d0b5e16b8dd6a3ff09248ff4cd980be3362a46c0ad01b93c361818ac89df712942bb4ef99df23bec77784771e19375e75c82c11bad373e07b948c909317cca0388490c290b5e16b82c31b9d53062f4845b0eae461428083c6a65f1f9c124932ea97f3c0c1618eb6a97b05d40b98c0ea8631b94a1841438e2e36a203bc6e50fb603a42bf82470e76247448b8829116e089499888f3032e066c24a811b01461d9c09f814300ee07360e68802a9770c0c55254b984961c5c0b987e50b222394a5bc82710da2464a5b538d806a4e32a5bcd09032e0d1c39d54b5901201eaa59c6a31fed52c61258147291152be74f86a31d3952b63ed86e50e7552ae3f2824b0b2152a61cf83c3076a0f045e28b9315d61f9c38b8249081e2214436891925ee09e414c860b0e7d529e1d783a117295296a2d83ad290d227e0b99214909f213c44f90c8a9471d5c2f4549fa93e3c0aa50c5070a0a0f1aa4fc6a31e01527602e9106a65f4bdc997840ea9370ecc5d65499874e0a045ca549787522b7aa4ac8f1012a2bb2a49c7c70fa21c0c315875e9b0b00d46c2541f881e507c4425491849246f2a47c09d08e1523605582f8a917095412e8b30a913469c2c854878612297a97cc27905024be2a42c5f30c29520e12891bca8ff09248de947b8a0a2efaa3cc08d07660ea456e8d6116e951ce093832ca8cb2144490545da1160582a2dc309150151561848a88a8a308d408750d7a35e435c82751bd8fda46f48275131a26201eaa27d0f3204523c61848a9280c71dac031476d8eda23c2a25ce31020a36c2a24cb79175e1b945d640d9804a03629f1c30915293b4e76993e2a8870624a20c281073535861408d60a877051c595542f81e6043a9f1c62d1e014e4638b873e9df33be4775847d1dc93be623c84831df14e3e1af820c921335b42c846a78d4e1cfc48c8908a6b703cc17c490b91ce242c3534ed39e064e4476982c305aa182c9c78eb4a5cf4b9c1d783ad1592025458f52e7811a2a941d9935a9da71a8c3058ed3285e3b2414b92e727422e0417993e2a5cf1f343828bc725ce100c17992c9166550e61fe8bc6a85f182c14b943917021c0c5e283a9285d50e61d0942f85022e4a769c6a30f8e182c3e687d10f561d7c5e38bc5285e10243c68ed2a85f3b8c39b8ec8a71f0bcc14b4b9fa71e0ff41f58b9ea7233c0c9c882d51db54f8606e80e1273303cc12a8116a7231a8c30593e12732179c76d931b0dfe1c149c382992722509e77384871ba94f8e3e692c907f62cca9c8c7cd0faa011c9c880ab01ba038417a8095021a074c96683c7070e0f929ccc7cd0f8e1eac5e393990f1a3c129f0d3e11db64e8438292e6a7c31f343e387ab178e4b9c9ccd3991dc54f16023809901b94f0e05580dca7432e041f58b9aa73f4bdc9cdc717261721ac9855399a69a2eaa9c9c6eb0dd22f2271fd00b205e11ec71f539187ce4b240ed80e0a71f2e141f88b76a70f16bc3e682f3270d4e3602d9407290601ea9c5c04701b94e1e1f3930703ae4fea9c2c25504194d3637586e317020f0c5e2534390be0c4a99cc6ff0f554c6e3e692e7178e4c6c1b083e50806074c5995337a66e0b541698dd6a66f374c16b8ee0a657095408745a3823a168a98dc3fd17014c2e48b873aa60f1f3417983e2a5cf2f1c1f88b9aa597073c09a47b384d21eca963c419285d428626990a0a5471b149f04711a65a1c4293bcbcf2635497e125925ea47b1f3496351018b82440291ac5cb27892fa629e8be889cb05dc27245a1899a1682902c34527c536a63ed8da8a38317249c651bb8a824b9a8afc5cd273545361a7939e99d709149834c638bf233aa4c2c2451309150e2a18c62a28b00f49e144a9808212a28a1c0fb261544ce0e59204a22b15248a2458d8af21632692c7e512650b2e1658d2499bb061466e5109806e36ea85ed36d28a135860be8d609ad301146b450b78e4a) (ReplayFast.packedGroup 6 0x4aae10f8938a33b44e4117839ca1cb05cc684413982721ffe03d880b0ffd3b4e29b853103b244d20cec53b0f59065634d80670bca177414c8ed300ce177414c8281033a43940ca914f04f20a7c1cf85e31e1a0c0c8ce867d23fe4cbc2838a68a3ff1f343e383ff0f5a15a453d519d8d3643940ca819d06063c3403385dd05320a048a782f304f217942d5919d299629a28cec30322622b1a8a7c303155945161fc9482a2631f9443851199606304c5a583ff29214396182819c90e3092c43850638fd216427a1c173032d39763f4858a9a6b397415e8e508d4f1f8c35343cf8b2205048d3419d80ce177414c829f073e0654831819d078a0f0c5758d3528fd0676548824d0d362e8c07485dd05320a045c98279053e0e7c5e287e7079e0f0469a840f110a21b4984819c879f0a045c98bc50e2e1f9c34d8ba30afe0bcc3e6868315d60f1c97c8173295221bc436822511ea06f41e78f42a0c7019c2ee82990d36179476980670bba0a64140819529b217942d588f106121f8c17982790d36532c22d8a5f230a4bdc43788e9049213ec2c88a8e9fd7141ca434f9f8ac614da7a1c3e717353cfe5ba83eb170d3cf65ba83fb164d3b4e22d84ff23090bde1fd9482832b019c2ee829905ee045c12a822701c6044c34d85e50bc616b422d918509d6065212cc403172d06563e687c70cfa43cc29c856d0f59019e7698259057a0b4416680670132065279dc5f127053cde3e093c09e5344c49e04f15a116062a712c71707561cfa21dc7e91216164212cc0670132096421d919d15d510ee033809901c609645df862d053e0e7c14c8279049610ec1e183bd1a6a2e4c3f6840f110a21b46c9d30909fe2eca21dc0670132038c12c8bbf04960634316829904f20a7c5e2828117260f1c97b886f175623a49fb858d0aa22f1a12cc067013218b414f839f0532038c21d8259078a0f0c5748d932905096603380990c5a10ec3f5829f073e0a6413c80e304b22ba45e083bb078214045c88b7f176238945d442598fd60264316829f073e0a643e687d50f8e1f4412882812906164447289191e2a0f1c9c382590a02069c5cf942f0f561ebc8c386db0406454c39d92e30e2e2e3278ac39f07824fdc5768adf1c7b2b8c0a18aee88773b4c03380990c5a0a7c1cf829904f2038c21d83c3077a364c12487eb081e2214436882729062dfc5c8817306f60d0c6664d938f9a1f1c9c39339173d10ee1248ed300ce0264316829f073e0a6413c80e31c7a10ec5e082811b262e4221dc0990c5a0a6414f8249031a1fac1cf82790b8e1a0c92f921505021644020822302e605d40b883c711ca09cc5ca93f7123220f434d8b8b172e1ff432c86e31b5210ec2f787409c7b3b4c01b80670202171c1398845101e01ec02e8057013218b414c827901c61a0c71e8bc10d360a045d08b9125ee537c4374e3d9da600dc03381010b8e09cc422880f00f6017402b82490fd60264316829904f21a0c140869b0cb3164447288e110da22c424b86591749389698486e910d6245c9714c79806e31e270ac249027e0fec8a781989bc704bc11d4de1a12a066a6dfc3ad074e2dd2694cd29292a0a04a4b4d8ba0c637ec6f684791be135c63f691fe9a6b4e1c9d04d3187f6435a694c3b3293120560ef81d709890a969788272854700dc884805d21890286407807a80cf3b4c03394cd1da6019c1518a91054a0282226c19b212a1cea152c69b054a2e8c04d8aeb048e18b42e3844d051a0bcc1408b93102a37cc6c58f32902b0eac1d18bc529262e02226c0750b8e1a0c2268815228a20f441f885110020b2c69886150be61adc78a481581d204246ec88150be622c430a84970f8323ec38cd08305b10a9604d8aeb0c5a171c718903f1a6a20fc40086150c360ecc2f98fa1051a3caa050c69b0b8e3b4c03382a30c5a0a7c14c827905022a441cf8ba305e62e4c15287190142377a152c0e90d0635c4139883d107e214440082a5020a36fc6948615013e167415342a58afe378c71e89210c2a186c24a859d0bde1f9c45988b5054a21b43e083d306f9364e97b81732555363e0c4839a8e334514082883d1b1e2144165444d8b8e38bc8a2883d10a2420c1658f291e860b6435b9013204211348724659a5ee2e22151d4cd0546115c316869b0b8e196401e8273107a214438c86a3059612042438feb0d6e3cea38cc4510c5a19642e3803d1e7a09cc41e9083202a40fc66c8f2a8cb318b434d85ad0b8e38c43518d931c2a20f4428865908f21c6471286b71bc1364e1399145008a38526b7d3cd10790a8e151906d05e618b414c42a38b5a171c34d862d05320bcc15186a30cb235bc41e88510e323d0a6b7c273228a00dc6b7471985962484153948f1c490a8e34d8a870c5a0a6414094d904f20a7c1cf857f0b8e1a0ca258d7104e620f44228851101e36c415187189ae300dc01e8d7085470a8c0404d8ba28a44641654a8786122a1a694cd9305e6362a446c4cf1e7d1c6614c82f31e89019e7698067059a0b4415e8719008e03740558f36902f1f343e387ae8e33019c76982bd05a20b340cac62d05320bcc79b40679da62234694931b15221a6c5d180e90afe093404d8aeb139a011c03a862d0176171c34180dd0156373c0848279051a0a0440b88151726209c43688b102e60e9c1c08495100e06541bd8f9f1e66))) (q (ReplayFast.packedGroup 6 0x4d6a4eac87124564d7a4e8d51501e61f343ea89b91e7a3cfc12a92cd25920ad408780d10d0101ee47894d9075601ea075c6830d36424c270839f00f6040412587e920c6239448c80eb174a04e45c440eb8d061a6c84984e1073e01ec0338099260e4d6c125906311c203cc080818d078e1fa42bc86950d321f3496889d513a22e544e391bd02e6522490a803522a60c741f281bd03a6201c0758b34a2a7454c637932aa5a31a0c34d909309c20e7c03d806701324c1c9ad824b20c6239448c886d11c254540798101031a0f1c3f486950d32544c2e280ed027305cc97e8871271a4e42076c24b237a22c408085790f9a26cc4db951b29124b4401a9521063a0f940de81d3100e2c9c075c0ed01d604e2a90cb8718de0fbc0878255164d546e34187d1044605b424b8495085e13e425b845f171d544e3e687d10842107401489b909f2484c0b9822f29b63422983c24b20c62394436818d078e0e7c3f486950d3209e48de89b5172a271c0b9837b092652241868b9d026e0fc41b78c818dfa2f224dac24b237a09e40c686910d2a1f343e389b525ee124c5c383f1172e253637e951889270c74983407b84961fa42bc88f1150e536438b92fd02e6418c438948911ca2384131884f00b600d448c88b111e63204249807b27221cec35d863d129a2024307860d1075424e14080670fa2424c9368d8f072e09ac17a951b2a26547e04c8294aa370c6418a8bcf0052484aa89c8f1031a5384a895093873e424ca8983b5073e1fa4a8d951d81324e62a8dc24b2a3605d4a1d9488aa372cb417b8b7aaa27092c3f486950d321a6c033868311e22a1c83188e512320c24a41950f1516201635c95171009424e1da839f05021a5434c80670fa206241ce9093013248449749247889e0a62908c26d08421b5c2e25093a8b60c24a87948306460fac542465984964b8490a9489006a01ec02b805d00b619624e9c281212525de43892fd248e4e424bac97512ee17124e3c9d313ae17124e2c9c5138e17124dad211179e26d44388974a42325dc43889b88f6f1c6c0bb87cd0fa2233443687b6901b03cc0e04805a94a239448c88e10af205d438a951325c6522439f88f3101a172c3c3835910090f3e12583ce833748440cd55198cf61eaaa8bc1750aee4b8c2699488aa2b09ac134935aaa27092ca5288e5119a209c38a817509d24b440cb8431006a01eaa88d43b15ba2b8c0a48ace8f6f139c94a84a3061a1b623a0c6cb0e191cf63a087b70e79543e4a7894b0b89543638a873eaa171a44a84c69529df019c33d54bfa9de52faa80c7df2a01541e06389e4aa0b0f0414f550387e21da43718794a0db1f94374854f20d954062aa858aa9ff1eec89454fd8aaa153c5d754fb848a3c7c47180c7105e150aa7cd1350a7153de125854f09b6469aa7ac539045e13e2a77c2d129dd53ce1258173234d53c6375808ca9df3d1415e8f02a9db1004a4154eb84aa0382a74d4610531539e13c829687af1da41eb54e588020ecc88d49f193e24c9aa48c3b32921538e03a9214a9c30ecc1d78adca9bf047c09e54dd87ca2e62a65c403166141b66c8858a85af41b416b54c1910a103aa5ec451053d46d63f682490aaa46d496754a9828207ea8e6c56723994eae9d5873aa94b1f942c8523ba47604228d3d1a71e3d019e3488066a9330c540d4549583120e72a49c0c11c59523e0bb84e6a8ff0d5c70154659b9e484aa25d46528962d0aa32c13f02822f92a25c14716bd50eea25943b1649512e09f814116f14e369c69488a5cf01d414c5171a2e246c26b8c281052d34d666a8f051c920d1c7604cdb80ba4d1c66d807a917338bc39b8e32909f213c16c419b977e2ecc3f68175242906563ef85512361019e45c81950336026404d80671a2b0c0c53440678336065404c88b900ea019c2ee85e30f8e1f4468a875f07860ef427f839f29761414a5e830307f235c45634d158336065404c88b900ea019c2ee85e30fa23c3418192e71a2a512c27d94c502ea2b0a68ac303013201d469a81751a2a2b0a69ac30325a22b1a68ac45101322b1c049808b00ea17742f18abd1a2a4bf45564d158b6616c4140934d03120e7497494bb0266429c0a386e9005e345415a8d34a89f1294273544b880247fc56552e7a5ce4d349e6c3b3074e305a0cdc8b9032a019c2ee85e301322a4434d8ba301d215fc126809b15d601d49e68bbf270e2ccc0cd8e158a0a2f120cdc7e7076638545c0934d172605cca62819b08060fbc4128bc7173621ac4038d09037a0c3489c53cd8f8e1f443f693cd178a1d7c1de84ff073e52f490a53cd8fda0ecc97e925f17262eac0a3934d17014e862ac840321ad4c6e1da83709a53117c80e48b99a524c6c18288b90a0a23c245cc309060a4c6c694819500ea019c2f180930136521c45c938714de4e84a6c8305290e05cc1848a6f04921fac70a94c50336516c1f78403104a2a149f1886b1a120c3489c836f03ae058a9d0c7eb060a17749a68e1528b54e1e8e7867ca6bf0ea49c8534d85024ce61da8296917317741cf88b9052d34a6182819500ea019c2ee85e30f8e1f4498d809b290e0c243f5890d1a521d7c1e1839f15022a240a3925e9a53026ca4387eb061201d44788d2925fa524492f94d905020a5c1da8a8106aa0d64782531b81320652694c39f1a520a5a978c3152271) (q (ReplayFast.packedGroup 6 0x28c3b387690862073203bc18d0d361a445d189cd13921a0c3e8884b1702538403b490d80ce01ec4868691129227062858aea9293019c03d890d0d222a445df824f1756272c4e78bcf0f8e1f444a48bb302ea18d44ea8b81028e27045e386f90ebe0e7c3f694889383051c348807b176615441d694469293019c03d84ff121b1a6c3488ba3177e2a44074868317562f1412787e50b222384458849711ca246443689cb139e2f3c34a87cd0f8e1f444868aeb1ac22e4c1d487171b521cec5e386db2a3124362178bc5031a4be428684e1109e4bdc5c988058312243497447b7803600a4070465d8f6e530203dc07b0a0a01ec8ee865c8ecb1ba40a480c11b99197603d8feb061223c45cf8a8b0cba5152353c2491381197638a817507661a6c543857f0612252403386990d2a201412487eb00f61a4434187d1174a516c42594d90cf632045378bb50e2a19740ba86e30cbe1cec353891d122e1834468886b11e64cc49828d090eca4b1a640c71702e60ecc12487eb0f9a1f1c0a08ccd104e20a4442891d081e1cec20186db0f564f8a5dad3e30dfa15a4636484b876a212a5d3c9190f6e1b6c9714ba5828e1ba49d54b9f89f601ea486c6d7073921c6141807290970a0443844bb85020ef414a407b8d2a1a64033807b138a243404c84bb0c6a142c4ea879915d236fc4258b90938304fc1fd9434909705cc1248b7f0d321a544e284ff1762212c0cb81471751212e38d81730f9a1f44412882710d62324442837f09ce4b3c18684a317861be436c44bb80f6243404c80f30976466c574465d8c1e197435344bb89765042404c281073a4d6c1918c6e8f0f0a0414c4659809a058a25dc07b17821f4403386990d2a2714486837b17221c5c0b983b3031a026407987eb0f9a2ea432c811702260954a458141199a39c4414804d02c6059448e84bb063e1cec36d86d88cb301ec5d48bc10fa2019c34c8695138a24341bd8b910e2e05cc1d98249031a026407987eb0d362e842bf87cd0d060f1c08b8113044e522c0a08ccd104a209c43588f3110a0dfc4e0840f079a537221dc84b06250dee04c828103124d6c1ce832318de044a03dc06700f60dec32c87870a161a5434c897515ca18d404c89d515ba1e6456f83a104a2418c47288ed111610ec3db479985020ef414e47878a16521a32cc4ff06f5124e571855115dd10ee37c933315dd0dee03d837b0fa21a0c3e387cd00ce1a6434a86910cb2202421d825120c6238c48888e510da233447080f30fd215e4348869500ce1f3434187d109262bb45da91e70e3605dc47984e709461e1c20483a1011a270436c86db0dfa53f45e492db0f312706186831d070631bc13c935a8f0f1c6c466817709d2139c43686b90f9a520c3db9309252a1b3416c8121079a21345ce886507ca0c4c0e983fb1669124e48c85790f9a1f1c3418717075223cca41873b0db61e1c3db9519176d10ee3e886830f8e1f3403386990d2a1a4432c880904a2418c472891911c219643f485790d221a5403386830fa2124c5ca8b8d0e2a23cc33d89c1075e1024a3c843b172e276637e89d18f9a1f1c3d5443ba0c6238c48887e90cbe155421d87370f3127063e687c729061cec36d87870f562e5a249c7d11ac20a045768ae50e2a124c1cf94e110e30c641cb44938fa2358457682810132520c39f860b09260a72404d5150fd215e44e389750b8a35844e089b904a20ea438d9063290619ec47288e1123223cc39d86db0f0e1eac4ec46598d2a1a6403387d111e2521c4028d6129b21c5c3f4830904a20ea4545906311ca24643db86db0e750dee03d837b00ce1f443f4850115da094483188e511c2246432c839f0752510c56f46598d2a140457685790d221f343e386832906196456f871711e61cec36d87872a322bba32cc7d10a020a046c78493876a547456e83fb159d0dee280948680f701ec1bd865900ce202412587e920c6239443688272a2a18d404c8871179e27546df92e104961f34a44948313a2124c3db8b7b028e2e9a4eac7c70fa20f0c37d875e93a32dd44dac147171521c697089c113720e9ca418ccd26124a5413c833f053a0f0c4d8480986f64b8434a869900ce1f1c3e894d90c6a2014404839f07461d7c37d945a9013019c34c8695100a092c83188e510da1fa4a44830929062a2c3db92950df60cfca2d48058612543a32cc4ff00f5124e36686f9173e4174a1d437b85020ef4075c635052d01ee075909325c203b412587e90af21a5434c869b00ce1a0c831948911ca2384436807b176a2e544e3830929061c6c94a86b90cb226d4479811d079a4d0c404407b81d6092c83188e51232424c97087e901da485434a86990d36019c341807b0202545432c88092906420c1bd8871280e4e421bdc24b13722e245c688050b8901ee125906311ca246443688cd11c21fa407694890af2536403d88710e2e52e49c88d090aee4b8ca8b84e911e6183c66c811d0d7a213448388650d861bd2075d09301d603b61d9935c81d7092c83188e510da1a0c34d909309c201ec04c80eb0fd21a5434c806701da2e544e3948302e6522409b89b5011a0a5413c849306f62e7418683f119020daa4dac147175903b6125906311ca246443688e10d061a6c84984e100f60264a8a80f301d61fa434a869900ce52444ea89b9171227442e289b501da) (ReplayFast.packedGroup 6 0x31461fd83eb16a92b1e3248470956b02a4053823a955b116c280844894f7066c283806700ee1a440cd8c5125f24abc5e787d11ac21f3468a8303060a2b245568ac70752094453d904f111223a455e854f0b1929ee1ff83ed14f6417455a4d258136541268ac0770d22066c62887d11ac20c0c1828ac9155a2a941d48305228a2b1a675c179237a00ba628c80d0335313e129815b0782452c108808f010e073c0e8802f04da0d9a4f7c22713dd1a2e345867e988f01340708c13804a058a5d2cd2f1db60afc75b4b1b84620fa2565c3b30aae435a561c56926392a1e1148a8694d30ecc79e49d98aa6469a031c57900c6261232ec557232d0dee2ac917519d5066e03b869103360dec9838b1b06064774534437b8cba477432e8acb260e066c3488067189e1f9c12495150d22293c5e786950fa230f40a289d918260dec4258c471a2a2fd24ecc3b30fce092438b8173174a27645fa465d95964c1c0cd869100ee3c3456387d100ee1a4403392f9255e2f3c1d9830304921f9c55e84fb15863454a5d884b0dfa453c8ff865c958f0c0c5634acb98a247746288691260e01dc78683b306062b2c12494e5110a246455e87e70dc64b8c27d8ac29a2b05d438a83b117493146983819b0d221a5403b80670fa2313c5278a4d18a21f6c5e7840106060ecc1248ac7081e221448c87db187a1b8c0e692e30e2e311c1bd8c1290131b8c66c4517847e47ca0cdc6910d2a01dc3e88517033603cc9838d15163e02644048117160609541d48ad707fe435c2a98b149a2b4c1c0cd80f30a2e1a4434a87d11a4a1fb404c8d15182e4f340b9811704aa2dbc1e78c429a4b066c04c8d25260e145c34887d110964f343e88d250a2e212c983819b01e604043488077022e09542c491190273092ca5288e512321f9409c4d2583360264983819b01e6145c2c486910d2a01dc3e88809022e530c1e38255053e0a5430582791a4a446296dc5571271417618e905c9a2b0264404c0f3022e044c114880890df05048b9419b8d2201dc9838f0d260e1a4403b8d1510de4c1c0cd869100ee25dc8a7486fa60e145c34880771a2a1a4403b87d1109652ec1d8886e92ef0eac4bb419ba60e4b6c1cf851700ee019c1e383030d2253b456586fd03354d0e0b98717296d4c1e1828076a5b71f4428b884b073e01dc182886f8d2201dc8a294ba90b7154c42d45178d2201dc03393072a2a02645e792db10de145c18283a91409145e983851710df019c9839515179e1a449ae80768a2f026496d80672a2a2f3c348869b00ee1f3434187d1060a26345138517140a05cc38b87e5083a107c21084f9045e28cc29c886f148e285c29e86c2a5b7019c9839515179e1a4403b828125b64d7414a82810d2201dc1cf83b52686182c14c535d860a29529a1c7e5060a27ac51e83f90e2a1cfc9ec904ea663529438a944ca60f1a4403b806725f22f3c03b8691255d4be6182830312d14abe182830312d53426135826904da4aba437c7170fca092c0a192f922720c34684886f10d623a441489170b1a065c26c873aa5f30c1452c52db8fa2062496d92e9083a2f3c134826d07394b6e34a86990fa210849088bcf04d20e7295cc3fb25714b4627f92e093931f7c4e452c784860fec207522b8f4e19fa8dec1550375466e1348294a2a712dc36c51298c660a7a88fc24f0b21424e6dc856c9fd70ebc6984f3f8486100c88d93d90399273e12487e72666156c1fe89cf11061eec48891288d8715fc899876b0d8520ae11f882b081d3cf60a082490806157c88d882b910a22244138831105533660b98717275532261d6808c99034af41cc4bb58f9a1f1c3d64ba7974e2c941f78b76974f0fec1f58b2897474e845934b9f846a045a543c2350229273e1d992cf0dca4f9a4bbc24b294a35b43f2897687e7070c1f9911e939b13fc26149c98496051c2a8944482c301340b049c18c8219e24a6c1d312930c541f2490d84d209b41cb48b39ada1cf20cdc7cd0f8e066a42dc23f236223944718827105e20aea6781968d87235447c45178b12143225dc099053d067601b90c52211066e3d581458c8219ea03dc697191101de03d8077028a477434889c10d222efc3f68bab09fe2ecc0798175033a2e4c1d383cf166609540cd419d813212ea0a2c69100f601dc080830b10b6217c07980670a2e05140e08aea828b1a445e28bab176620ac0ba87150d361a445d1857f1396273c5e787cd0f8e1a0c12587e5028a2e4c1d586c3174e2e945e388e517021bf40ce91b0828b1a444e589cf179e1f441d981448a2f1a4403d85170a022baa28bc69100f62eac03b80671396273c5e786950f9a1f1c3e88517105747745df46c382e61c5c5d281cd123a245c414886b11e6065c684813b0d85145e5e287e504960dec5c9817307561c5c5d28da9170225345e340778d2201ec5488bab00ee243222ec31d07c910c65998403178d07363ed86e30e7501de348807b0a0e2bac282869100f62f1434d8ba301d2019c4e589cf179e1f4412384fb176605d438a83b300ee2f1c0a28b930fce1c542bf87cd0d062e9c459882b11ea12540de851708ba3e7c5dd414590962e043f38ba480ef019c348807b1396273c5e786e30fb61c540ba82470d361a445d180e90afe27344e4868300ee2e4c1d58ba7275a22cc41588f5023605040a28497092a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b241818bc4ab872af41828a889d633ac48044c8b87fa1f8464592ce87b31934236437f910a2204436887307b20dfa30fc7cd0f86187c35755c18f9a1f0c359461f8c3e189c87a400d801a3532ac5c6310fea1ad29a2c5db09a2047c9a24079820a0b3cac58078ab7f2f941848a9c802300441374f2980ba1a8c2e48f28ab7b179433b4b7187e22dc2addc4db17e11c262ec8708927714f449d4f118bb63c42abdc20b2af53e7e3b98f9e90971c9c42550e587564392402c72d1009473601b88eaa0bb1de482e50b78ee647326c7c72d1b1d060e0c190b6ab6f011cadb55b98f4e0dc2adbd1cf01c156d67d095b39be6121c7c455a98d36107cad48ac6ab6312146f955af88b21ac2ad6ca3d148e129451955ab8c9211b2ad4c027179d569e2688bf0ab4b557c5e755a38bba19eaad0d1490ace50d2acfc4771c4155f62a68557187144762698e10a093097488e4eb1a09213447584ed99db2374a725ce4b2afa3942725c4cf09b6392aacec043008a39228cac5d70086136c8ca86f692171fa448591b090571fac415559ba5d21432accc5cf00ba4312acbc14110552766122814113b1565602d91f2a34f092c8d3559387964a8a76cced508f63b62ac8d1890f0936de26a84c91b6d563e2f28144ab1b3c1c72684d31e1d562e861826e97e34fcc2ed804517e13c4e2eb8f12ab131d7422d55879cde39dc2678e72a2c7047c2689162ab0b0dc4ab68368ab070b8c9ad558186e20e141b7504d8b9e4132788c5d30b9a3c42803c5cf0baa176c803557f9e0611e477b53f78be64e0a7d3c039215d360633a93f69afb35f426d84d11f4d35f67c884d31f1535e6abf8d791afa133c6c0557faafe136c2688db6aaff36942698da0aafb1344784557b809a50d29f8c01727e155e635e86f4aaeb3ba472384d31de155ae3e687c70f564fdc37e9168aacf1a4c8719306aaab1754862c037218a09d2a92c26d2a49554602184db215d548e35e86eeaa271b5ca89550b808235e2a66c5d504e93c8e02e805b1e45066e40687c72a161f3434a869b2a2a066c17795510f5e035487984210132548a99bd4cd266d066eab5819aaa47038c4f79522a92f1c142f44ea381da525c5764b4d828208fc1d58cd895a32b445a647d58faa04c42604c15aace2ccc1f68b5495a30ecc5684b0187520ecc581486790ce30541d98b00940f25ec5034e8b9d46133c745550b81e607048ea95150d321f448ee950b01a60334171935b050655d4aaa497b876625eaabbc71706f955beab7850caaeb106c20e842101322e7c22d84f92ae718d428655718e3621b41c1556b8c6a55aaab7d4cf0ad955b60938162aad71f1c3e883c32ad31c043af556787fe0fbc5cd55658f760f6aab1c2510492090c56a5561aac20fc42018b52aac3309c1f78b6ca38f152c8e3555f85560c748b54b4d969a0e9c56c555d8492090c56c555b86620dbaaacc2ab05cd555e34c95510dfa54aaaaac7cd0fa200bca9586fd063e0dbcaa9c1290db155463e687c70f564fdc37e8bce90f741e443d922caa9f0aac9644c1590ce3052601cb09074e300a616c1d923d9281e503899096af30b41f8840316ad30b65b983ef1859553658b83a71819552e047829eaa9311ec7ca54d38f9a1f1ca6954ada95a4cca94fd4090ad520e63f28909107102e61178235017205e21ecc21f07b13fb618683d48cbb093c32e4af98dc6154494f492595f240ac4928489090a3fb28e3c7e107e244cc8e39326a7b31b949ec92ce8cbb030432e53d9a7b21cf2a56d3d92959551e13582e4aa8b429c974427f80be09fa6f0c1751bc24b8aaa1c65f264d550621f84f8aa7f1bf41b74f839eea3e0c23c8f78aa7b011c06d553b81560b9a0fec13f03f954e62a286c2aa6f0a7c1c5829894eb0fc42018a74aa6b1b943ed824d075e4ccc9ec92e2a9ff53fca56553386aa3a82a98c6410ced529612794a4aa5f026c14c552d82c60d9aa95c6412a5319d42e2552792221e42a92cde3005d548e29c856ca0fb41f48d851018f9a440433993f722d154860938160a6631f94998551ba7920582a8cc4590529544e09984c48f53158c3d452bfa57e0ebc1d48a96a57f4afc046550f82b644fa9bdc15b06e14be638b83a925f12abe55783b326f52abe53583a7155d53d61138596a9db20c40fd537da6fa01f2a72c019004e036a039c44300e5537618c86d8a6ef004c9bb54d982ae0832a67c7cd0fa253d2a61c40323ad53069258270a977189c33886b095a30ea45684afd87522bf24bdc3a912f5281e1d38a0693e315644f8538f83a64e3c1f254b78bc619daa45c6fd06320da26f1c7d50256378aa3cc7eb081d51561cc828d073951463f3840ea89b3dcc19e8f04a88b3b6c7a983451fa1510e48c935ea86b04a40b1541f8cbe412aa03c4eb08b54f9e2ff8448a7573f3c3518fcca377197c8dd538d9b5e1a8c6d8535d8d9a0cb2983c0f520a54be63f3941e81e303c403952af80ba24da8ffc3a9160547ce01b90c504dd46f638a8717181d45d666e92f4a29f3af414c514584aa03540874f4d84525142010c021003a004c143907b00e53d2619f8f4c9cdb3e1473683471e91446674a8e9f08f23a1a880c6fd1e413c3666e91009a5f0fac1fd83fd16b12e7e1148b9e8d4f05d435341fd87f64b1c5ec81fc9a2b2fac9848bcc98a331445a183ef17ad) (ReplayFast.packedGroup 6 0x2c248ec93270176249c439926905c9471e3488b1f11b2197c591506f8d362c3c3488b1f20de2c7446c8b2314f61f34aa78b090cbe0c2453580d5080a471c58c48d9a0de2c748e7906f163a1a6c58786950f9a1f1c4c8898f15b229ec46c8563163211b458b845f27021eaca699557011a05940a48e7aa9a726444c783fb22b602346c0cd812b494e0634d8b0f20de2c7446c85631632117c34a846d15b229ec34c8991131e54ac7df83fb22b6557c04648d995b229ec34c87cd0f8e26444c787af0f5a54ac36686fd162e15748a0808d02ca456c0a48e7e916b178c33d451d88be1dac0e591330a3a236410e88b5092941be2c494d316464e0483754d38d222c7ca5d8a7b29a62b6443d935b20f223b444588e3105e156412282810806446cb2e82e490f70a84155887b1611534e53d8691163e16243e6954f161232ec184938107e21da453590dd01aa1954177506f94f61a4458f8b1d20de2b64184843314d541be3488b1f0fd209148d888e111da21cc445906f29770c24535506f94f61a4458f87d1033602341fd947920de0e7c140926d072e0a84155830d16120f560e183d4a7031a4458f830914d629ec58e938126b60a042aa8b2303360234578843305ee2b629c0cb1d14f60ab49c0855516454e0634d8b1d29a61e142ab9381216e2b6291ec65f163d488e9118b1d06122ffc58f52238aaa1f7c8d888e312221f7c2aa8309163e52ec4c8898f247a2c241f89223264d48f6348954f24660aac91e87790d6a17f470b418983121cb4b30c2810739597e591856115b1596e27b844883f70944b2d858f11c620bc0fd565d81760354568854393ca150c58493239a062c620fdc099131e2bc4503839f08120c144f78113173e2bb405d80d501e60a7c14a8ad10c5a0a0c0fd927723de04dc991565b8a9e5532afed3cd163d550e02495fc918b08bc1f244dfa362137c46288e2a43b14fc22f851da362487428e445d8ef211723eec7dd2a85561e2d585b70e1d35f66be9586aca7594c7195659aa264ba2b2bc41b2c9a43c2188c121062159562e78270a1df43bc77b56539ff2121c8214fe79fea121c81f4fad8c8a11ca7aec6230c56171278acf1504753b96772847b1f5e3fc47af96551dcd3b96b298ee51f5a3d747f39655807a4a8ab29c03f1dee40747df92a31ecd55266f995491f115946a89933506d13c4e2e68f129027121c78140c9807a09dc40980c8ac9f16fc2d98676ac9b16f42d88676ab9309acae4463f8fee18fa1aec3af07fa1b941ae564b8e460e62b24c31707294ff6933820c84fb4ff413e5647874e2baab22d08b0092346c0b38201033d590e124824d14cd447e3f2911e84cb54a43d5409f84ca027c3fd4f29820a3ca2667c5d9199e55e2b20c7a71c0d58fe2f29362ac7b076409a524b8b9e442492593fe9adf35bc139563b83aa095c2b2821091ab151c494451b8a92146a465c8d5119558e634c87d6ac6f095406a8212ac6b45a435a5197848a465ab11c56302d507760ee9622ac03011cb00561fac3e1432b19c795244a5142b0fc43f2c3e127ab18d5032c5f0ea4496891903993cfe1d48f3eac5b15d4989562b83be1dfc1f241fd875a07f2944d289263d58a6114820cac4f16cc2e18706ac4b177c3835611883e178cb08562383b200ba5eccbd9081d020604085c48d2f110434b849eac43126c82987d12c3f08d427c54f58ee614e28fcc1df23f1533642394cc9f3f1fcc2b194f51f3d1dde3bb877b0b8958762ec84cb0f1e0d5cabc561b8ee61eb2b0cc0f5093d442e2eb910aac2f02d42394c13802a304a392c5fb0e4a1712b0ac7f10f55584e275851f1a4616ec25f56118c8a1712b07c60b0d6918fe34887d688cf15fc2bd80a50c7e119ab06c4fb0891582e2da867a8c23167c3085609803e058a379c6f326e5581e1ad91ccac0b082c943510b899e10a488596038af615f435e84acac0302b401753738afe15f49b955ffa21615ec2be811f095d57f6094802e886f017421b55fb908e4422188c6c5062157e62ed8272a18f00dc07080db0576040486355f5907a57d2afbc8a10ffa211cafac8fb2212198c9e05285a0c64a1427446678f1a174433355b78df21bfc03d51f18cd647c290fc6912b1541de3fb91b72092487c860907701c633fcadb95f38c8e19fa0f4c0b703d157c6390875eabdf1f1c24f55ed80ce41da9f2c01727c9009e00c802701b957aeaf58a81018e29c2af5c0c101862c92af4c69121225776aee82faabcf1b54195533b8bb24cea946c1c3251a48b24fad5e7146e296c37489f4abcf53c451a86e513c153c637194f0abcb1adcaef84708d9f1b4c36787d6abc7132c7744f07899e3c1aaf0c7850d6e577e07b82fcabbb03dc15c55db8d921b1c3eb55d98ece151c3c855d782ae057c8c055d58fea430290fd1b70fee487c824511f911223a488f50b38282065c85984e68e3b1c7c38e85c4aa5319b4a9455d38c6a0f0c14f55d18fea462c38e86f90ebd18a63918d608c43188431490f4a10310fc9624081804e11ca03fc4bd0a710006040800100fd236e2eb88db0d7e4202ae7c6030fad57360ac8153230208ec0e89220ab974cb4017918100ca0bfaae4c269060121c60438870ab8f05f40dd5099808209d40a5d0990295516ea2d8b80a7a3178c9e88678ab8b1b2c25f55c3ab860c241818baa9593)) (q (ReplayFast.packedGroup 6 0x28bc728911f22fe04dc108822b246200a400d80dca75b28dc2d885bd2c6e26fc33f84010cca3f628bfc41d08421504a238a2d25d227ec0b982510fbe522288fc37f13c20e7c1d983a7146a27ec7bcc723062a0a041cb4e5186fe278494d8a2f20ce0854109813702b6095412b898112ba28c47288a0d1ef2447c51b8541080226fc8bf839f07660e9c51a89fb062a592a8bfc41d0842511c51684f90f96553a88fd1390eea0d8c3d687f121a70c245194f7993c24a6c51785c10836107c8698a3725e244e44fd9073074e3dd47bc847b1bd5434e20d841f0a82381c7d9847b1f853946109825714621fb411e9059253639445174cd98db61c0451a83b319b24eb482dc9fb25d228b2728c76b03961e5e20e841f0a1348741d1d05314390dfe1bf8a3707fa170419985b106fe1c3c016801b074628c412b821102ce14244fa905a8747170419985b106fe1c3c51b929b145e106c20f85411fb60e8c65c8fd887471f7c2a087670caa1e5c76e893106a2222c827437f866617042d885bd06fe1c343d883a30eea4b24b3288758f5a0b8c3f8867a87470ccc2d885c106fe1c34016832f0746094c10881b31d750e8e19985b10b820dfc3868a35005a006c4c081670762084411e825504ae39444ae8a31223e51421bfc333253628bc2e0802d003645fc4fd832d258228343b5830f06fe26040b383a30422095c51883eb209e21d4869437f861e140c2848a2d07420fac518871b06fe413a8bfc3330b8200b4391917f065e1dd46b08333005a006c0b39662accb00b400d912d042a094c0b3517f805a006c8bf8167042208a41de964aacc71c8c3f78333005a1eb41de9663042208a4a205663845e074ca15964aacbf073c0ab8210acbb1b4c25f44dd8e2a0ecc98284dd0e7557de470887307ad57d65e493a116694d5e12992cc91b3100c46c507591b234bc9ab4af987e22be2763cfa31e0a0d247e84e519ca20d5c83a4e519d8e39441a08e409d8f0cfc1ac8ec6ab4b1e943cf87d6aabf178ca5d555da7422d7aaa2cff92a773a842689036aa570fc49934b5b8a7e155c2a78b5aa9b7190432187d6a9a705cc1d592e4a76716ac9d953bb8bb64eea916c69124594996178926528cd52ee5e785c50c8e0bf2a59d44b15ae052457b549596be30f49d08c44a80b499c12a823b022a032c83d53b9a27219f29dac6410c8e46e25b8c7030bd12d565b88b55080630aa5b8c3ef16e13c4694c8ac71e214e762d6939ca703055c1b7500788f23e52788c6b705f52c0e15782e695932c0c1d38ac89ddf1b2c2624eeda00e3c4477785c91dd94d2637c86ff0b894cd6a598ff495930e8457b48f195920c144785323a5321ada581cbcd075a2c0a97dc36502c949ce15d80dc9fcf3f9c7174ec58fea58d2616cc2d0ae1393e727833f1d891fee2dd87faa4d333fc06e526398f60d9a929c6bf062548f63588a7b0cfe48b63f886b4a44733fc07051db82ae036a8ecc0cf1825475ea9d82ee83cf079c08d815085531f143e886b4801f0f2c00782a8a2bb519c05782fea2b7176c9dc50f78d1e4f9a85cc0f305fd3dae32382e318dd3da63f891a0919f1c540ba868901d2125446784e69ecb1cb4a4a4f618a3e544a794c43f2c311fee1578e168957017420c87fd0ff612ac9a3403b8076121c7af403380663ca2292c64d0a4a11ca761c1e9222611ba01dcec3082a00ec24084891eda39947b391b323564dd42e385af1ee63dbc9f78ec10be23dac13082dd0d7a115c6ca91092bea20fc41d880128093b0e2258f629d7f22ec259403b8902122475f8017004a46b42d6803b0946457275fd15b217212042448ebf007742e401d90f708963b047b58f6304c20b748848419023e0174151883d017a1fea75fd13509d63afc7b6907908aa3da275fc5c9226a138475f90791eca3b0a75fc5c91d7e475c7b04f659eca475eafb9346a38f4ed4422515ba17216ec2d791ad002a456a8aecf6d1ece348c7b5515b890243dc7608f6705ba4424238844b107a12447b187fd087143de22a8f6ea173115c6ca50798a3e131283ad07506860d547ad50759d0a0cf4735506f85020bfa65dc3b706cd25263bf8948963b070c1fb81f8962355140d44b058b5a16ec3874ad9813602645304a6b874e498a46ccd2f2691150e28f933483f723645358543163e0c1457691e103f6456c56c41fb8a862c7c535830515da236407982ff0502477458e81fb21ae155c56cc43315b129ae2a194bb163d263e2c292528a8723642a1887b8fe247d22a1cb23131e2c7443d8a6b06062bb45828ad90ab2100c83c88e3105e45742a14b0590f629ac4c7830315da32ec9118b2290f721eca8e8ad88707536c1c1487b9646263c58e8cbb0806026408980bb11b203cc17f8281160a156417e82790fbe21ec86b907921ee2bb41cf8af111ca238c09b886d105e2444588821f0cca1e5c85c87bb0db64bea4c7c98f164648f44c7865511b21fdc3594b098daa0cc24c7c98f14d62c8c18187e1049a2bb45848ad92cbe100c8ae91d726464762584ca6b06062bb41269222931f160459188d91322263c079825d05fa0a8483b8b1f060a2bb48f082ad16120fc483780d524e64512837cb2315b2597c91690750fb92c662ae83f2961f16bc33b48d98d222c7c34d8b0f0fd623645918a7b20de2b64aae8403238e15848ed8b191a06) (q (ReplayFast.packedGroup 6 0x16c42e085b9135a031c4e391af11c620bc47088d3048a207c52492b9011a066c07a8a29226648fc50c4115947e29444d68245091a28d42a7841d083e108452d8575032a5a8c47088e31abe234c4178a29123629248fc929b1432089c1188b1d017604524b6ce131c6a133c71d448d92da0c0cb578a3f14a228d42a7824f1e3e238c48888ad105e107c210911f14521fb4b58848d08be29248fc8a1913ca54ac4d690b714b55ac64b6830914aa16f42d885c10b720c0c4e380bb2d625ace33982eead6325b406089ad01760c2452a8691147e29443f683032d5e16f42d885c10b72271c51a854f049e3c7c4718911083e108452d952b143247e48ef856b20b15abe2de85b10b8216e44e3896d0612295432a95c124fe447c5148a3f14a225b451a854f049e3c7c47088d30052106c00d841f2d5215ac524902b2266036caa78a18ad53107c2108539281a14c2b53c41b08423fc426d9036ad4b3a842678e86ad23108474c4a3f947e5a0cb524a3fad4a336451480290036107c21096a7147e407422f847b14925a4471556a7ad4a3364514896d0052106c00d841f1fca117c5249327135a036c0608e0e947f5a9451a85c1005a16c400d84cf09a2141c27d8a3f094a2924b3d8d010e0e058c75056a5946a1704014841b0036107c21096a52d4e296c8e789ad2d5225b4b56c0db018243c47158e0f274e5aae2678e32ad535a9c52d967b149228d420e841f08424c1c514845f203a129427d8a3ead4f295451a85c10b62106c21087830cbe1c1cb2690431fee133c81a56a5946a00a400d96a30fe659ec8e7916f149226b406d896d0a8a524ab51c5c10b621c1cb515329883e108499456a394aa28d420d842114b659342ad865f208b411480184cf20955a860cd90b8a913092ca4454fb87fe53ea07ac41d083e03d24c2c7e513095a7e8d2858ca85f095406a942ead3b0c245025687883a108438a9686ad370ff41d7904ea0df03cc837537b87824deab4ccd41270959be20e84210e2a1c5cb375657883e595ab38c41f084259c2b4bc41d084227e49748a1ea4a71c5c87292530e755a1e38b9686a75b107421087150e2e4eb2981c3b328a24b8c981569594724ba44ff5527aa4e238aa61c2430fd6530a981c3f1141d0c4e362831281eb03d4250512399b219da689c47b1f8d246e22f891a90c708cc3eb43cb8bb6344a1cbc723072d0c4e09083cb0626218c89144b58afa15ec25a523b84c2175431c930304ed41d6127923a91b3236483a568181e65a02b3bc19b2ced5a4e0cd91b8918b0c541cb83950f962312b48d32701b509fe2fb827ead1f1d7cb46c7cb0f555a2e30586aead130eec1408294ad0f28249748a40ad0b107420f9306a9eb107c21094f499b3107420f8cd8ad071a4483b5681a3c20aac8a0819b2cee0be2b3fc41f261d59f604c845aacf7158c40f567981e6170401691e10556066c17c916b2cef0a0419656758d2241bab39c7d105f559c64c391f912f959be50092e9147559b620d841f21e159ae3f2858aaccf599c52887e914a9599e3f187e5149d599681d8ff3288f11e480f53ad93364ba44d1481f883e108440f4dbd9c7604146de539b97f6036a457c7f1218122ae267901c8f7322ac45788b111ce1ee424a451d8a7e1472993c56510e945fe1fb9326a23f1a6c20e841f09353e9620d84211f1a3e942678faaa1a708bc11482109ca318bc22d4cd98d1e126a632c4d120612b0e1d18bfb263a251c3fb850712e6165c113850509f64a6c4d689a3134a1f9c25284dd06061b8c86089970ce626ba43ac1d5253514262ad854514950e8e4d083a30f2e14245188875263a25741818ac30ce626fa43ac50914620e8c8e7964d0f2f106c20f89248a130dfc0ea8a2f03a628343b58231037a107420f82510fda14221d1c37f03aa28bc0e98a0d046206f41d18a310fda09443b5879687470e8c98e80d514660c144df43a386fe25741d196690a0e26021d1c1bd049a074c506823107460754517857b044a247443c876b061228cc89290910d221fdc7b5828118ca468492789fb08121034305939114690e8e20e841f01d20e8a1bfd29b145e21d4518837f146e152c9d6895d17f6434a561cbfb2c990dfe1bf89e12462260443a8a3104ae084409b8e51223e336456187b099b3092420e842119b12b0e2d885bd158628cc33d80d506122572561c02900362b0c33980dca23f21d45188e5106fe2784014801b0fd61f9c5198a3515861c0406e86730f6121d61bf89e124622604728917f2cca2834978913913f6447c43a87ed273521d693087750b6216f443a87b0a7371b6c3808a352736511ab32d29b145e14fc3f6929b145e1dac0e583c906fe2784918898122fe092cb348e510af6599c8d888e111a6201c3b196650f8e066c3d7895d1ed603a48898a1cacd31074210817302ea416ab33c76b0396092c2bd841d08421f2c3e691b111c2234c3b19665100e05b40ba84f91459599620e841f01ca1284b31c45f143945fe1bf89e12462260494d8a2f146e15048bf8a0d2cc628d49d683f112ba0c2451990d7073e0e9c4fd921b8e46486ab31d17f141a4a6c5178a370a820dfc4f092311302092c2c688ed11160fc41d9904eac6f03fc8295447861a0c5487289faa2ff4a6c5178a370a820dfc4f0923113024eb48bf523184a6056c108517fa536) (ReplayFast.packedGroup 6 0x2902250c4a10ed2146c1f78095146e14a408a86c311bb141c4c945298ac2157451b44a18a36045420e841f0842251c29487cb0fa214e429882310a7623741f784a111f235024a3c41f08421f0c2c985308a53146c20f84210a524a6c29c87cd11ba14ec1f780f5012a04544a388f981765a0c47c87db13ca20c449787950fba1b8c51948f9812a0454b438a2b14b215fc3f1868911f220bc4f24947acae2fdc08948dd83c617042d880950e0e0454014841b0036107c06d88dd12ba25c437188f79c663fe423d902491bb030429d81c30b8216c404a8707022a106c20f90f10caa0fbc98f8831125e20cc51b87db22fd20ce20d8421135914a628d82270b2e00a400d81e31066036c28d8583012a14a431f96569067477428dc1e3012a15d4b54929b0f961d8428d8764905b106c20f879799723f147da84771fb1146e20e822f084213e428d850c8ecb0fbc014801b03c6036c17b86550386025408a87651462294c4b3855d0fb61b8c944476583861f94122865d13e225c217bc09503c615d43cb409585ee0254a7a809913dd146e11881c085ef0bdc21080951aae251c014801b01b6146c18489aa8a370c0cb59899685ef04543f38029012a006c2108d5701b6207c29d94f5037a59ec2e085b10b7a16e412183ef05ee04dc8b8896706060c244e296b3149d0bde1f782430a3600a404a801b0842355c06d881f0a7653d40de967b0b820bdc3b2896721ae48341cf9061274e0dc23b2c41b084203048ac42f7822a17042d8870d05ee27a432e895085ef0ebc17b876512cd146e04a94f5037a59ec08a8a3112ba1f941f7865c891b13ec50f425b8836107c2108fe9204e134474b4095812a12343f980290036107420f91cf0a36165c8b7822b04b6036c829882d1342267c2a2930c905b1534416949312b920b61f7854d022a17042d885bd0b7220cc3618983265225fa361c7e70766565a28dc82d0d8614ec24691cf012a107c210911f0a3626ac513883308be56b480e451b905a14ec24691cf012a16042e080290836006c20f96830d2249fc06d90f1274e569428d89470606265a28dc3c9005216f415c8115223e17042dc824307de20cc28d872f111251441cf926c90670fbc12181150fce072c20e842125d213f4503840f111220c443f81f7226605044bf482d8d8614ec24691cf012a28cc4d08cd9143a44cc46e883324fe541c4df46c38a76025408a841d083e1f8c41687bd0d861a0c344849b14391ef608a841d08421ef2361c6c3223e2872416c1150fc614ec24691cf012a1dac2bd841d083e108441693ad13ae23dc361887f133e24a4b1089a293af107420f86830d12126c4cf49ad9c1e5aac715482d822a14ec24691cf012a072c3b585c10052106c00d841f04860fbc41680db21e24e9c28d887911120f6ca2882a106120e7c1d4926d12a9146e1f7876b0836108428d482d883a107c98383ef048614ec04a8115135a02ec4f2882d105e234c4419133125251441d49696935b4124246451b906221fc8bc851b026e134c7ea43f58d121b0a04ac48d0fe6045420d841f145e0fd452391cf134a15744d689d7143243c405d83ef04862794417888328a2038c1d98095130d28661fa8a47091a473c3f989a5145e26b42e0841b08424e9c1f78fc91f5e133c7e849d7934a28bc2e080290836006c20f84212d5a258a4d6d16f13ad0fd6517848d24fe270c20d841f239e26941fa87b70aba031c87896411c66106c2108dff099e3812246c48d135a286493f89c294332864181896294330f2401485bd05760ae48db49ad891a286429f91af11c2234c8998cd90ed615ec3f88115143a24ecb4b8717135a0ea433990d707da26f250cc48d079217042d880290b7a16e493f89c505720c0c8db8966935b1f948d788e511c22464479935f0d065a2a4c8c4a5291d1ef638a871720b512364d687bd223e12323ded6670f7a264452389d78612258a4d6d6672d0a12344d680f30f7a26445178a43134a153c12881c307de395c90689870176479a4e3c41d08421c5438b9694935b5a1424696670f7a264452383050866270a4c8c51d022a59bca9c8a308f7b1ef43448a4f148e09440e5921c891b599c08a8a1d1446289c5108579127614f43b596970b161c5c47288e911ee2464350935e822b107c51a8a3f14a2153c24681151322295472e88e111c6234c48889d71432271c3ee89ac93af264451f841f084247e44eb856b2d45275e4c88a55022a4984155830513ad271e51f8a511322295451a854f1cba23844698115091a107c1f889ad94b642dc52491332d0a28a24c8c115147e294451a854f083e10844c88a4923f2355c50c8a5b0fbe540447189112a56123408a8421132229246ab8a5b0b8216c42de841b0b72107c32a866521e203544e34991947e123408a82550a1e264490b856a932310742468d5f145228fcb3f8a50822b123451f8a51083a107c58e856d149204546af930f145104564d68b1d149207144c88115147e29442468a350a9e17042d885bd0b722954b33919712720524046819b22c20c148f089c6963b107c21091f91432264451f8a51135a091451a854f22ae483a4c8c115147e29444d6848d146a153c20f8421235e238c4178b1d0ada47e4a7a8a1922c208bc72b917921ae264409b839f22d92c7651f8a51146a153c08a848d0b7a)))) (q (q (ReplayFast.packedGroup 6 0x16c42de85b90b521ba439c891d11d2162c50989c50eea48cc3d545a9822a1f8c2e085b10b7a16e43d8856d061214243ba92b7138a26c42c5894d11ca510c4dc450980c626ec219895889fb0dfc08a87e3012a17042d8841f08421c1cb2684fd23f214242b585a914a6162c47289190bea1a8c39f8409105917d620d8421208916a6371941e89fb17042d88707022a1f8c04a80630836107c5098a1b0aaa1b8c32f902f2016412c28d856b0ec25aa21bfc37b2c9a0c242e085b10e0e025408a837f0dc60e8e32f904286ff47744b8437b86f6018c18491dd12b10dee3f9877506f60dfc930856925760b8c3d7437f8eea0dec92a877506f60dfc171916b0052006c06d85c1005a48fcb3b935a86ff1dd41bd80290836006c20f90f12cf2036a1bdc7f30b6200a42de841b0036107c33d87af21e215a4070409580c6283404a8a3706f628cc3ba85c1005a0c24182895d2d0226fa1bdc063141a025451b87750b8216c43f8837b0ce63c843d786db0e1a0df429d81150fce018c50687750f7a15a44a68a3113f646bc1d48d9086fb1fc4014841b0036107c87880db03361aca1bdc1150fce108420f8063141a47e451789bf06f626840e2854d07fe031c181919714f6257483b8a3086f726fc04a8a3700c628343de811503a64b041bf830d0a7615a43488a31235e2394436830312ba42e413c828113f603d61d4837c812b108420f8063141a47e451781150b8216c43c18707012a0dec1d184fd19b2287422f89a1204a407437286e101ea082c74a94df1ded03d608a841f0842018c50691f9145e03d42e085b10f061c1c04a837b09fa336450e845f13425a0c4ae8303204a1b844fa825708364664710815b13020ecc7ca835f1dc913f64d087832c9a595c519830912ba03544df84011f9d0dee07a8063141a17042d887830e0e0254210841f23f228bc2a580290036078c2b9837b0d86036c98e94c3146503d60318a0d022a1f6c2e085b10f061c1c04a8421083e47e4517854b146215ac1d1898511c6244420192ac812b108420f91f9145e197c5198cd9143a117c812878d1f7d018e07a84fd0b52018c32a865f14661fdc860406381ea13f403185a9022a1f6c04a89a1264e28bc2a587690bea1d8c46989272a5517d64d09327145e117c50e8cd92c9a0fc47e745a989fa1ef4031811501ea1f6c2e085b1012a1c1c51885550eca1b8436e88d50ed615542bc89a1127e1da4208841d083e108432d878d08f2121ca8088e107463f047dc8e0111a623cc10587630bea39ec95a85a891ab02542e085b10e0e03d408a87db09fa1d945188555083623543c68fae91ab28c43b5d52b21b646ba3b2ca310eca106c1f88fb68ecb1da420f851b07e23f1a28dc55508f2549ca8044fd822a03d42ad851b09fa1284b3787db0942540cb178a008b1b38fc7148fef0902386227ec115012a018c07a851b0eca4c9c2e085b10e0e13f4371841b0e2a1c5c4e388d51ff113f62ad86e30fb6540c4968919039a0ea44bd89ff09fa16344fe47658ab61f6c9d696311335146e07a855b022a1b8c2e085b1012a1c1c016841b003610843b5876510ea45940b185070a351d9646e876b083a108497480f50ab604543ed876900c623e499389a30afa1d9447986830b26275c8fa89aa91f31dac20e842125d203d42ad81150dc61f6c04a802d0aea5aa4286817d0942540c51d892d12324b8c1cf90a30136543a46ec76b01ea045403193ad264e1284b3748d5883e40943cac5b10b7a117c23c96972246410a3b5c0f50ab6045437185c10b620254383903d083a108497480f5022a1b8c2e085b1012a1c1c20d85730ad61dacb2b820b07e23f523b5c55b0dc61f6c1e48cd90ed628e4b41950312c624b44989535049a246444589e726064dec4c347658fb61d923b5c55b0dc61f6c2c68a1f2266234c3b2c9272a0516362ad87690836107c21084a511aa400481488d308f2249c3c8451b80c6045407a89a7134212863b4825115f103d604a841d084203d49748a4100c626bc08a8a3705ee1284525893b1252129452988d7119a4c1446e44a1812a28dc03189af05ee107421080f525d2290408a841f264e502452987cb0fca162c472891907ea35844c943f584a21f941d9951685ef14ec43a850881eb018c04a89af146e03d452993270a12025403189af01ea294c9938a4b022a28dc504911f14565a1c89988d7119a128210cc7e307e903d604a8063135e03d408a9687146e107420f85790fca146c525853d1276290417b88e111e61a0c10c849b1455086629e893b14820bdc10c88e08a3704543f28579012a282403189af01ea5a1c20f8421281221d488f87c30f9a14ec515858b11ca238448c88f30d122964b07935e8943264428d42f78b1a092c280899281eb107c21087610ed65024525406380c60fdc3b4809503c612842b985290b8216c438381150052006c07a8a2f05ee0dec36180db13ca4c744188a33125e1f72361c41f2cae388c66c966286f702ec0609657263a257217bc06307ee04543ed81c3146209144f8837b0caa02ec17b40f58fb6106c20f84210dc640b482390050f2a11ec26894ed125d018e04a81e3094215cc29481152d0e292c3b586c314a61f944c2806311c21a0c4699133145603d43b246c3946e292c0f1802d00361084283816313260504657851b89f6) (q (ReplayFast.packedGroup 6 0x1404507840925dd008e210841f23f2018c6ab899d048a53d40de8773022a1f942c588e3115a20bc2c1802301ea0254031899d1e421b6c33987f1022a1a448d087d70c161c4c6bf40238842107c8fc899d0046106c00d89bb25d61edc0638ddd091e0b240fc421b822a018c210841f012e47e450987e5012a17042d8841b0e0e5aa450d87610dc6146c7fc409781ea336404b417f8eea3c8204bc41101ea025403181150b8216c427e87e50b1623944668919012e282c510821b0ada15ac3ba817f0db61c344a689f90a131c5c294417f8eea094c0e9802900363c8428486e913be056c4a6820d13f2037438b899101e605fc50f45098842140450f84a5206d086e08a87e5012a17042d8841b04361c1c51586e30ece146c802421b80c6282c07a85c10b621dd43f8821b0e1a1eb210dc7f10eea1ebc33989bd29f6267c0e99230812f04543f2858b11ca246420880f500c6117c4e38a11012e27fc10d8509134a14643ba87f10f5a1b6c294c3a90e75146608a89c7012a3cfc525450980c6284404a85090229086e4ff8063142204544e387e5012a1704016841b084215b42b592c1065a0ea40ad873b0db60f046be409780c6117c5088411012a045410d80970a5215b428c856a8a5304543f2858b11ce20644b18303138603a41278063142203d404a85c10b6200a420d801b083e14244d280db018240ac0848e130ce601d426787071b7914264e381d32462142204bc0631422025408a85c10b62025c28c87070ad6292c371903c812f04544e38095083610742b689a5012e116c7f9860b099e35fa28cc775138e2534284c50913cd086e22f841d082203d420d821b12c6025c289c63308b5086e22f841d08424ba451c81150fca162c47288cd138e139c4738819082203d420d83031386086c05d848108f6096ca368ffe8437086c111810900ea5a22208c0f500c63364208897f08be59c2208c11501ea336427e80950822144c22f8efb2d2d144e20e84212b3627fa27eca4308be288a208c11507561c5c07a869d012a018c20d841d08421f942c594b929e6239409d886d1232494c712873b10c2172c26984db10024f047f140f5812a018c08a841f084203d450b91f9148e13f4b338a4f082256b42a2841b083a107c2109621144e117c7f2858b1ada144a208c0f50842107c0318a1723f2291c20e8411147a58846948a268a27107421092e9140a1c5c280898d02e60eaca7b873a8823108420d8ff1022a025407a8063142e108420f91f9148e151420884fd149e146438a81d30b8216c4289870d0e0e44e49788d0b257a28140bb90e7075239ca28cc7150842107c8fc8a470dc61ba452c89eb0eea25345028991119223848d74513884240da27ec4110842107c03180f5142e47e404a81150b8216c427e95ad239e1c1c52c86e3206d13f607a84fd0a26289a27ec0f50842107c0318a1723f2291c22f84fd0842107c80e4411812a03d4210841f00c6285c8fc8a470a8a04544d581c50822293c2948a2708be13ecad68a3d0a32235c4668507260a2632294c0f50842107c0318a1723f25a144d580290036108406d896b0182144cad68e2a8a27107420f84212c4113f627d95ac882303d4210841f00c6285c8fc85890ada108420f91f9148e447c9878a2686ff11ec7fc42f78a52156c17b89ae86f741946fb425b8836107c21090271ff611ec71a41398a0e058a07ac09500c604542e085b10836107c21080f50e2a1c5c09c91f9138e096c383964d2d0e1b8c32f902f0f2a402a12dc11501ea108420f80630e2a1c5c09c91f9138e1eec389841d06f6196c182825b137227f427c822f24dd096e08a87e3012a153c2c588e11162107421092e90612257cb42969704a2117c8e5921c827310742108a0f25d227da07ac1150fc60254031841f08420dfc27e865b01ea153c2c5850f23f2355ca7a88e511c626740de8919105e091412d89dd02720e7c204931f03f245cc4378959017604dc904897c8273018c08a87e30e7e182c184895901324d34a8289f7027259c212dc063133a025408a85c1005a16c400d83330dd20524a68906d066a1c340b4832f1cd503d608a87e306fe13f403183050cb60254331858b11ca2464184886d0b5216c42de825b137619ec53d894f082242e42b6827905024b044dc830d01e9096e1bf84fd00c6196c2bc81150fc60254331858b11c20c2412d81150fc6018c3b0877511e62564b428689141514261d7906c882317d47ec86db08121cea12dc1150fc60dfc27e8063060a196c04a86630b16239448c830911c215e43c18411083e108412d87390e76183c350860d081223cc2848fd31f86144c360863d12821db212dc37f09fa0c14184825b0a1315b495b850884b71b6c08a87e306fe13f403183050cb60254331858b061216a42bc87ad0dce102412d92330a111b9e20d84210dc33ecc2678fd284b7045404a86e70db60c2447087e3083610843df8fa50d421834479825b031a06cc0dc8da318f2563212dc1150dbe1b9c374802d0822106c00d842102c6096c31e913704c24e22361c7cb0f59196e2e085b10b7a16e4509865b060a2712331c54f0a8a290a2d4c6a30cc613f41bf81150fc6018c2e085b10b7a16e42d486db0e722474474858b1426271432dc3092cf2259a2d4c6a30cc6195427e837f022a1f8c04a80630b82) (ReplayFast.packedGroup 6 0x49121e8c59704520e721bcc65710750dde3198298860b1f7c2c84027804e0de427e826d04d209aca8a932d21520be43e886830f9a25a407282311a120fa43f48377060a252a1bbc25112ae254c2bc83d104da09a41358f531e6a0ddc78c43d192ae256c135851b07e2551c173896f275242dc28e896086f3009c1e8830907921fb427e826b06f216341e983f107de146452b89a92a8e0b9c99693a90d0642dc28e8a4487a709a499687d11a12280ca41839f074e0a5404d898a87a30c24136826904d64cb485482f90f9a2c6c50a437989fa09a413590a91449009e013858d149a5454184896486ef0f441e9837706f243322c6c26904d642a22a4c47d09123882294cec11d9a0ce4724451b92ae0fbc4a2451993960fb450a44fd81fe1a6cae444e7919624a2013c0190b6646b4a8a826904d642a499685c32b52009ca7290f10b6616fc13582e50cf5009e2d9826b0032473cb2791ad21e20b9c013448d84da09ac8b5442780363602212c71702e6209c4368919032e439439d81372601108634d8ac6883f1d143a787d6883b082c20dc0ad23c910461ad89150082052a1bfc71f0c110df6115823104210bde2a4855f0aa631320bfce031f9607bc73e41398a7214cc3b98574812b02541fe83fb16c502565f38403167900b62ee867680470a0c078401b805a006c0bf8095004604e428587eb06fa0dfc4bc89e313c226c417b8175079e10cc4cc437f812a0df40bf83090fd6008c285813906fe250c4af817529c6574a1bfc0eb00450df60118505003627a41be80eb12cd0df6184817e85ef006c0bf830912a1096e2eb84288037006c016c30502fd006e1998023005a006c09c850b02ce096c17b837d14590bde12d801b0046142c016833302ce14140ba82f714620df60a380950046106c2108e991ce21d5cb5242f784b60bdc29d817f06fe469472e425b80460bdc12d850b0a0a1704287853b02fe16c42de85b912ea262472e88e3105e0c241be894286ff025420d841d25ca0dfc93d425b8046141409c8333004600b400d842104b628ec521850b1462059c4c48147094a3a6212dc1390666025401185c1005a16c42de841b0b72006c20e84210a16059c1bf845b00ea096c4c08983130e1294b488f9b0eae5a9a1bfc63500450bde09c82f70842107c29887c32536089c2cb881f10ea47e42e083330b621c3c04a8d2f29063f4451886eb14a50bde19980230b8200b42d885bd0b72006c282850b02ce0bdc51d8a2d130628e429e81471d350bde00d802d0666008c28581670a0a025420d841d05ee28c44c08a2f0a7e096c7ce80752b110bde0bf809506fe129452189870fd20bda1bfc41b08423fc481884d71d310df64c089872ce20df44b9824516310df64c0833302fe1a742e085b10836107c21080d51aae1c3cb2689930dd6163217bc1752961096e0bf87e9012a485492f81472cd105fe011921f02fd086e8ef8231233d05fe011850b0a0a28cc527898d02fe281409c8a3d02ee025401187ed113e522403a825a82ff008c1de817f0436263420e842125d228f40ba8023012a0bdc03a8505149e1fb490a42f7883a008c20d863508b5096e0a395d313d5086e90d802283f31c6c4c84095873e008c04a80990c6a0a7a04ac0230a1602544a180230612487c4c641f587e257da0bfc50b004502560118505012903d63fa86310ebd02560bf81f503f203d404a83a7140903d61d38a00812b07e409c821b049603d404a83a713ee27ec50483f10ed2395c2a890dd0cc2266c21989b88437092c04a8421074e27dc4fe89fb17d2395c4ff8d57133507e6011863502fe1e6401141f58046106c20e8e5082ff026407a413989fe008a08ac7ef2ad103d607a811500460e9c1d695d313b5045607a8095073e008cae980230b8200b4197964b0c6a54da07ac095073e116407a8023074e255490f969c81eb008c2e0802d05024ce41978396812f1af4267933a812b0e9c04a8023022a0e9c04a8421083e47e44ff911f13f203d404b8a050d12092483188e11162117c24a41158a0a280207ac3ad074e0e7c011911f01ea03a44fc8f7913bd03d61d383ad004602544ed895501d70264ae94097a43e008a04ac023073e0a0407540638e460e6a014c4a509ce087c87c40238046025403185c10b62106c20f84211fca40740148425084e134426490251d2a407c38392bd0f4e3d9c77b8fbf20460b6c95140298836107c21088ab1fc9008e04a8063022a170401685b10836006c20f8421004600a48fc967b264e1c1c50d86e31ff240dc26881391d4100a601180f519b2025408a85c10b62025c383817f0dc607d4014801b03f24c749cd41f9883610842b9820b2a8907d620d837f106505fe525845f1455025e03180f5004633640fa80950b82025c2b4817f2cda086c33993a708be26940fc89c282ff15a407a85c10b6200a400d80e10ce605fc1be870c843703d466c8569133e02542e0966d0ce64e9c4de81f9818e20ca0faca1108be282a04bc0970052006c07a931d012a2fec06d825b19b22b0c0fa845f094a12320fac0f5083e106c815867312c6270c06083ff1c0d025e07a80950a7615745614023812a008c29d8663103e0bda011c09500c6045420f8421012e47e450987e50b16238c417821b1aae53d44ce81bd048a008c23d81f503f224e44be84d109b6))) (q (ReplayFast.packedGroup 6 0x13a4a3b8d48800735340018cfd06ea06340d989bb194a231c9bf91cc918f0dd465b85cd22c63304a0e9403198e231c65849db997e13a46a490bd1a3e176c3ae946313ab3294a1189c786ea458c6a2941d280635544638cf0937f20fc40093c0937b0dd466f8d270bb6129e01b9314801b0dd46a6800d094e473213ecd4d029a4e0a131c6350ebd029620b8263014a09f24dcc11d023e26e423c8d58935320048e049a589d250cc6a44987993a328423c8caa918f175c4de45158b6e1c32253d0c313a90dd61ba89a9118e26a41ba84a7066613a46a4851518be316462e83550d9a315c093935118aa261c6544515937e26a40068d4d06ea269428a947d194914564d4851506ea129c19985810b0a0d5468887570a1a271c0c685e713aa276c68349a59a9a26a4001851506ea129c2c08585196233044d280350eae1434685818d0bce01f465b89db9022134444b8922937f26a41ba84a70eaa177c4df8d0b196126fe4d485df06ea1d542538333138e342c1aa947d192d26a64d48cc71a2e0d542538cf3195a049c1ba833309d235240d99351228e32443ae8ca893530dd42c08585135232d41ad8c9b137e1d7455349d5806e016c03e49bf996a0d6c64d8375066613a46a48ca918fa082c94549a989d235241ab8359192626a46548c75041627524d4c35706b20dd44df85810b0a26a43ae850c8a2b128ca0e94210a290dd64df83751a0a33d41ab8cb29387009415c4375937e129c67282370fa6270c0068279073641a41ba49c3935e177c4df84a713863392253c4a7067e0cf44df8341198e32cca3e8c92934b13a46a485810b0632946548cc918e9129e18684a71349275e27494191a91269618689a493ab26fc19989a902c926964ea89a51969275664d89bf28fa33d24e7c3a114c5272e14e845106fd271e38686cd19cd270e3a992bc937f26fc4e149c58092026ca3749bf938a0e7c11b87d3001a177c3a989af190226fa4e2c9c5073e0dd24e2c39f0fa608dc13c839b137e270e4e18cc7069a32d24e1c3510692345a4dfc39f20d2421c6588335196926f61a38e58937726ec021803918ad26ee64e803518c10dd61ba89bb19320d2464d49bb869e0d5467a43759966324c1a58cb486230dd419b8310934b269468b833d19e526961a2835719cd14562c185850a2a50544d28ca693631af435f89b1198126e62c2858319da505469d49b1a80632c246dc34711b526be11b822d0ea6451c22c81ba9357154429e8bbc9353517c64949a782ea52224d2cd5b06b6330228ac515195a324c1a28c968a2b14546798343198d26762dd85af0cf513a62748d3908ee347c4ce84e91a7211fc5c18c8689d3448427449a38bca19ea001c05b00ba000a4d0c0132795267e35e86bf1a42500c674499d89d2354423e8d3889d3160c2c390ff1aa21224643443b8e364a544cd84e90d8a10ec16c492f87624f622d8c2490a364be40b982790c164b9c2d8492d88060fc4569487f9156258a014c92f10fe24b4466802893371c6ca4749998aaa435a4cbc7030df60b024c9d58b0c62275443049918d7e17443c6863b0dea243c428885f001d26362ed8045099e4f524c5cdb9066126267b283c6930f1d549a9470f8bbe1c3a4c2c06f19c1260e3f491be9293077c4a4498184a6454410640fd81fa00ba4bfc0d1270925f606b80cf0d01138e05584e28967047c259497b8ee61eaa4bcc7c90f8e08ec67f817892eb1f443e3875e80230984008461b80a24cfa30cc5fd04d2177c3a690972bb6193c16045998c36166430c45ff8bfe573a26ec4a509b9139e27381f892e70ebca5649718136574a00dc01b1d8925be00d94ba92d7006ca0249698036557a4b3c01b2691259600d952892c7006c94e49618036555a3fdc01b0ff5257e00d954292bb006c7ae495b80365802132c01b04c9020600d80808eef006c3bb472580361c920eec01b03b9256600d93fc92af006cb1a49558036572a30fc01b0c3d254e00d926a92a3006c9334621803618824a7c01b2ba11c7600d871c9297006caeb4947803657324a2c01b23f5250e00d95b69283006c8f8493f8036549249dc01b2ad502e600d80b89273006c8804931803627ca494c01b24e1008600d8020924f006c8ba491b803633aa47cc01b189d01ee00d807a91e7006c631471180361c42077c01b01dd237600d927691af006c97a48d580364882465c01b21a922ae00d8bce90eb006c5a24871803647ba437c01b2315218600d91689067006c84f482d8036385a3d9c01b0f65207e00d91168f7b006c70647bb803643ea10bc01b042d1ede00d90f48f2b006c83d4179803605e2340c01b0d01171600d9070805f006c01742c18036171215ec2c1057a48a2160ceb7058237523b6c6b71d8656acaef476b8f9a1ad232bc7e10ed5020e12286568047020c011454b8a96246a3b2c7e12a5517d607d88708b871f9c2fa45c18b8617023b1c0452bf11c7e301965a8dcf176c78946c18b9e12a2353c2512c8518fe2c0863e8cc70604b24407f83b201fa330c01b004e460232dc24f20f9195e3ef89f0874b0e949a1463daace58622fac3b30d4d07f612481fc8b831c9c78645bd8762273a2dcc7e12a0516c61d994c48b531574abe451d839e5362039c0fd00e5146e1d3932e8a331f9c9af44fda22653221f4d4ab0756109447243d38fe6) (q (ReplayFast.packedGroup 6 0x434042946505fe00bc0eb87cd13ed28d602392729467265c327841e94631a4467f938a85a70b3451282d31ba928b68d191ea942f1774013869121221aacaf4861d0462285a512c2cd1db527de49f83e492d753ac08b42d185020f1a167c0ab098e08140368582859b0b3416782d11f9d0b3e01382bb174a191c4fb8691059e3dac4b585dd0d5628b48488231144928b635585dd1ed61a4432380270bfa0a44160856f13de074c06f4a1b8bc648aa4bcc4db145925ae5d282cf01563dac4fb86910c8e0aec91686b50fee25ac8bd90912532289c118822b275219fc06f93c30b5e013410893c3008e4f942b591f9280e44d24b5c9f7174a0b3c16682bb245a191c33f85e51f5e48b4323867f0bca3dac34886b505e225ac22d922d1ed61a4435a82f112d61fdc3fa89792752286c9bc4a2d86b6456a50dc2f12102077c28688cb053d25e624e918509d647e42b58a2e92d702ac013804700ca4f0c01780e1021a075c4a9896b20be16144bc8a0493ef286c0798ba50c8e0aec4fb94ef05fd27de5d286470576568c5d28a1b059a0aec5168099053e0a148ee80991ed60bcc0798027038227bc08b82550cfa44e44ce93f113c225a49fd845b06660f0c7d7915b0a1a3ca427893a9131a27dc7e549ff93fe3f42517cfcb08ee3efa516d1d5143528ae38e827c94372e9432382bb2b46286a514c7a10f65286e15d82cf174a02ac51382cd1f5e286c14c82bb059e2e940558a271436116c166829f0c0e0bcc17880ab144e3dac013867d133a037c9f293c3239e4b044b481d3009a4fec46583330786456c28684eb09e23f544c684db13ad286e15d82cf14362e92167c2cd059e380a513c04f01b928962b782c10bf6181433f4a238f660b02510c5ab0b6a16dc00d923c836b06d40d28236943f17748564a1d8ef20f9250dc047278528663e480dc942f15bc1604a1592a208da509c127005d05265098a1514c2052452e4a158282051c5384a1394ca2a7409f8a76942308c411a8134941f0c6c3e4802e941b529c5ba8a0b87520232504c1dd0a69281e3bb8530940b04ac0c54a03869e0d4c7824a01a79a47fcafe49ff86b639f24fec587065914de3bb853693f727ec1a783371cc927ee73883431e9527e60ed81d7005d27de23b84d5204927d62ee93628303060409a49f38456481a4f8c17d046d27ae6dc951293d305540ae866093cf03cc11b49e589a636ca42dc147075a1fb41fd885a93c70ad40ed922f05f927862f2896e8603198418049df80da01a411b49dd8b964dba2d1c5d71d9d0d1e1a385a293b700940b346ef8dde07fc11b49d793ae276c75384d51d11276e26484cb1d21275e7458eac93ab1dd43d649c781fe432a4dec0b3046d26ee12183ad29a926c61ad95ba924f0ed44934985846e25444d840038006261230cc0030c3117fe00185fe883f000c20f49b98006579a4d8c00328b926be0019264934b000ca6d499f80064d5a4c6c0032b4925ae001896a930f000c78a494780064232465c003281d231e0018b0890eb000cb1c481f800659123ebc00319a51f4e00189468f93000c55a46cf80061b3a3d9c0032bb51bbe0018d1a833f000c0cf46d58006343a302c0031b19161e00186d48b0b000c96645838006232a098c0030261160600188748adf000c928406180060182274c003230d131e001909c894f000c302437580061eca13ec003103d098e00190968477000c845423980061f5a11bc003047508ce0ea8567247108b612183ef17b245e2001c2330e62000c22c8d4d08a234b4116837522be32fa119c22d000611646a685cd0b021614a3a8ca52822271a116cd1f08ae000a006c20b25f5000e634800d00060e7c2748d490b02160c2b5822d08aa323411c422d801a000c65f8037073e0dd411683cb108a203c1198237031a4e8c4de42378f921f4c11b423386ea000c65f915b0b0616042748d490ad61e0c006839f0f921f4c0a684db0466063411bc263228d08ce1ba83cb108a203c2ed8037094e4e8c62d9421098e327a116c5830b0213a46a4856b0f0600340018cbf006e0dd42c28d27133e176413a88451086203c48386ef0e621cdc2868d4d031a113c9d18d18829b1af44c6400d801a04dc463814d1952321a0a6c5830b0213a46a4800d026e05342b688c70006275c1cf82370b0a161c3a9850d2a1e4d4c2dd846d21e10536001839f09d2352411b85810b0a160c63f87a70ea615bc385950f0a1900362748d49283213a46a4941d000632fc1ba8581045a08cc2c1800d0bb615ac2b687a703c60834a2b8987032626e484c400d997e000c1cf8c9d135e064c0064003829a09f465b8455000631d44d28ca884fb000c0a68c7518b233f41ba827d0e621d743ab8ca9198e26c426d8fa684fb000c0a68cfd09d235242c0822d0466160ca3189d50ba6175c6628cc70f4e34f20a6c00319fa13a46a4814d04fa518ca19427d806e0dd4398875d04f9269609b89a4829b000c2748d49029a04dca19414d8006315467e8c57195206cc3ae91468007000c2748d49217a31844638c57029a31641ba8c5f1376211416693f29377011444a92fe829b136c2688c71283a31aa001ccfd13b635340a684e91a9242f41ba85810b0a000c46389bb194a277428687312705277665b837509d235242c085850b0614342b587310eae1e0c8ca8cc6918f) (ReplayFast.packedGroup 6 0x2cea64bc795005e08dc097839c80ff00bc3c2807e99270774b0b4c91804a1e12646c36f23320cc200dc7f50552006c2f1875e932f26944cb4c8790da49225b2c111221e2d92640c45b0bfe2ab263fd0ef1ba931f6ad88f9c98eb12f40b54c71804e259c3d54c6b8fe21ab43e6942898d314f45b44c638b5616dc3834475816a077423a4c619e3a11e47924b5987fe2d6262fc05d00b63c5a62ec027005d316e35f8f0498b3193c11c45fb8bf61cba5acc3ed08022d6262bc92d15b52fa63d9858706dd28de0868be8940728dc50183511d4131560b9936b25ed313e0d983c6985b177433f4c0f94a20e725fbc0b30571021604291e297d3042c11d85c494a7294c73a491b82ba246a5ecc9a50cf52f3e0c98e9e977b0bcc14a4ba58e5a249a3bec7790efa257233cc9a50cf1254e065895296df1fc43574b6b8bc64e7433c40e18f92038251cc01d14712d96001844896971b3c89a476b8f861daa5a2d44b29662c5258ec7b30e1a16ac39748a3845627a44514b1b94a208e200fc01d003d045639183b9022905869f8816096331a4401387f50e3a08e2584cdd522b6383a57cca4f08b52b5e26b89d695a7275c26d916483770f040dd401f8026007a394c98f0e520b02530ca61074e2a5a563c5bb05712afe14282c0957729dc55d93a115812aae55f83a915552b0e9499184956b57846164aa78fee1ad253dc4fd08b529963bb915294c7134426d8e3694b704c489a4a599b8a37342678dc894af1b3c09a4a55962a0e9c6054a5394a6135c26c8f9094a73e3426d8faa94a31cac39382c0949f13c48c24a4d8fde009c3a3887512cd292e0c587c89493193411c4a47856e0b02522c7751441290e3a387510471290670f84cf1c3928fe3978238947b457417d4a3b8c8e0b0251cc025031506660a38198946b0d146f444f589ea062a517c5fd144b2ab41e34a218e961d6c11c41bb845608d44f481ba942f094c10649f78cfe1dbc16049af8e3a1d7a4b5c1a3035a08da45cc8b91be525560ab80ee910f18243db4859934a263433f482389e6116a399c45b09d6143238fc6b721e11a963528e02859b0b343e581148d771dd416646a5820a366a350c0270fe224ec35745fd88b613fc27e45a18b0e0e442b7c9a50581139627782d485c313ac16ac1390ad90b4e5178fae859b1c04161c7ef0f55007e00f895483831f2c3e1875e801728d40e089af0576002c8548647142e0a620e0c00b135e0b4c15d81c1057f013c3488cff27c108f61048203046d070600581c10c661ac400541c185a6002c4d782bb038217742fe86ab047a037c15f82f117490afe3488027224a25bc7b581d30add08f601380f3057e25ba0e0c2bb05a6070406f800b0d2233fc06e804d135e0b340138a21245a1ad422d87c30fee0b0c11e8eda858708c411580ff220608449d484eb253d08f600586910d6a26bc15d82d30382037c67f80dd009a004c16691251ed6074c82f83030d221ad43fb87f508b648b4b3a829f119608f4104823709e6281211ec50d09d644dc2008ac083831954169800b0d2233fc4d780bb059a0aec08080f3236e5a0c90f93b50382045c15086b5247a08f412a87d90bc60384018804d0586360c76a82e11dc6391442c84db04b6221c44b88110002064c20742c3801648b42ba82d30576002c3488cff01c201344d7845b001648b4166850d09d644dc20083ff16c50afe34891b713de15bc7b541e783ce289a005c2cd1db6002c16689f68017002c4d780270576267414c85dd0cf6191c416400b935e0b4c16682bb0e3e03cc005804f03ce0afc77082c309ca3ad215fc2d3009e03cc4d782cd05760afc16a8eb909cb02ac4b541e7a76a268a005c00b144901662cf861480170b3400589f680af113c962400b859a3b6c4d782cd1b0e0aec1699509133a19f438f93b50cf616ac2f185dd135e116c07982fd1ed627bc89c811704aa4fc467f80e1009a016402b8031085e07042e38279059a002c7758ef11c8e16840f88ee915ae13ac0c9828116ca13945a5400b857619f438f93b50cf6178c16980f32a120bf47b587750f5a1fbc3ec89af022e095467f80e1009a00c411e81c101c617742e38101059a002c23b8e491e0a3bdc0f883590b424ea45b58ad716862dbc2bb8f2907d20a04607400b9e163c3c72684db06b2248c88388970016208c1ff815080b326343d284f1072227f439783c306e1015e16982bb2a1233fc38f89af01e6045c12a80e1009a00c49da867b0bba08f42f185c70cfa1e0c1668ee71b0e32f40808f011c923c1435286a109b60d6412d9195220e225c449873300b2015c411890703ce1bd435d90cc859f02ac167928680cf013c06e8cff00ce46b238fc71f146b0b3451289f785aa3c0a38fc2d30576542467f80dd05a62e9432382f10576542467f8a27135e0b340098017009a037c4ce867d0cf6177422d871f13ee13ac89a471f9ed6323c104898d093a1c7c2c249f7a26e570a4e0c4eb230926be16982bb008e27044d790a922f64f0a4d7ca31236e0434ad7869119fe011c4aa8f6b135e075c095829107ca1f0c35a49c185a6011c01382bb1382373c4fb82d31382373c51a49c181320b4c02382bb2786270251bca031c91270651282d5057e0b4c02382cd004e0aec75c8291050a0a3493487d10f8e019c53d86411382259c3af49f781e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ec24d4faba3220852634cb5d07de307217bc2f70aa231a25eacbd507e22fe27d3c3431e9d3e9632f917e9f2f3d4c7c8c3431cf93cfe77e84d11c91392e1ab953293ff27fc76d45b98ab616e25a8cb5108060fbc6114d2f9c9655d223fcd2f1e7e11fa49cc2af14a11ab633989390d593e0670f93f71c193de64d2802c8b5316a45ae4f679dee12047814c5b98b63b02220cefd099e3c12189d0311e82407c1898f6c8103192404084411d693b7e6aa8ede86330c64a9f4f5d8f421e6c58d4f578d364f9a7a5c1e909393cfe242959e9e5b08bcb144f25893a461278cc07721713c5e3bb85349e2b04ac9524f138fa20bf2786d6590a193bee03b82fc9b6b010c6da4ee985c63602772c12b005d3b8e340845109f13b3e212867c9c6f35fc33e4ad788a24ba24ebc23b02cd2616134838b1309263e4c789d709b22b5a6f8c7750da90dee832837b1c6e11dc6f84ec58b9e49341394eb980164eea75ac64908d904be69185bb20f104ae097812b046d3ab6324847290273b9c4098dd492f725ec2ba4ea7a9665a9474c4e978fde1d7a524c451258919263248a48864b0c941ce4e8b8a3e1302744c7571d034e74a5b4e75a04a11ec719447f9c1e11fc7f24e7386820d5c7604e6b80ee2632733c47b2019387e7fa8e1f204132261d98c889cb34c641724e57804e09f2728c6ff04f939167248f052aa23b9a71fd0ad105938ee327864b148538de8328dec935f19d44d74dc5808a371271ac7ef0f5938a67e58e2d03da3a6a711d2c50e3d387e23d8e2e9c3b58ac0f44e1780ee46e2709c7290a19383678e8dd908f63c92703c19b1319381629282389c03159c10a4ddd8a1a06a47b092e89b9b02dc1754dc9a58a1ada6e2c03d008237123a7c7450e9e2694a5b4dbd833654c26cbc26b02664d94158802e96c70b94323802c96a32d441f88b62932f1d444cb4d9180f6127a6c6c8ab05fd36069da91b9033619da6bfc5e30f422f626b6c5ab2c15359e5288944961f16ec5874d559aaa0d5419e8e669aab3d5c1a18e8093c3009c4f044dd8fce13724c8c341132100a62a380288f7f1f6c3df496f804e25ba4b4c02712d1256601389588fa7094c3e94cb3847e35525d3c00b23e52cee4b18ba693bb0fe4659496387f22cea0ccc3b10331142602189dc891b1f9c2844427891a109a4b0d32d12c51fee01389608c3f16b43fd458d8b1a187a46dc4db11b5237601388dc905b009c416430b80160c2a68bc7791a2d0b1e36682c693c703dc4f145f5808a4bfa0bdc17b0be9357e28f85ad08e600942d784c498bb024c0458c5c9ab719bc3348027058120262be92908f7f0eac40445a78fc61efa255c5a709553566124946a9aab05d48594079806e01e2498c41728e10fde1fb928c921b09b449848d7921a235a49dc027127521863388027128221843044d518ed62c626a6cf1d1e5a554472a4d0f9a1e156c5b64d49a5a6343c5ae4d45a00e3e826a0d36505664842501ca03264934f67e88faf09b639f2682cf891ce2136c7d147b98d9a3412245c7b9091534ee1cc890d0f2934e601388d5142d34be80f8e2d08f63fca56bc4cd15ae4002696c2b305cd34a676693bb1f11349e3ed96329a4344ec29c4945921a251268fc3af075a2c5a68dcfa11f12120c7ce4d1988f23e5a68bc31d07c534463fa875e992b1adc1724b5396a632541fd8bd496a732545a94d0f8aba15846204d0783ae21c2672c7e12836446a655c7b112f725ec2b64425a3a610948ea82e3236d2b4e2dd864f0bf608e24c7d16515a645dc4eb44258c6610924a7d4e119122bb2437c66f0fe221bc3db898e884b1094346c00b0fe23392318c6310fe21ac435a868d004e253a5dbd2f72552534a5d1c2811d45109631980f32a2a1ac4a4093b713c21094a5e967c973336b40c98e9a8e531ca411c4a2da2622e5a4d5cb990a35152e6598caa884b20348bd9683001610943f8828f19c910968bd8425243e0b42212d17b073e002c90f828d076a0a3c8e9811313de1dac348939923520afcab187d908b610bc6848d072bea28b49d4918509d614e44d591b111ca238421288d3172e2c9c5c4854b171d28b68bd8279073e002c7948ba30a364bdc5168bb6977342dc5dc4cc999922e12684cd0915d12e765e483f11739020e1fb80829a132bbc9d08ace89272ba4662849297472e8c5cb4cab99562dfa683cbc1172233042d84d058d9604d267ec0270f6d02d605a846e99eb1b2c1b74cf38f1a36ca068c0cb01a200ba678cf351f7e3b6c7e884651cf933b6a7e8ba894d333b4a7e8a6899db435c5344ceb8fea1ad403bc00b00ed33a60c3895299cf1fd4005862f19cb01dc35a44938926435a459c7e50dd222cc6b34ce18f664d4a66fc6cb02d5336659a84031791334e1f793d69993100c5924cc7a5c2065a662caef07e22b82660d4cb17852e661f88b98976f2cb42018bb6997f055c65cc15f005d32de3f387e1179132d65778403159d32ce1fe83fb166d32c67e78e03090e3eba657c4db09a63ec2656c15d02aa00ba655cb8527422c92654c90304ed329e35f8417247526ae97689ab175d29a65e18ae917822ea45348b308f271f843c99225259d32960138213042a01244a84ca187f210045a34c9f92a2261a64ec0cb01a2325a4cbc747132d326e2f1870699333ddc6cb8ec92b323e0259dc3ed07fe) (ReplayFast.packedGroup 6 0xccc01382bb161e19dc2e385a903c6033c06b802f02320544697888d04e220f442889211fca40944d88e9482a33b641638035027a05447828efd103a1af425845a9a79215d44c590cd0b512c361728a2f155b401479a42a5853219d45178d8105ca009c5178319054a033c06b900506de116c303807112ca0c7c01743198f361e8437e9120854b28bc33a833305ca009c15d93771e6a116c21786071996259488982a50bfa345c37e953f06321b5c36893a9155a0c347d9853b131a1a0c586888d220234bc2e78271107a21444908fe5204a136c74a4b0daac631a453b8ed9227a59ac08187e711ca33e44368b0d21ca301a7d9d0cd0a6216a62d491329e6b4f240d98658945f28bc14c4b67a2265182463c8c71af206746974b5b96b62d9a785cfb31b6d2d9e5b385a8854b444c9d48edb1e6a366c7e68fbf006e173c1524ef59dea336c785517995ee53cc5e64ab38a1a262455983c6871b0e341e34a2f88b601c43039113050228ba8bbd13b282e16dc29b517589d6130a8b9d48317c545c63b78bb500fe15b28b6c1b3231d45a61dd83bd131145964b287b70db126264c4850ca2c32ed4af0847ea2b308c4115820c864b59cc1924ab995720c2461d515785f620b417c87d10f9a19840939552a2a7198417e515181621e127a8c9db02ce1e54093839c864b20b417c8235064a1982787c71704312c2e1f583fd16150cfe19f8e489db3361c5f88d9e9bcf39cc6d24d139f9a366c76d924b1f75323676c8de71e1e11ec68983451ea10b1e74393bb1c9103f628e8c8c81f303e407e41d7a2d644bc0eb82c6a28f07cc899cff327763bfa854c9ff1aba39ca361c7c50d853f4e3d0879b0dfa42a27d9cfd31cfe13447d94c49a37a305c38d8c48a247564485d4c91897e44d46488ed2a243129c4b24e0b8aea503450bc1b3142d370e6898dc313623b62689cd131c15447e12d85d7258539ce7399444a23b081c10082369d230d541ab8e9093b700544ed4ab3a1664ba24acc05312b129de53b83ef1565445e21f850ca21f31fc9dd8faea20f17649b48276a2033fd481984cf208143ee20984191fe143e627884eb088a1b644b25009a182439a7a7c0270cea1edc3d64f0f9daa3d3c1a28fb6910f009c33a88869e133ebc9dd8eda9e0f3c1c2b08b5f061229da70cc795073938462759026910f1eb43e6888680e71dcc8c4816b0a621e540ee80730f0937fe6ff8e192c3a3842373c6e70bb2173c8044f07988a0c245604da59db62fc47d7454596a235246db44e78a8a139a6d0cda11e123692778ce03090a3eba775c6cf227536de76e93bb1f653696af18ef096d3156c2ae854516d136867878f071dd51b863708fda97c336dc6d084cb1b4915065f3854117c143d629f8be098470ff41f58c22984f2f8c2ab8b3c8a7b14f42a88bf2984b0fac6124bd597aa0ff41f58c268b532d6c2d450bd84a642f2877c7c521412bce57983f115f51b4e6dc95130da520562a7855d16811b4e1f183e10da620525b3c5450aba2d9a873d031207a133c7f950dd83aa14ca5b6cb6d0a8e2d9a86dc0132c1143563ba89b8a19b0d7c4f5898ea183153c2a28beca16742cca8950bd842a44b46ae50b39b72429a784c4d509923c2273dc8ad091d370e6e1847b1cf542a62ff8964a14700fc6ea4e739ce65132850c7cb0fa21ca284fc6452c2d27ae4f5936499eb544c67a84c4a13b134477e50979f5a15b423f49ff93fe392c78283591c91193632690f29ffb235489f4eb181be057c752c2051431270e0468b7f16ea25dc56e48c79d623ff475284cf1d19193e32783df1386231a846c7770a7141de83b898097972f2c1d783a11819298ea468d1894b32964531911d1c31422e01a90a0a10f054c0ac82010cc225aa83ec4ed04713a167c484cf1f3533067428cc09eb72a3c0608b309d0b10041ff8b6c92134f246e047398fca24243f28738979702341d48bca9cc33a141a9833b1cc13a1674283391eb541ee3db87aa927704146d946b38fe224ec359488d9e7222347a3507781ae033c838c179227d26f605789bc81b3005c06c4b179cfa3b6c7d793451f912b6e1ff8ada95eb2c5c1d78af49697005c5a5506d89e23f024e7c9cf14c1419681a84d11d3d418671584d11b8d416e89a8d7ca0a72b3c1d38b26a09341245744adb88022b6a3c0c3df0f01412eb15856aa0930e9c5c850479f5e3efc23c8fcea08b363c2864f8d9f1a4f02817c20b23c9316662c8c6e9bf702c423946ad804e1fc43564df7816208da244c4891bee12142438fa89bef37ec2418df69f3344bc6dc80b49cbf0d041ac8e5e9f0f526c5714d199f323e1c2418d188c131f2c3044f999f1e3ea423b8f98a05b245c39c4f8dabf624024a2c0d7019e25127c3cf8d08fa3e1a815c25f20531f2406d44899f1e3e342448deca04f1b3c25f500b8f665892803c369275e0dc2802c15706e9400634889609ff715b45a581389fdf1e348504903920609ca62bcd451f1124b64968c5707de2c2a7f4c4811f293f8e06380c314ed3f1e2f091ac8f03193c3c04fc58416037a7e1d3bb1ee9131e135804d015605e4263448b8daa0b0222fc45f01d2122a1f6c40107da2c2a7e0c2390bfe1cba7dcc12b06611bde11d86588de31bdc2cd86f09f6b0d5c7bd470f8e9a1d0c13e87b30e1d31f663e8f889f630d5419f8ec080f7)) (q (ReplayFast.packedGroup 6 0xb943d6844f0b2a0ab417a8021192d0c1e2138009089e189401389650dfa17743db80730fe61eb427d82e50ac607a41478333057631fc4858a1706de1b5c72983072b2a35e250bc2bb282e31fc6b4826f12b320f48418e0d05b240347f0847b1481242e887880594ee0c245af854d87de307a039c00900e600b4013828f0c3d0c8e2a68c4c81072a8c5548a7101062a62052c50d100a0f1a02fcf47202e409402f85f70149076e0f881f31b8d01ce004828f00e6560c089807383b601cc0138009051e1dd496482e303a619b42ee86350c4a259482e8323142e0f1a0edc07303b6035c06782e30caa00242ee80270c4a259431a828f0c160e7c88982f905f63c445f08325046208ac34190b7089e301c2d383c70366084429d87a713fe023454d88c7049e242c368d33117d5169e37e831f2701076e0048073004e18944b28635051e0b9499190b7089e0b9415681db0b4e06cc0db817b12b1169e1e38f0d1311076e1e086fd03ae0bfc3e88bb50a1a060c0ed8f2d19ea13e20edc15f0d0244720ebc94b22b101ce004828f00e61dd4013866d0bba0aec31289650646169c17181d7225e0f8c6dc81db242247942b68b5b131e44ca2d3d25500e50c8e5288323233901fe17182fa80e7169c1dd807f066601cca8d82e3001218d414785dd0da2324c559cd0b131101ce2d3807f00120eec19980270c4a2594147816500a61b441998165004e30144ff8b5b0d9601ca368c7a713fd169e004807f0c6a169c013862512ca177415d86d113fe342c3658c27226e1c967cb8355067a3992368c6350666313a2d3c7a713fe0ccc9508e7280ff002414785a707760ed403f82e307760ed431a828f089e2aca03fc2e5102a05940298c05004e19b42ee8a510c4a25943db856d131a009c94c82ad05ea01fc22780208b4f002431a86d1011a009c3128965057619541cf88150e4a4f246e085a70f4e1b2c8998e9b18ca3fca2d3c60b2b7e34f46288b530b4e3972392c6d1102a002431a83c7031a0a3c39280799b5a38b47938eff00b601e2392c00905ca18d436883c7004e18944b285dd0f6e0a3c2b6844f0366014c94c82ad02f601fa368c027001218944b2872505c64f2437e83c1051e1964a9f93650da2320c649cbb505f5320e31a898d089e55bc634d11327511c9600480270c4a259437e83c10c6a0a3c2ee8725176a1b0c227850d030631a4029896098d3009c1af8c1314ca425a392c00905ca009c31289650dfa0f042ee87b70c6a0a3c336856d089e143439284b714ca13e41af9299055a061c029807e95372a5c54d8a99154a3c3c5504c27858e3ec47844c07905a060c5f04c059d36262c0a44815902a309a5f0c66105f12da674e8e871cb6395474a85f30b9a24c25b3c283005d0fa612583e8959b05942ba898f1a9244ca52cc15f193d262e71681051b59221e4c6888689631f9439d43079af2041452c42a3860e2c5207ecc5306122b32004c29900120a0407e94a081930b8c17980c8845b0a8c7de40fd9316593c258800909f60f0c142898b073e29ec8ee828505020a0c17182ab055a0bcc07e84fb05762c3c397822d01922d447838db6845b13ec5b4851c81fb0b8c27d91dd050a0a0414180fd06de014c26185fd0b2a263a07ec13705e60ab415582e309f60cccb2782bb161e1cbc89d822d04ae03f2116cb6716d236846b48be104de210c483822d1de21b825f0d0e709aa12147194b698b2638125b3c4fb0a3908b65ab8b550fc608b45f08dff03e6041453a8a7e845b25b4116451d9e4a116a07ec2e501fa14741568cb8845b29d453f822d156d2d3e35b90aa884f109c91f4a2fa22607a4b1b4a25911a405c80684651d25262e4c5829905c6002427d8b668fab13ec01387f30cea45947a785950fa9262e00480270fe619d414c82e505020a1417994a10f6e08e418c8f4f0ac6116c0f4849d149d207601c80431ae514be60283ef169d0a96135828505e628aa004c2a508860022295ce070f4a4282221c2e30225054677a8d8880130a945868443054a0b8c15582ad0012116c3238b0f0cee52dc0f486b70b8e10fc07f8f11073e0a040a883c30a162884292852b215256fc40e8da082a31fe42868fc10a5e232a004c443054a191c1718677296e171c24e845b05320a0c17889c1230a138427f84f3144a0ccc23f82bb0aea44740f1805300121c4408c815092db368c082896c903b207455188c786122fd240ec98f026e153c8bc8da312da0c2464194f3152d032640e8214801334bc52c8d79020a231c00480c888870a94586845b054a191c171826b145e07a435b84990ee610fc2218a210a1a06cc4c588ca945f28bc22d86750532332c5108a2588b6181c038849d05022892517c2a5145e2c361798298945f0a9413582e308b619d41e0829907863f4c28680711996181c87c896506be0c7c02987109317014c6494969a23a436a40ec15702be1c422fec26b05e20a0c1568ee489634ecc4cb93b0854b12c49ad82a505ca12c458793b301aa0aec2fe89ef08b6444c8dc80f312d227043e68575131e0f9c2a245fd854a0b9425880d501a628bc15d836506be06cc2ba943513de0f8488993a90a8a14cc5b490e6896312c414c45a9819e035c01744b1854a28bc1728b0d08b6181c2fe91130ff2270452789a5296e181c27e84e1222601c4ac0836f2752) (q (ReplayFast.packedGroup 6 0x2402f839f144a0f041dd85e5235a012c2478298902b407c77f8f41207a119474d448f84f217948d6804b002e2e0c211865505ca0aac1948d35011a112c2838501102a1f9c2478fcd0d4a3eec76d95991b35123e5a98a4b0b162394471886d115a4c242478b3901822a5a525cb3f17a5289600485e5235a012c14c82d1001217945c18a251cb129067509037099a40f2512c3b500be0dbc512842726c92896004805f170617948d6803100960ed4013829905ca005c1b7918304ca1f143d287f30f8e112c286961f09c2448c2988b5b202240e44c58cdb1b590996253826505e62fa24acc35f22d924fea0b81d522ed24ee49d8e32926311540044805a49641023eacdab1dfa403c92590328daf0a0c388449f8d86459202fd43700130024149805e84370aac46c407f855a171202fc009037201fc34d821b00be1904a5b8b0f0f9a002404c82bb051a1f5424f850507860ef427f8ed319222b34aa7832b1ce64024adf449f8012017c402809900fe086c146890b0d361f54a9885c70c8252dc58787cd0f8e1f4415d849f09f6165c648822b04ae0be49e482ab0dae263c4ac8333169d1b5e945833312b1127e004802501260a3404c80270a1a1a047718133097226249c0902b212d086e02f807f001220141cf821b0a0a0f0c2ba856b281a0a341de853b2a62171c32094b7161e1f3404c807505761a6caa7890b0faa0cac29c8129025a34d424f80bb05c608f467880e517aa1fb483a8a2515b1086e00481b900fe0024146821b08eb4a643ea421b8012017c03f95310b8e1904a5b8b0f100a086c171828d01320aec4858dcf2792078c81781190f8e11d427d909b097e27fc36b82c7027a24c236bcd2f1ca61b5c13849319de63c1477b8f011dfa3adc2f886bd1261086e004809301160a3402f807f0c8252dc0138805121611d42ca821a893f31fc138883d2106383416c8e1b1cce3f8210dc0250fa2086c17244758a1a15ac25c94ce84370bd46f18c97047624fa10cc231093e11d203fc07f043200240dc83bd0126022c146875709fe14141e1805f01322f7c12f821b2792292c06d421b85ca2c3c10d82ab065501fe10c80090372024c146875707861cc402f916d01264cfc03f809905ca290432386770b8e39ccadf910118fe38348448f8097bf0bec17f82e322b129de07c849e938b39e41ad8fb68433002414682fb14ee00240dc83c700be2c3c10c89c52562024c045828d05760b8c486932317be0bfa4e2c093011641cc4e281271aba317448680cf05c9086602f8b0f14ee4ac40048219051a086e15d929905f60bfc10d86b705c62f7e8ac88d917b7370c7d74b699dc6143210cc05f161e29dc9588009051a0bec17181b9051a024c4b0812905fe08c417d92990d6e0f1c11a94550f9614e4389822b0436022c04c82bb04322d3eadf8c23221d08669458ca50a7639cc47b808d29e22f6c5f98bfd04322f7a53bc05f276200241da828d00be20145a7836f0666024c045802705764a6417d82ff0c3e1adc17183251b2e456453b4b4f8012024c146805f100a0d7c199802705764a6417d82ff12c2187c4a5821b0d6e0b8c0948a778cee171c4acc95916a2443a4acc95918fd290699182e4889b1c5c0b9844c944b2a8c44f8a96942f0774846493f86de0f1a485c09318ba1fee1568be08fab2d3c21046b98126476c62e432585620c6c62e4307a6d209c202fc3070e62201433686750f06002415d80270e3a1d5c1468093064a1f54171802711561a6c5f091570d724ea408c89ff16d235347228041220e017a3eac675100a0c1c004866d004e1c742828757051a0f0c19287ef0e621a6c33a802711561ae43e6808b01261eb417282f5055a1adc62e9171039e0dfc10389ff1a9a391470f8dc527ed0dfe40f820c864b0dfc72b4307860e19d40048099121606e41468093064a002434c828d253219d401388ab0116024c3e882e505ea1adc1568f9f0faa1fec36694a10f2a51523eac7d10faa2ed42ca893e92170c1c402890a864b0b8c01388ab1b9e2f8419280db0b4e0f1a485c00903720a34013867511561b9e2868093180e060c1568c5c860f289400480270fe6201414683072942285c03f84fb0dce08ac17f46e785ca1adc7cf87f3204e0ccc04c91cf0b2e1e9c17286b7057648fc63f890b0dce25664ac8270944b0024146807f001206e450b82e50d6e19b433a847f004e1e7c3d28e12942f0a3494c4a05804e4f244ad488788fe07a4172480588a20022193c7f322dd0c1e336867514a23d744434073905a0c9c5f04009801201cc01685dd2a62191c14782fa80e701cc8e7807323ba00243128307004e25941718635051e01cc3f982bb100a281428387a70d9a1b1c1e883c6940b01cc28383070012177431280270f6e01cc3f987ad057619b41718965100a4f249a885630c6a0a3c1e3837314a213ec2ca84c122ca0e1c3e480db006228144ff95be940b34bc7298d7900b609ec841883d13fe09ba402d3772792177431280270f6e0a3c3f983c10dfa0ed468b87ad0ac619649bc836f19ea13ec2278595140a1f2406d8031142e20146784a17866634bc729826f0daf20f484182d914490c1e08980730a0e0024312802712ca18d414780730fe619b42ee8307078e294436b87a70d9a0f4236bc02702ca014c3f9866d0bba18943db8b1b14a2) (ReplayFast.packedGroup 6 0x42b44f08231225e2ce48d6499f83a21bbc1da814d133a19f4527829908b60bcc6268c7d1382267a63ed0810a1931965478c4f86122efa626c7a50f3e41b44c64a4f829a01dc14c867d2226116c4e08a4f131a267a377c37103a305345bd86ef03a206cc1a641d18dde07440b24c058bba0a3c71f4b7781fe232a5b1cba9171644c45d649f1850241124c2c00b129d1bbe0a684e793fe2dea197c7f30ac6586a0e8c14d0cfa0744197804d291a138c85b9261130a14040ff8205009a037405389f10dde139a4e1d0c121ea2f8a377c04d01ba029c102834d03421bba4c2c14d16f60744197804d029a267433e84e324c2357475d8205009a4f9406e80a704162ed44d083c7130a0c024cfc98f2b850cbe0e8814d065e15a669a8b7a865f4f944ce867d065a0cbc93084e3215a024c5b141d1829a19f44ce85691386267c960825316ee41645da821303a2519c17e499f82a60564330899e96ef15a484389c2933f3574a39817d133d270e0a6856922b23cb44cf825325ba2674197867d1c02026c4c08501077634d4273c00b09cd15a60a689c30ad22ddc5bd4bf3853e2df63c383c696ef19f436190671d7659841e349c38ad2053433e89c3133a3574930814d215a17744ce9473024e19f45da8b7700921e1a5bbcb7716f7002ca2d4b77869a4fec4b04569829a19f44e180270402081c2b489db16ee002ca2d8ebb078e06242864b77933a19f46ae812728e649842c090ad16c717743c344e796ee2dec5bc8b7d09ce2dd2525c2811b1d270e52583c71496053433e82150ad2280c0a6800b1385292e0a69159103f0a0403b82fe829b08cc0a646b98bb231fa13fcc7f1e3a09c441e908304fe3f82232cc7f04e24eec706883d099e420c13f900e864b133cabc414d864a11940a6815702be009c35c82e5055a106c62e82948d73401406786b905291e3e3128285052d127e6948e851f4511961b883258466053423283250122054c04d829506ea2d8a232cbf3093e0c942328a4b1f463dec3c78f9c88cb053423283250416081c1728647005a2d8c14b82f1103d2fce2328325161e053475d8d5d024e51cc15582e525920dd43e589449213546414b4465864a127c15d84650c8e56f45a9449f804e2d3a192c2330cea0534192809102b2054c24f82e306ea455a24fc15302b2198401382e5210e2ed420d82fe8123009c04d907681130244044802e864b0c940a692b70cea009c48492a117e60b8c105804d22ae0dd41428129093d2fce0a68325004e2d3c172943718fa323caa44325829a0c942b48bb5042a0b8c5edc0d711590c960138b4f08ca0b8c1924b4f92122bc2192c027029a19d433682e5042a1e943cf850d0e520bcc6c78af106490d365a78ec7069a0d4476d4b4f9d8e3ed4766414d8466009c484814c96373f0c764490997e649b46b8928f0f961f44323862d1635119615d82e522264ea47ca8e711d9a3ccc2328fa2829b05344848b4e864b2cfc1924909813608cc484814d053e115411983251796246e2048d3c9213026c0a68909286e08cc14f82e5089e0ab496287852a924afc20486a4864b341499295be829b08cc5ef8233029a0dc4192836884370574013891b03ba37dc50b414d829a08cc1b886750cda50dc013821b05ca2f6c60295850f4a012414f844f258a45825edc37106d2049c01381b102ba106c14a421b86e20da4093865923ca02a410d4325961e049c1988bdb16c60c941724bdb961e049c60391e484370dc40ae809b0cea19b41b48127004e541414a86252422086c5b3c2e508370ab45b3421ba6ee106c38881390ada2ed20a6c507189a0594119814d189e2d8c22b845105ca0aec962821b0d6e2f6a627c507189a059427d8233029a2c3c9e48b8317be2bc4196905b1a6a56fa626c2330a0e05341b89585009a01245b1cb63053d309e7308e6c980f278c1984c0586d20dc409395850cb201241728295053e189416082f30b0d2fce9368281055a0a541cd80930f2905360a6823317bf35c4140951897a70ecc57b414d8a0e13ec5e9833304661fcc3c1837106d2049ca1b86590986460c17287ad0ac607a4aa48aaf15a231fc0608e2b1c6605347074bd38a0e2d3e578816504660aec5a78b539ce23e8c76689b11f112d3e1198b3f88ae2ae622a829e94ff04ac19443238ac20c8a53aca75156e0fbc53f41e59ad607946d545119f963f447df8fc90996144455c4b39802e0144aad4ad99cfe3b741ad8fda959b15d42b589eb28112a6e964909294972aa41848bfc9483290426c84cb1d3108ce00485e5046619dc3238a2597060b92456ccff05fa0df406d4233846600245c18505144a017c10a800904661fbc3d68773115a2d6c22b850b180928960048b830012179472c8009170600242f28233004e19b438e863508ae0b94586898c915b0f0c119c00908aa08ca04ac0950d4a2aea0edc457053105fe0ed817e891f392477e84d31e090996520903109a63a6a119c0090bca46b4025801700be0e7c14c8279091e09941e083bb0a0208ccb1f95310cee2c3c3218647226a0bf4a04837d0a0e15aa119c5e5235a005c5c1825323320ca428080150cda08cc28382151a6a11cc29d808d093a2a6c46394a511ca0c244368d1484cb123c00485e5235a012c14c8b8300be009c1408009078e085417286472b7a1e7c3d28264891f)))) (q (q (ReplayFast.packedGroup 6 0x26c48d86330a0e19c432a850106d62e0ca1b91ad08960a7c14c82e5002e0eec4e38219073e025470586b705e2232c0418d3507ba0ca2041c51104ca13048e288d90d4a020a1b5c0a50a02026c48d863308b60dac171860709f90dae052891b0a0e18cc04d802705120a7c1cf8e0b043202544c786910c66116c14c860700a601c44a08711097a221a144c09b0c6606cc14f42198366382c10a40a5923618cc10c823305520a24146845110c212dc0524289923618cc10c823316f9086648d863304660aec32a829f167e024c3b5821905c60a240b2953d109e02a41f388d91a7a3692144c6330ed60aa414f8093167e074401380cf2592317431f850d12e23b8c5888a0309722bc41b589c30ad6294a10cc91b0c6608cc0138289043212de3488aa6843318cc14f8093167e0b943b5808b03a219ac28685750d2211fc4438219016e14d425c8c5c8513246c319876b05520a7c0498297167e074411980270c7e14344b882151e5a15ac27c851f096e25041448af12a9125c64ed933f1dc5246e0a68233846619ac338862f1aa10dae28889f4846708cc1b545118a222f8c2ad8bf88a23153c2aa8be686d7009c1b5863517d90f968ec902e86d70f941b8836b07ca009c31a89712ba607044ba84ff052e074459f83690126049c261956d06ea29dc67b82e5285a11fa1f2c3e506d6009c48d8635038213fc5878a0303a22cfcadf92c51922263a1f2d4370a16141427f863503820dac013891b13b6059432a8b0f227633dc7d68cf7004e0a7c045809312a2284c28883e51d762f5429e90e718e10dae013891b06d527d66388be2923719c4335862f0e3a34421b5c5050ad60dac01385dd27661ddc58788f3128d0dae15d8b1d13ea15d4a06856b161e070427f94f92812005c261918d06d6280cadf891b16a527d64fa8975193a578258ec575281a15ac9d98b0f004e329465c85dd09fe2c7265cc1c109fe44eca044ca58aea082c1728c9f8d6e32760e892c4992f3db47e5833d1dfd324e9318370945719b45154bed838226bc71a474f9dba3d5419b8f7e8c2f02c46c843d187a245a22a3c5cf2982185a2a0c74f276114f62a0853d17f2151c5f64c7d80a2561263ad0111b5a3bfc9259038935f19b43d289ae98e32f9c32b8bd0940b4ddc50241d7804e075a191c55706450c66134831896db1adc7cc4b3d884a36f24c8c0271b190b26164899083b3076463a461f804e187a509c26d142528ee1358a3a887705dc21d4b1d8eee3482584c25519392b4e3e28b1c85c313ec17044e5845e1392527c64b15a5006e00d86b0941f09b450745a184da16823c9c7ef18e10bde1fe87928323064417b8b6c8d0f2cf41ff91728d0b1a14343883a8a8315045f1493f8bba23de31282c090c724fc2d7913a90b34f8c5e3484f940651bc75d46078c4a116c30382988ddf2ce43e682f51bc620ca35cc2ff147a08c489c454b93d6191c90844e39e4e213c80841d188a20742232c951042509fe2a5827f194105fe0bf8e2884ff0ffc2a5421b87f60fe459841d1889e0a7a0a6c14d03a209fc2838501013611940ad80df133a50dc1e0802709c6218c2ee88f3089e11fc4ce913b035a068c0aa815b078235b433e87a50ada21647fd821b0e5e08c401044e3a1b20a7a232c3c106e109fe0a6867d09c60cbc37791cf18263eb406f943708fe053433e899d09c613ec13f8d6d0e5e39aa13fc14d0cfa138c19786ef239e304c7d6899d22921fcca1b81d1066635b40138373076a0da4ac283150092519c14f85dd11e6113c2d080df057a23dc35c846504fd1e160058ea289c71e143778049029a19f40138a4f0d86138ca1a850d18263b8a271c14d149e1e1422886ef03a2055c62e800b0cfa012428686c3286e267463e8ea31612452427c849f20ce0a3427189c0961342dc3b98dc927ea2c248034c7d876a292a527c7850dde012404581d1029a267433e879f2b42293c2b695852ada58ac9758b09851a2702527c14d0cfa26743778785009256842868ad70f3e50dc0e8820b040e002c751849f051a4e3c5ec4785829a31f406f86ef286e07443c290d908fe17748568d6d004e19f43db899d11e61e9454d850d149e401c1478a3c949f0ed40d485a11b1d1e1663e86ef286e074422d8a4f00161e12431c51d05351e160a6899d0dde4d0406f943703a20ccc751849f06be320c3c288630aba439a431cb09228e379a3c2c14d133a1bbc9a0867d0f4a1e7c2b6850d0f0a04e4278807710c5320e5998c7f861229ba3c2cc130a1a10fc3c24c7d83a21bbc286815f029a19f44ce8c7d0bba436422790ad216e49848a492e9200e0a3c8ab4c7d829a0744377850d02be19f4a1b899d004e116c4119341087e13c42238d572176254463e8eb108fd31f63d2879f040e13a414c4c0581822a225ecc0771479293e1da829e89ef13dc11b499fa7ca037c93083308ddf1bbc0e883b5029a35b44ce867d133e1fcc27d872f149e17945ec4a4f829a267437781d1076a35b44cf84fb0e5e19f419787f306de293c045828d0126270459c87cd176a0bd4419859502552ce63278238949f293c85d8b39215a1774a744b3980ee0bec147851c949f3d2c889499f8dde07440a6899f051a024c1b789c100ee457418d8960938301dc17d499f8dde05344ce8c0503a21bbc1da814d1ada19f44ce899f0bca) (q (ReplayFast.packedGroup 6 0xae43bd8530867f1c94760833f1db517ae30184488a5b1eac304907a8a2738c474f81ed1f9d138e15782c085933f2c81e903b1eda0b247a043218c3e0b020dccbbf178a2bac96f8b9280f706e403d828d013613fc27d851309c60c840dc84ff0299144e03d807900ee0c84049828d17b20bfc4b0823106364ee2271c5e315650c8603d807900ee0a340dc958b0126026c27183c715ae3d9485383212001138e03c807b013601dc1498aa700160ed435a87f10fb21dac0dc84e101260a3403a839f08a2144c223807900ee42448008a3d09c608ac9f2938f138e2ad2289c00b15c62ea444f8b8a8373144c0dc83c3077a01ec049808b051a01e43ab875b0e9601dc2908b7b17b21de417f82fb04561bbc7394513837201ec149807919d50f463d3814c837301ec146809b00f214340dc85130bc64f443d087a71a1614b438694a10d8e0f42296d3d1076a1bf42964513829a06e603d809b052606e2235c0df0412286203dc07900f6144c191c63509fe116c14c85eb00e23d5c522407b80f211ac191807b06d7178c1b5462f85024a622f5c28f1586116a2b7c3ff194114b66b6872f1afd148603b8a20864711ac0a6407b8a26148437e879b0f420d942f183c3076a009c303852d0c820c8c01385210bc6144c37e86072c220f0c1e0850d0ade10fc03d456f804e14842f185130f421e6c37e852d0c820d8403c86b904720a3c57c43238bc60c8a296c93f0582129c14c432389f60c8a290c46b07860532289c46b030513f62d88aea896f3754719835b1b8d08b69f2822c88d711ac27f87f523fa18cc2899185053111ae348887b08d51246286828510dd104e5418a930826297a235c079276e18cc23587c30f8e1fdc22d84910a4213f414c8071089212dc24e9293213e14b4989452180f21f0c3e3845b09224edca0684b709fb14045be44b7853201c42868b770891124622d83c10a1a208c21f84eb07820ed403c948100160a6413c95e11936502c23f8eb1088b263c222446b80f2520431980272bda255a223d4fd0ab62f0a222cb6315c510d606f804d1d49104e8988a8e87bb148483e436b933a1c32191cbe90e5e15ba189c5cb109108ce3958874830701e433e40c9882610547ef4083937e09ca03cc2bb004e020c2f180c90f4e19b43cd87a100f20ab4119870d0b6e1b2c3668a290d36448c50383230306141c04d829520ae0bcc4e183131f950c8e51291ad05e6012c14a4183804e01e404185e3019219b43cd87a1055a08cc5a7870d0d961e9c15d81831a510ab64b3871d10e908b6026816680f3020c064879b0cda19cc3d385e3004e002452691ab045a063428383c10136342c5128b830e1a0ab410a85b70d9628a421082f3140e2d6c64b8078845b0324041867300121e6c3368a4d0f421e9c2f18027045a0f1c52882811a160f42119c66d06321bf449f8296845b19b42f183190dfa46b449f80930531060e7ce8f8909923e6a0a8c50b0e15032606485410105032604180c90c5e1aac354900a819319ac04185e302a2032404185e3053e024c04d808b004e07444c98707030606e625b850c8307060c348871082a31c2c9ef86c9163103260418757010603241b2870a8193020c3ab8633096e08cc041870b0782178c38386c706664d9c68586330cd60aec28680c90532114422b84f9046a434c8658545037211fc19182d28193020c38583c10a1a138411985e30e0e1b1c9b3863305760a34064844b235a2e0c27c8031042a08bc2a2845d131629d40a88fd7045a3672064c0830e160f042868233004e178c199936718c6342c3358691050642040dc8a0706d608540648bda86d70aec0c88f0b08fe0c8e17183128467009c04185e326ce342c319866b096e15d43b582a90ad65034a0481b925061a3c235961f1a72232c0d380d72c7a03e210ccc6326ce42320c8c323032106e68798c94810708cc04186730299020e10c891b0106116425b40838432116404180270372022c049836b06d20dc414b812716ce4764509436b8432020c0dc891b08b20aa4228867104660a343738860837306c40dc83708433020c10c891b004e0dac30e86ab0d522fa44a0436b923612dc041821906de246c34e8233004e541428684e106d6111c18e89410bd611142a283dd1706116a1eec57506e20e7c1b7833305760b946b183dd07be13f421a951309221adc8f645459a924b4c687443593160544137883d107e1ff440084352032406c2e5861489fb15d49898b5b09f9111e48d836b0aea19c433580270466020ca82850d21de086498d8371073e0dbc15d9365088e112c27c876b045e14d45ad8b830aea13f64c582651575111e2ba898f0a890dae11980832a0a143410c931b06de246c1b59365055627aa1b5c6710cd6009c87784471e5a0dac25ec44b09f1111e338866b004e43bc17180d712fa55049d4876b0d222b34456436b85ca085479680530ad6550427c86b7088a111c50b4219923618cc48d94370432141c27d8aa708b643dc86d806b00de25a45fd421984320dac9e491e50152029c4b5865886d7246c10c9437010619ac3388233004e0a64a82829f0a1a304c12f835f21de495417285750576009c2a2828505e2237411d8a6516b6078411b84ef12da29d43704219804e020c0af815705320a7c5568b66814b15542b08b40812b054c1ba4083814a) (ReplayFast.packedGroup 6 0x228c297c08f0cc114661fa8b33244e239448c886d0fda1fc403b899510ba2cd428c860b0d5e19a4337852f0b2243bc5288b2d164e4a54984830d04f21ae22c8c7f1047218143db82852bd114be1d783a9164a4d34593451984fe2b3c3f88077132a146459383bb05023584b3a87130e4e1cac39f8d5b075e1abc59286270cc6228c047887e87eb09fc567880d18fd0b86595899b03f2128cb168b2e84ff09fc5998c7f07ea21d40c68077217209e414082e087eb18d404c818d0f32414c13f8b3307ea2cdc43a8b310cfa155432f89990ade0f0c2ba8fa8888f1c8c93a4313888e2caa13fc27f19ce2cd213fc3b310ea2cc4398869d07ea2cdc3ef824b031a1644a4888e504fe2464319934d164e0b8428c92fd062612321fac52f190621d4598807707ea2cd442ec631073e0f0c51094830eea2cea1fac87516622cac91388e5123201dc4ca83f5165a22bc334866f10de43bc142885c8a5f21d403b88ad217209e4140852e915b063431a88ad20a60eb408a8b24915b21d4598824b084a2ccc3f485910c6a0264472886d00ee42e43cc8279164e4c2427f8b2c90eb01dc9408b3306124774537485d8c0a57a2252c7150ece129498288cd11e91f663f287df17911de632288b48db3092cb4f81968c9b002433e416780120bba015c0190056059a310c3290656009456345718c420b0a183c5d9060d14e640684252c8e2e4a29bcff71fca11f47f945338906511a131c26319c111d611c838913710b3e17882ce888b00dc9be43e9858237c46374323884a01ea185c6730011079e3f283e883231afc8834161809e488a052d39900be0f0c07180a482731f94191405f80be044a08bc07722a5017e02f80a5101a045c9cc8160822f017c05280d501c720340b2405f80be0a3c07185dd167a42e2071c05f051e3c6402f89ef051e0294026880d01aa0b9c99180e30c5a50d48d680f182722d6c0f340e18f1a333a02fc0a5004e03c402f811704aa038208bc0a5009a03c402f84250cfa066c911405f884a017a078c0a501e2009c40680e104aa311a070c04d173e045c4aa80e081e302941af8027009a203406a82e70532038ca1a80f10c0e17a407982af11ba0bcc28690ef0db22994794876f0c9a06440f3c56d2cc903c640689ef05ce46b417980f10f624fe42b681392c3e1ada078c575089627bc17383330202372429981910ddd02960f3875d0226079c21280a501e24ed4ad140f1884a24c2052c1e7051e3c640f3828f12820c2c0f391dd05ce0a3c991880d078e1154312862d051e2e7c4f780d301aa009c227857501e214dc05284450322236456c430b83ce477414783b512820b9c312862d06de350419980d502021154886830b13de0aecaac90b908ea1f3429c81910ae22d446db444585ce009c696890d143a0b02191c7e917890296052966484db40d423c901c84b31fbc4e890d50585079e089939904b2079c136832327e20a640138425009e03bc0278285244627444ce89e083cf079c4b4432d938a3b52136c29904b2079c21289690fde14141368009050a21d2136ccab05c6289212cc1e704da09649f88445077a1d6c196832913fa1de44f78b0d07cd11160f38259101a453a136c80d03ce0a6412c8ebd0eb60a6421280f3050a09b41738009161e2782136c299070a2c3415589b884b3109412c867d084a2e0c00442598f0e096469a81e70ade109400593ab170109660f380cd05ce09642f4826d0eb62e7c4f782992402116c37080f311ba0bcc52b426d901a0f1a12cc80d078e1d6c12c94a112f5096669a916f014a040422586ee83cf4e6408980e306de0964136819b07860ed4212829904f221749f8899d180e079c22d8c4d101a002c39984448a5f002c40682e1966a2c9c5679131166109b60cd83c3076a1ec4297826d27e2460c3d587c513de203491191b9009e116c399850d05c2587c5b6912a84db20343d8819b04da0f0c900829905ce27bc286856d1e521adc3ec841a90bb109433a8ee88617394c6bc805b061514be12e897101e604aa185cd2f218a35e212cc36f07860ed41cf880d05324e640718279061614bc00582588a5f109433e88ac8617044c05d82990506038c9cc80f304da0f0c1da880d084a21c418d831f11ba171c4c985e908460c2cab08b5716aa24b43f683e9295614bc47185550cbe39ea185c2bb066604049d5830b10ba20fc1388eda932717940044265948209920c5c06f0315262e6058c430b622c524b8c7f323061eaa4b6c80d084a4b5a12ccd0919b233048988259164d25a64068b7c915b002c9d588ac92af13bc52d47818b0e1e0411c494193a242e249fc41500ba1ffa48dc98d0ada13b409c48ad901a10945758bbf29222f1244fd2c12095221e3ba887b8fe61eaa43ac0270bd241ea430d57f1dcd213eada91512a9121263d389ae8fb312e409c477b9ce23e242688f9a8ed759640d4471d80ee33fa388d4f127262e12377d0391b5a4044acc8efe8dcf3df47c284cf1ee91b861348071005d1aae80a8db11e06566481f46a5888e33b228ac5ab0a291a3e87784f88adf27742b746039f4e3b52052c0a50c050e861d083af182d19c65058bcc8cd736cc6c383451b2915be2b78cc88a5327ec294463f9aaa393c76f40b58a4e02d2304c5d72879100666c840107fe2dca301cb470aae2fe2298d3132256))) (q (ReplayFast.packedGroup 6 0xe740698f4c8cef16d42d58079084a19da451cc6f17ee083243fce9309a6405a27bc4f70471106e052829e871f04ac7dc841b071e1f2243ac5d70de90dee751837a90df20341408af090bb0264052483b8c8a268a41bcfa11fd237ca402ca3913791e6693c91408f2301e435842cd8ae20b323b5c70511b919063d38a1b29024edc32093a70c87178c321841e8ebf2d2c8d646438c8627da0d6c80d035a068c81445a389b6168a39fc97523711b0608082bb10e2015449b46ad8d82064c356470983da03d2368c5d9006e0d4413a46ada1860002349c03506b6333a21cd3ff278210e49a388cf27451a162e78f8c8c1b173c02e84448b031c8c74b44e1884a01e2191c3230011047e28f81e880c70c8403184e1023e56ca262c239083e06fc10b411f898a018c08f86af0642346c62b85670f3a438c87f81bf0d26107a270c0630d5e138419095b489c3033c19086af00c63e3c6a28d1b0ace3b0a262c4c501aa5a6426286af239e07643908e970a1a047c12a87b10402279c11a860d228913162c091cf0d5e07643908e970a1a13143f887b100c6047c19084e10d091a866138e5f1e9239da342c45b0c1a13e48678ebb2b7e3414024933e8c1b009c1178229046a25f41bf44e189d613822c0d1cf03b21abc3908e970a1a13143f890e100c6047c19081a90ed6544c228942f09c33e6c7c48fa3099e0d34adf44c58d5e076419089d1004e17a483d8285053a11442964063823e1abc0ec806315e21fbcb47811f00c62bc435786f90dfe237407b802711561fbc87481d91d860a2c160828513950a2e3b8920280c7473c4f881d9004e1fbc391875f0dfe13143ce87b705161c8c4a2906700c513160ec87ef0e461d7c37c86ff004e22ac11c445f95ea347c1d9808c823f13142b3845f03b21abc19083672a261384776833303c63b9c77e8e49023e13446da44e183b21abc35084e1098a159c22f83672a260c8416691cf0b020a7c2868ad7266a28022c0c4e1098a159c22f83672a26076435782cd053e473c28682bb27761abc0ec802700ea026456b808b01262abc43389510d5a28043f4906505764eec29d848720c2196c104897d01ca08da270c4c50ace117c1b395130d5e0c840ec8eed06660aec0f1877b09c23b2c72144e1a77639bca6f8f8a898b1abc22f837d0f62126e38286fd11b9117e0ec829b804e055c39f80cf200a08140ff85810535104607c91c286430c84a1b832100f203548ac934b22890c8619082ef0bce1a121a3d11d0f610c8617787b10a761c8487089d10846076415d91cf0f06078c1058685214a171c2d690e3064231ac2258457093627fc1a3850d097e1cc43ea841108be35ec3848db288bf00dc13b8843120e548c402901688233c146c3908b1c910d1e06a89ff0176009c15d81e309c213fc4be84f92a2613141b78119011a10441a38f011dee3c0c6c38c5b1de63b0430684170c724d1c1338836868f0d1c6d78da71af636546d98db10c1a01046534347806e0d1c9214411954a2f745f78bf515ee091c22f434790be1ff43f186d120823a748098f6f08220d1c86489328da300dc3069347202e40548068ca71ec5169e4e88b6e86434384852908f0641138e17882e68643009c06b80cf02f21ec439092b7047a19843cc937b1ac20caa0ecc73f03b2178434241d98d5e07643d883210e7e082c2d3839f09c603542b8927f0c16473c4ff808d2b7e34f4280840b0f22231c18486d08f232a8c9988a9e8b4f0c8435781d90f621cfc105802701ae033c0bc8459227d0c8627186af03b21ec439f820b01aa15c439090e124fe009c8e783212b7e143442e897d2a26169c1cc8af11a09169e14789888643009c1908d3489c71abc0ec87b10e7e082c2b8872121c2009c8e7937b06de0c86a89885c83b31cfc0ec85a7004e177c312863510761abc3c880d7019e496c2718e19078e1bf4190485d889e14344be84f88b4f076448444e383b2009c2ef86250d9a0c820ecc5df004e189435782e703b21b34271441b805e0a1c19841d9851e033c357879124b6035c69d82e71076177c01386250c6a0abc20d82c103b2169c34281e915e2346241dc5df004e1abc3c88817019e035c31a88f902f21c3436586cd0f3200bc14180cf004e035c0bc89610f33054c96547918d5e0b9c15786af05ce033c06b86350bbe009c8e7848b05ea08f44be81790a191cfe35782ee8e431f14b464571804e15c2357c43300f1122e3d1879d0f66122a342c0d7235919beae096148cd3438c175432d9d220cb2325c5d51205008601083c68c4f0ae42da864b04f918160138ce920cd16463e88bb51afe205a28cc5d906a24da413a44b38eae342a231c11f006a17c43fe88bb0d0a20ec21c84b308c6509424a43dfa00e0da418d83df10650fe61fd83f901e90fd68679313254d0efe03c82ee8627068479642e184d2394213fc889081d03d607a8875166103d61df827f159e2034537824f0a322cdc18288e31222239446683f516662c9c59b827f159e2034537824f01ea2cd41d487171b522caa07acb27166e1f7c2c48077249e195407a8721165a155432b82e1165103d613f8acf078a1fd459b8077047203d43b086db06261e421dfc27f159e01dc2c88b35077e111a2c8c27f159e2034537824f0a322cdc18288ed11160fd4599969b164a0eec14096750cc6) (q (ReplayFast.packedGroup 6 0x146e4a9932a88670acc40691dd084a0264052843304f20a04005807717562b8c5d482f9171646e4898843b175a18d46eb4433814a547a17ccb8b074e2b8a172ccbf05ca0dc449480a485cb095465f897f1dca0dba159c0270a360be415980f3101a10cc5a882e52d420334069849b2b0a2abc147841a85f30acc079860f16a21bdc85c82f90c3e1f3434c843b13a21e4ca8f880d078e47744c48099161e342a37bc80d05021bdc14683c70eae029237bc0990226026415d880d053e18d49b0845f1a51183e0798255285e03544e582128a37026428d86350a36183c20d8acd27b60a7a28dc60f101a117c8ee86f704f20a04a41851b16251bde013860f101a42e43fd87d12a3e0f1c04c8787115a02943168d0a8c1f03cc40684250c1e0acc2198b3d2d265a840cd82a1087609e417282cd01a6262c12e87f30dee17f45f4876b06dd146e604851b187d262eab18a65131651e456c948316252b6656c8c0d16922b2c6044ad982e616c46108ad916c12cf68ee80eb08662034159860f084a2994a4a8a652ac635243f594791112220c47489110b1e2d746208fa518392cde40689d7009201340874af397ca50c4621460f81e60a041da90b915e60be2231c24b02ea1c543f19063250a485447288e100ba246445881750e2a092c94285770fc64b8c99889a7242a1af4307803508c652d259ac2511aed2cce25382c11156194a598c28513212cbe12180f484d7473401b91c682a30a7c3a996250d8e1b2438585df18f64f4c0a880ab0c6609ac14a8c93009a4014a968123024a2ef41788239046e479412e87f884d731bc22e905d044e08c437b8c9282a30544055880d23ca142c0a8880d01561c2c64985df2a96036a0a8cb2f02a209ac06b80ab013641c20a8c15b02a12cbe40680ab01be0374023829f0ea6589438585bb20ba31ba596c6e91d412cae00a93c6932357744c84b2596b22c92594c5e500f60a7a535c24914d52c9e6dc83d3080a2c9666980f48c27504c3094b1d847e3d0a58cc015004a198a3c8c4250f212c3e3168786961714eca7f47fb802a1fea57fd0e52602123257cc30d21c92b3e2128ace95eb0ecca284af381322ef256dc4b92c792b660e18ad7910a220443688732aca0e02569c6330f212b3e03c95d4959b1bfc37c8992958f1bf438282c0856703cc01382b280ff03cc013926d05023c5403f8294958701e41734abb92160a5255ac1651cf928561298a148ff700943fd46d78e020dc2331c6d712c114be6b082810fa20a5417f86630a5d2abe0138a37021604342e2812b06dd289e3198d24921b1fc492c474d80f2289a1bac20526460bc411d83748e8710ec91b46798bba1d343a18623134a259c33c42b1921a0a1c1584aad824e4d42299c533204611dc81d49bf992e0cfc4df8ef9067a3d7c2418f708f8324f485e918e8e4f1f04393498d85522632004c07b084a0022159c2ab05fa0be414187cd24aa341c1f34073855601ca158c2b30562359a3cccfe3180a03d21f0c2ab07c208c43cc4a6fa3ae54f41774a65aa9a0ecc1d48afe877f0b941df4a5b95e2203495f41ef83de03d252cc6cb2681295e3ce87a3094d07ce27593bc83df07bc7418dcb03e63aaa529c1051c61291626d85d727d907c627581f09483002c07a4a3f9c3a44aa4b8c04309b61822153c00b054d07c674580252c25047626d811c83df07bc0f881ed1c7107be70481ef1fb124c66578fd4823b175c08e86bf27d51826304825a8013002448ac43b1c2d003e428885f0d7e003a482c6f52326248a461c9711c9200d46c3478b920e24d2097cd5f235a005400b812e8ccb175446188bb108e243c3328276887b20f442187fd120e10f42cf878a8ccf24c423ed02108f23fd423e8f010baa40849b6804f2082115c2258daf202601743338e9d041606b4420cc13218d199e31c8915108224141ad8a3f1b5e404c02e8fcd0cce0c245d34a3f85b63f3248ac00b122928a606d91d701bd1996332957888fb408423e9038943b159ca894a0bac7649f24abc20912ae08f24b6c96d101a109496c4931926238ba503c7d115a50b3638082cc8f5309ac45547278b9a4f02327c72729b9131e3e1864e8887203426344178fe61ea2064c417019110ee212844286ff10ec984421386fe084a4fec15b14b11c3e2ef870e805700ac7a849fb866642a24fbc48720c9254e12a895289cb13ec27249f587563152327c7cd0c9d27c6013907a93d72b6c65a49dd8bc63d723d4c7730f510b361e182cc939724a408842e5884a0bbc22182e48cb701d432d4465804e094c23249c780a241fa30bc4730c2e11b2016c6330daa1774322867b005a002422c8079022627bc8cd93790582337c3d649bf8f6246ac3cb48f78c5a23da221c099088602944df80990c8e2716ad1829e937f0b8c8ea44438132178c22190ac935f03cc4c849a38fe613ec51f4995a3aa01e24c9c0f311b925ee2f293dc92e300dc0208d7a8d27134c349495592aa3c042e68ee692ab173c2ed8ff4928b01dc15082fa810701142e7800b01052506023948c926f0cdc7b9493189024082481cb0b15e501a69bb806900da08f22d0d02f1f8a013410581ad23b10e560bf80f4835306a42d08d8e830b06141ca43ed87da3312467c20b0f610a2e34a828a898b1f143e587d1098922d65c1807a915f473c5dc48ad9c32) (ReplayFast.packedGroup 6 0xf045498feb1501017e2a9839f0016297c2128aeb0fd2260c47288ed1232222c02f92c715b9017e03b800b07862bb485c848d051a1b6c02f40bf8016090c0a78077017e2ba40fd8adf2172260c14688e500be246436d848c817f002c03b8141017e2f045c8810da17209e44fa40bf82820e7c3f489d9021a27b4a79817102de02fc06289b713661ffa0a7c69d073e002c5478a5f13b205cc54183b510b62dea086c7e925562762085ce2f0d4638c2016c5df14450036006844f005a34aa006c02d1a560b8c0068cbd1a9633ec2258d1d021604346a184c922b60d24686410d889634740868a5903e6328c08c84d7029d042e6a582e30896347465e85cf001a33ec0d6810d030e350c2758a5903e6130c65181190a52064c35690990202042a0c3c187194611ec19b83cb118206aa006c00d08963472006c2e3021a32f46a58757001a328c0c38d430d9613ac2618cef0686456c26b8d4703e24e9c69b84791a9d003665e81ad021a06cc52c8eb9001a350c2648d46885f109432642e398ce00b42288d2a830f1344aff892281df04a4026880d286a009c0ff820501a203bc0c38236825f55ec406902e8217078c9e4402d887a0b8c0d6810d1a3a350c01685ad0bc6353c23c8d3709064dc46a3402d85c6350c21e8d1d005a026401381ad021a10bc6a384371a9e11e4085812f1a6d10de01380790c8110be04c81ad090611dc6a78d3700f22502097c10d0d9606b42a1851f274a4dc4505856b09da1e8c324402d821a0b8c6a186cb087a347421781ad18ce116c21b8753113a4d9c452802d1a9e11e469b8483015a351c28f812f274900b60868753274e1e843cd86d5005a28ec69b846719c50b8e21e82e31a3910f6086936d03590b8e17184c909a2121421e81aa890b328c23dc1ad021a33bc6a3836315590b8e23d888f0ffa0b8a23dc57b0afa10f425784ad000a166c214443d917a226c171d37305c611646a5441180f21de2137c3630d9a1f020d6cc85035a04342438d4f0bc609bc3d3847b1a6e4d8c322842500f2286a137c1ad08461daa0d6c1ad1a3a043499e8c670bce328c22a844b197a352c69585cf26e60174450914d108e33ec8e687571a160cfa0d6c10d235634720d5c6c5024212d2097c4ed0f463ab2096c0db034206ac3e4410d890a09bc6a98d4f190a174421e810d025a350c0d68d1d09b6328c026820b025d06b66a98485190a10f482885e1197a352c2088ca3041606b2208c57f08ae112c6338d2b0f9e581a0d6c485190a043421e804f1aa609bc6a785d1025a350c097c1ad2af504b626784d31a3a328c02784570896082c65e8c671a5606b402e8840821b09bc6a78d53021a350cb0188bb121e1af465e89351a19043621e8485190a043468e804f0afe15ec2be8579025e46b42d9812d186230e461a84b9082104b60868d1d087a1214642857f0afa04b427d8c2e825b429427d860f226a12fc291812d04ba3342086c43d1aa609bc6a78485190a32f42658d4309c2043423c8d3726e216ec9e4907889c311e469b851f21fe07c431e44cb808a580c33283571a1904360f1820b194634343c688db19de3d8423c8d36821711e469b80ad140a042c08681310b8910f61378d4f1a8e10f42418d1c887b351c1378d4f1aa61214642857f0afa013c2658ca3235a32f42f0835b1a96115c2258c671a56581c02e843c8997351c265826f1a9e354c22a8d4b0b3e13846a1459f8afa580c45e84571136319c22593471a55132e1378d4f1aa6132c26a84d91a86347465184e1997a138422b8c6689c311546a58037236616bc225913b1a5614049b9861b11420ccca66448584de353c2438d1d08aa115c6a58c67197a112c23686f31a5511b616e910884df354c137859f0bae3474642803f2216350c23d8d370c8a18746a584e11946121426a8d470a3e4fbc0f8846d1bf6432c4ce461dab4630b430e87f11ab61aa436744e1807e442c6a1847b1a6e168c26d888f0ffa12146a58459089e1382242c03f0e8634ac0f884851a8d175e6a9845508ae112c6a58c671a564dcc4508847286e328cb038cbc87bb1b3c77583dd2291167e137899484b7175c12d90af1122167c47e476b990a351c2428d1c8e87096c858937289c334ac171c43718cd09be270807909c20aec1718d5319c632f468683570132319c01b826f107a22642338c691a6d138627093a905c6444a270cb831a6e3474270880d1aa61d0c26a84cf09b6351c6a1957b19451d0e1718ce308ce226444788a7117e354c270880d2c06350c23b8d472af6168c65144e189c20b8c33e8c690016037c2bd8579115d13861718ce300161e4c27087430ed634da3c9c2e3084a01e4005857f0af2444c5d04743884a4de468080de85c70b8c5ff874305c70b8c005857f0afa15e45d0908117611d0e17193870e851dae23388a910ae248221bc57f0afa10da3a2c00b04e51bde3518082897f12fc89a85652791187e22a95b486570ca4a1f832a8c1f20d425f44338cce40fa13bcc2317a20fc45f3414b8082052c13b42f9804e023c0438a1485672034159843300163c6403b8ae304f20a141408b8b05f247745d49131175a1d1417042f980162ebc03b91b91e320a045c5880d05f209e457180f3013247745d49131175a183c0a8932b274203d2307cbaf101a2b8c36d83c314862de43b08ced1915))))) (q (q (q (ReplayFast.packedGroup 6 0x19c3d1879d00c2023c0ad80bf0172098c90c40b98402056404d87d100ce1e743d18253004e0a5417981a7017213a205fc08f040205640a9806104a60c4c3308236811f0184033805504a63cb48ac919905f226043ab83c1037e228c77d4061aa3a01547e28253011e02fc03387a30f3a018436a85df27ca009c0bc86cd133e291c198417980ce1e743d1805506ce01dc131408f80c2015403387a307820f1403b8ce080c3019ca8e805527ca4db47e289a10f3a1e8c129921907820eec1e281bf26ba4b044518061011e069450c4061a226320202ad51d00f20184031825305de035c0bc881700aa083cb2f896082f301841738321191e025662b8409208d01860ec817905320254190830b05de082c06b82e700ce1e743d18567004e0abc52680610b5616dc34c87291a1657140d04061812a0c8418591cf00ce0b9c157879d149a4adc8eb802705de035c101820900c200bc10587a30ace06d411a82f50f7208e4160870508ea04d42769026836b009c03087bb036a14320bcc09506420c2c177820901ae0b9c8eb80670f3a1e8ca8e802700d20abc17882f3149a1eec11c849b0502281a04ac321061607640fb81cf00aa0254190830b039e019c17386ff1c760a9204ac28d16f9015617780d705ce07641908eed03f60aec013818d04a602540bc837d042228540ea805500ca07a477c844521d9073e190830b03ee083a0d7c299034a06bc1be81ce841f205c1908067239e4adc17d82ff20b20df41ba9459216e14cc4df89c31fe507ee0678dcd124907de033836506fa126a0e7c2f90531024604d829480db284c69d406783ee0244129806d00ce0764aa58bb50cc6073c0a9821083ef01b40fd81f70f6107ee048825300da009c0e99261056a2754108914311a907de0fb81fb00da2ed2103c19f138907ee048825300da019ca8e8027147a0bf41418231046a03dc3e98ffd041e023c50c41f78122094c03686471ed64b52048c06d176a01b404881f70b1a42d20fbc06d00ce018c04887f113aa18c401391cf092228f2048c06700da54743d886c3029a18d474b406d8122019c036837102b6018c03b406d834e0244033802706e201b4105815b0fde1e94947800b05de3a8c41b406d86e20da44a5815f223a161c17f82fd00da0a041ef4091812206b63f891f681230244033951d069a2dea0d3c567191e061e889876c8123019c031908700ce024403141718456094c16882fe80cf069c3378067034e0bbc3908171042a45647968187239e06b41e0836f143a3bec64790f1097a14320d6d51d00ce05c40d382ef09cd069e0c3951d029a18cc339868c80cf06b40d391cf2a3a05c40c3806703ee0534390836f143a08241e080272b86076406b80cf05ce17f42868ee3053107de0c3951d03f5019e0d381872a3a019c0fb81fb829a1ec20fbc3c1030e473c2b3850d087e28ba033c171034e0dbc1e08187004e473c03381f703b20c2c3d880d7019e0b9c3908a1d0a1a3b8c4be829905e208f20fbc0772a3a33fc0058187034e019c0b8836f076a0ccc3c181e327ca037469e8031029a1ec48868567143a1db46978275107a210c428887d080e0f2419885bb18de22344908fe5203a134474a4067aa3a0c8403341a783ee061c01387b103f602ac103823d034e0f1c1c3879507164b0406b9212840f081c0fd81ad2a3a086c5bd81d905e254ba10dc17113fd081e0fb87b10ace1c840d6818702e254748e783c709ce076411a8bf328aa114478641fb83ee27440d6818702e25474173926103f649041e341fba7ca0eec194856883ef061ca8e814d035b19bc0d5d51d1169061e0c386af0fde01dc8fa951d030e1abc03b83bd07861fbc0b88b7b0356065e0cb90ac835749844dc8d34832f179403d41878eba1fbca0083bd0786061c1958f69030e0c841e181712a3a15a20c3c3bd07861fbc0b881870bd20b0c12c876f032d068646e8a110cc5065e4f889d10f62438401382ef01ae080c46e8663050a08d409a8e110a59061e3a587ef2802009ca518077144209f43b78771166105c60b888cf05de05c40c3828d119e115c4e881a0830f05c4a8e818707860ef42b882590b4e39cc5bd418782e2233c4e88187032e0a3c0d0c2fb25321c7a0cbc18702e227443d888cf03661e1c1e3815702be454c64790f0830f05c43d88201040e009c9ba829913be061c0d087d2830f05c43d89375053209e4a8e91cf0b4e002c29d8137073e009c5f987871296104c1a3816d06122efc8d38aea82fb056450a4171aa3a0436a1b807a817f571c0be804708d5028652f8717075605cc3f2824b017e04340b8882710da24641d28a6b032e43941c0848d1c4a016c01a86bf09b2172c37a80a1122505c64729226821b0eac0b987e5049646bc36c88e5026e21b448c83a515fe2a0205fc7170756092c6d48a8880bf0e7c005805f017e08fc0a0810d151e27642a98f1f043e238c41781f707f60ed4540410d821a017a05fc05f0016053c2a980bf021b01dc83740bf873e297c1db8d311501017e1cf800b00be04344ec8173017e216c5ba40bf80be04342a9800b073e27640b98a83084a2e4c0c683c3017d04360a0823f00ee002c5478b9102e20f0c0868bc082e3002c0a0818d03c605945bf821b1cf9017e005805f029f2a3c4068ae880bf002c0a7805f15bd053e2a9880d078a) (q (ReplayFast.packedGroup 6 0x232c1f4406981b600c42b580dd05ce0aec101820903c640bc14c839f1a0617f417892c506de08f44ab88cb21e605b428688c307a21cc468987d504ee240c5ea887f08661fb492592148043009c027908508aa0a642828021170642942ca806909f6141c25f83890416080c20380dd005e0b9c0c083c70bfa0dba0c0c3850301101e3e483e9aa6e28e2010c3890a0e009c027908508aa112c12b84fb0b2e41445c185af053200840ff9055071e08d4a9b8986871f286427182368043434c1be82110b0a25441c7836f00410d36739895906990f464ff8f051c923c0c76d8fef1df9038674f89ff1d42392473e80e11d310f2e2888c74876f0d4449b439b87a2060a1c6c5dd053d0e2e2258e1a85f30be46014389809e037c06d807923ad0e1e261836e87031df44a3431f863e0dba1bac1c300c221e41ed43638b9e184a1a3c9eb2ab224b21a1c99914ce0c0c57443379b8e3a1c2438e9e835f06bc33e43318ff63c42195c1651d410ca60e1865c86430ccc9458d34862713ec5d9430b87e2266215ec2bd08764cda17ac2ef23ae035c493426f84de0bd217cc3b315f90bd617a87850c664d344c282f58062575417a85bb0b5e2b3c33f42f5804e0e7c319801a85c7252c4b742d1954e1432156d00505dd07e657381f915c90a960ba944e85131e743d18238830b0a1c0c2426f884a2b4a125c43b237105ae29a816b2b0e1dda11fc34f264108ce406816504aa2cda112c7c70fa22694ad1421b849a4fa2109cb0d05cd083e5ea853d0a7e155461241fb84ee1e5a050c0a1150507de11c87771d5907be5498a8301422a3a0e7c00b05de08540f741b9815a4c8c9ca412d809a04b4a8d41b589063bfa0d7c03101bd069e01b950a834b14cc29b41a181564aca0c5c2ab16f5056e1b0880d0966177c37f8099229d024e1fd8e7c811f0e241c8829480cf030452f4055808e2862018c18b00ce00c43d380552a3a023c11a843506f9023e0c5808f0126019c01885e30f4e0154013912505fa056c4558205009a1bf44eb418b80ce00c43d3905903163c4c03380310f361e8402a80770471062e03380310f4e419c10a85e300aa5474013864725aa094c0c586cd20d20d8c0938a3b13ba29449a7860100f60e6a0c5c0310c8e019c2f1879b0f42015401392c10572062c11c88ab0dfa276a0c5c6470bc61f443638b311475056e2f1837d028a0bf2049c50b00ce00c43d388f900aa024c05f828906d502fe8a590d306fa0be2049c1ab0061023e03380310bc61e6c3d087a700aa009c7b58647055a4b043668a3b07d20a14119829706c206bc1e3400d801a1292043c00d11e901860068224809700344034031810e24348e7806100aa024c0188067037e023c0258087004e496c10a837d103e3bec67f8c6f25821b349ae90cf26a6005c5b48bf28127012c043805500ce009c3f786ff0df2495c049877116621eda049c067010e107a047c08f00ce00c40308093051e0a343ab8bf28127023c030803113b601540338087004e473c05f82990126463c96089890dfe1d1c31382fa817f012c043806100ce009c2ef86250e1e1c3468581bf078e1b1c607802b009a419a047c90900aa019c03080870062002c3c78027239e0a04047829f017e1bfc262827c817f01d44a78dd70371023e03380552a3a009c387894f045a187a018c031076a012c92d808724e900c60338055011e012c0ad818b06ca0df4a32804b00ce062c1b2837d00aa056c0188efb225614ca018c18b051e012c033836506fa002c02a815b017e023c01387830342069477d80ab225631bc1418637005e00c477c86670d46192a0d2c37d00aa54748018e8f2b863bec266912b1ffe42dc67a41a180aa54749f2418b80ce1c04005805500c2056c05f808f00961bf4a8e8ea30316057c531418b86ce4f94198415b811e019c37e80272582498418d83610156317414f82b711ed02fe04780670e0a4142047c04b24b6019c382870100c2015410a906700160d941b1815f07323a8c8d68488809702fc02581a721e1012e047805500ce056c3808061239e002ca8e818b010e1e8c3ce82390e2614ec36d908500960a7c14c839f076a09e420988f10fce1cec48e88e90b16313a047c18b00c2056c04391cf2a3a1a9c03387010f3a1e8c11c87130a76015436d951d239e023a0c5c6b302b7021c033879d083e0154030808700ce1e743d18263017e002c11c815b0f661c344a785e7031608ac77d8c8f02e2362a0c5c0670f461ecc38685e7037e159c02a818b0462074c5fb8efa8317084c6fd90f0817f021c03387a30f3a08e403080552a3a4f9405f826302b6011c62e93c302f3029c77d415b853e0a64521838c817f547403380550f3a018404385670f464f9405f8203041203fc517862f047a13dc0c540bf80ce1c14380951d00aa4db404387a30f3a1ecc2b391cf00c21a9c01390ff017e056c9308653166626420adc2392786011c14f8299076a129c178872f104608f205fc7010f461e7411c87130a761b6c319808f8c16002c4788d7718c9021e02a807680c301540308087102e023c05f844305f902fe0ac81530cc102e60d98c72811f018447c881700ce0154129821106fa434c0e982f922960f140df88a305f9021e030821503660564030806704de056c02a925b08ca002c8be8087053e1d4c506861e80c3) (ReplayFast.packedGroup 6 0x2e4c4068adf00ee0a3c1e180a516ea1b6c3a88747148608cc59c82e10ec218fc5cb86a305ed031604c800b00ee41bc4068adf076610945c987e321720a0c079802723ba075c5c6851b01ea05bc06241d7801601dc83791dd1722203456f8249076610945c989b3136e04043f189a708c620e4269857682df203456f814117150316005807720de2e44005807720de10945c989b302025224111821f02de4b848408b8929561a2492f88e11162472424b92db08c2031449f405580ee18cc1bb86b50fee1fc4848822b046a09fc02a81d684ff33042d841118e2e1a4431986b50fe21fdc00583c1073e04445748bc325ee21ac48b81cd1751044634886330d6a1fc43fb800b07820e7c08881e71a1104461e08691084a18cc35a87f123a6002c3fb86a7073e044403a8bb71c79044634884250c661ad43fb87f10f860ed403d8b29022225eca1b940b086e4edc2a5836e84cb0c245c94225801621620f5c711289105fe10a817f148106a66e482d6828b17c476241119706008410a40e186a21cdc79d40c383660d940b2803127b5025e3d3867927a10216022809680cf06cc0704021821a109404c91d50042193201fc0c1018603d2011d1dd013220340028027004619b433a803f10921434295886f053900fe8ee8023101a113cab9843b0f3e477454d86750cda2034002802709fe14ac5888af0804747744068425000a1e943cf80230bba1b5411289470a1a06a43c24023a3ba02642128031004e1e942b68d6d00462e0c2f2883b2b1e0444846891b0ebd008e04c81130132116c21d879f23ba2a6c406800500621e943d38c47004657c42788e0705aa117c4b18d3c8047203421d91dd0f4e1cfc28640058f4a1e7c011800500ce10ec04c803f028a097404c85ff23a20214b06403f804600143368675004e2124033880d00c61e9c286852b02ca026421d803f028b289422d403f901a0264225803e80cf01e400240439a0a09fa01fc1eb05650016018803f04ca37ac0118df9028a1e9c00285e5286e4d2c22590ad1ce235946e88a032b7237bc6ed82c5287609aa002c7a7007e09946fe80231bf2172c0a287831bda010c6fa80670d7a133c7388375029a1cc428286ed223e15b448780050a1e3afa1bac5cb101a02640b28d6506662412021c265007e37b40a280230f4a1e9c02189150299010e6f58dfd12ea57c41ee84c31ce237943508043148909960a2899d00461e943d380df17064fc4406809904ca44d4af884fb0e6509963d380df101a4fc432c8b831afa0acc06f40679bfa37ac6f68df506b21af44b8403f8f4e05143d28023007e57c4018814d133a0acc033809909f6203405d811103d620ecac7891a83d71ccc6be406788761e7c27d8a9b101a1e9c0b28e070e5a401a01fc03104ca00fc285800b060900fe13287a7004625d43d28783066656e4a1b83dd00ce3e147be86e71eea1af401f860880cf1e9c01182652b7204dc2c0853b122a1414285837501ea3d6c0f58f1f11ca209c663806686eb031c0618a7914e653cc52e431f85661e62132c0bb028a1e9c0a68145006235b401187a70202203421d850d013216540888b65225e116ca1b8a032b722cec64c41458f4e1e7c7908077131a008e31987a70c6a0534125844f08b218d401387a7028a0534406819b02ca01dc8ea8b9f00460acc1328870828b17740ec8144860b54440b28e7085ab0594a88894f1ce10a8e11886610f720c7a13fc00b1a5109de15982a284cb005c7e38d04842705241848b448407531c621839f07662c541d7852f17c907de87e82572c7643fc10641f588fa3aba0b8c0451039024602180411b0901fe5258beb05022bdc124817502e22d0c03f8aa500162e0494c809124da2f7415082ab01d22f5c62881c306ea01843da827e8397512c55a407fa0de01fc03b41718502009c0b880f320de1f44a208cdd16122a1a0b8c17100162e020b8c09102e106060188bfc82e32bdc124828100c649b45fe82a105562f5c1f8911b110221cc1eb830d254a2aea048caa50c5e2f74074824d24da0aac5eb8a4b17d60a8414087fb012200c45fe83f102e22f4c0c0808d03961c8c1cb8bef24ea429c3e68f1128110246552862f17ba03a4126926d05562f5c5258beb05420a045a18c51038602440c0caf717a605d40468061072e21e47f6407f93a601fa0b8c39f101a2a942838bf5049e00c45fe850b011a0ea45e6828124da459c15082ab061a0c140fa8bd6827b1d643a481f6822f1f9c3f08c5280fb01049df807c81c3049c1af934e8153011c50740a780d2115c089406988ae2ae4010c04f210a029402780a901ba01e406d80a708aa01a401090850896038408b8299004e0df4869813d0a1a0a0c50a413d85ce0aec01887310e961d6c1de83cb1a6a0fd41098780822f0a6410281b309c6275a070cd252ba61432054c0ab15861c72053c0690042038405480a7119602b405580a9009e42145c194bf19fe01dc3e68c6d019e47648f68b5b1029038602780dd00f21154034908520a213fc2e385af01ba036c14c81e3004e0b9c17982f1050600bc3dd811923be08140b889fb11860dbc099826507a204f407040698042009c027908508aa112c8288b83214a0a642e385ad00d2045c06d86810412080c1c74117804a02ac8eb811680d301a401280a9015a029c89a82d5047a))) (q (ReplayFast.packedGroup 6 0x12402681128153012414a8279053e18cc305800b02560a040a7863511e204e438b89330e7203cc0ac8b2e807b02a4022803d1c1d02a68518ee6814333dc86d8a0880ab18e44774053aa220caa027c13d035a0154005804f00be04f4319802700ee2f240298401173a0ff44f181d3011a1ad422e87c320be4b2418d864700f631742f28abf06ed0156005804f15da2f0409e8633073e01dc5b78bc91332002c1cf863300ee2dbc5e493a101ea1f648d0805f1526093c5ce83fd13c6417c046830d06360ed45ca817318ba0ddc2aa827925e646c2029c00b17820e7ca41404f827a03441da800b00aa424413c804f02222e42027c05f001603441da813d00aa424413c828d050a0a0c03b82fd0c661ad43f887c3073e009c0508109027e0adc9d080f520ba417c1608361063620cc027842b13c632fc029404f809e2ca42f440a184f204f41da800b02222b7a02ac13d00ee18cc02f86b50fe21f0c1da839f0016058402a80a901410586118827905e20f9c249813f821204fc4d58b90827f44c45c383f1292104265168bc2815304f403b863300be1ad43f883b500160ddc03a805501522e5c97e8aee8153017c09e805506ee01d407d82350456039403b86330d6a1fc43e186a7076a002c09f80a929564bf4473881908060fc408480f5170e02ec9c740a98f8627ac1f6938f0152417a09fc05f027a01541cf9491068501561da800b1722015457440d1827a0e7c02f800b078e0a04b3a823501a205845e18b7f151e2ba437283fd259e22144348177061a0d740b7813f01e905de1ce8713043505be005816116fe2ba41e380d117864b3c44189111112206c442891907fa017c547813d2cea039414086a7073e05bc585905882c3017c353839f001605840bb891d123e23a444594ab26662b720bbc00b073e05849d080f5078e034402f813d2cea05dc0ca837d150214ec1fe90d6832b0f1c14080d1073e04f4b3a87e5045608c40728177041a02ec1be853b0cb60dda0bbc281001607ac2588713005601241bb41618fca0f1c068813d2cea0394140805f0d4e0e7c0058aef152a5244a55856f11ce20640b0816f8176042403a837682c3002c02f8a9515de08ac118820d026e497c38581eb00ea24ea09ec05f027a23c41e280f3077a053c0b983c316f604ac1cf80d1044a2724ae1413d80be05845bd813d01a208920b0c05f02560f041da80f303ce053e0058265150504f602f812b073e0ff48278251111223a40ca95c281e7002ca438aea81a30e7c02f8077001600c407a80f305f64a640d68b7b2b8604ac068860b0c6a22cc47840d1806203440cb81db0e3d04ae0058c6481e70a14013805f051a0a3c0798b290f6e0a040d6800b006203d45bd95c30a4204ac1cf800b078e063409e40f3851e002c02f803101ea0e7c03b8b6f16f603cc0c695c3025604f609e8c4f029d04f62a990d682570fec07a40f380be0a3c03b8b6f16f60a041428031078e03cc12c832081e71d1c17040d183420a62062c5e70e19017e8ee80d10016031401880f50202017c15940d1901a034400580c500620b5403b906f2172034404c824b23720a14062880d00163a8c079812b053e18b437e915518ad04ae03b906f01a20264406800b018a3a8c018824b053e058430f40f381a2203403b906f0016031475184bb0496187c0189223009a0dc416a40d180ee46e485c8285004e0314125809901a218d407981c1058503ce38086ff098a0b82068c0a51c76259a062c12b01a2031403b90b9050609e4837800b01da026409e80a50db64774079816f0e2e4bdc3f3930a82df002c07a8bc927422f02079c0f3101a009c28d850c827b0264089939900ee41bc068800b025603b48dc824b02c2327c62b40d181a204ae8ee80c500ee42e4141827901e6092c01382b302560264406800b15de25b457485510a3627ac2ba8fd8825720340058aef12da2ba42a8842515d609442c788e312221d9457088e510da233457281f902ee1c6c0ef877f0705043e3ac83810e923162068c07721720a0c079906f004e0344119810f04aa27f404c851a821f0264068880d188e01dc01380f3237242e414180d1101a304c087825d04660f0c142824b0256005c14f83c30c325612095c80d18260f0c03b816300a20a7c3158575027a2492087c23b0b06171408740d1856603140b9807720de092c04c939923ba002c35280f5028210942ba8eab222218d43f68ea9079e1a8c29c40c580ee41bc406800b02de03148ee9048818b01dc837800b018a2e540b7880d15be36fc12582cd0016034407a809900ee41bc0628b9502de203456f839f049246e41508027172e1564095813707ee2e1c1c0829e8257002c03b906f0132203456f80c5172a05bc6df839f217246e414f861906e103462c4809900ee41bc005816f0812203456f8249084a2e4c85c8283237203cc013803104aa146c9958b97100a034409581312376197c2aa8b8f0cae14c444f8b8682df0264005807720de03145ca880d237242e414280f3049605bc0eb8031059a0c120ebc02700ee41bc85c91b9050a002c0628b9503ae2dd4519800b00ee41bc0eb8b75172e009c85c80f3050647745c893a101ea4cac06582e483af002c03b906f217203cc8dc8285018a2e540b7833303ae08cc73841d780ee41bc005880d136a2b7a0b7c00b084a) (q (ReplayFast.packedGroup 6 0x54e09d8143177e0ccca504105978e050c5df81050aca2eec3b38bab02c62bac29d815317021bac64541538276058c5758249178e1f840828bab073e2e4c03b83c3178a1c5c3df86e3039a16c409b844d122e05ec03a886b25ee439413c830d05320dbc82f900a820b054c07a8b930276058c57581730a762f1c1cf84310fc2535c4428827020a2e041e185b1178904160fe8105137504ee09d8aeb02c7050c2838bbe8277050c5df8b93074e063409d80f5175605047388019286a058c092850509f63cf45d98c49178e0686659962328d104ee0a18bbf172604ec5c08e1502862efc0188bc70a0e2bac967888504921f841d2413b97260ccc0be8bc517561c5c0a18bbf0a0e2bac1d3824900622f1c3df86e3039a04ec9f4891d122e0fc4468886b06fe0c4a0bec14328f5054e02f8a90828705f428581531756153c0be814300ee2bac1d384471725050e1cf814282fb2f140a983b3075e0ea45758b811726056604d81bb103d054e0a181530aae03d20a9c0310aaa2f1a0a1c58921ae05ec0ac8b81027a050c5c982811189050e2c490d7235e239448c8159027a05ec1e4886d119a09440be8aeb0a162f1424686db03422ecc0a98bab02862f1c3ba800483434a544cd812106fd05f62c490d7235e2394413813d10da05ec03b802714d625dc03a8bc507020a7413c8d9282b3435c0ac943882f730545cd803107e22f1a0a9c5890ff2054c5c08159a1ae00c41fc4153978a140457591af21ae2394018882710da246407a8c1529322e4c58e813715fd00163d580050f5903e635081a106a206b2065c07120ed01ee2b094d70806482a039c28f0c5a303a032c3fd01f100ae032820b040a01c402680730a1a01ec03883c700e2165c3e28281005501ee038807b23b21c7203dc07300ca01c4286820b040a165c026802702ae1f1c1144073804e1d5c03980cb146e0292039c07100ca06ac3ab875d00f601341e1820513ae1414271804d00e24cfc03485e9119e009c10581b900e6054c3cb81fb041e439a067c06908b501ee0388065009a08b406e8435077228e2032c20b03fe081403d806513cd01ee02689590062030c03d8027041607fc102807109f613fc45a8159129608dc34084ef015601a4067415983120f1a067d4bf0d4a439c164407b81aa08140ff802712fa08dc034807100f613fc1738159019e1cb44a583c682b308140ff802712fa08dc02681290cc1033e10281ff004e25f411b80cf009a3b8c27c82f1248d054e43190dc80e306cc03840f987e22f5a038c071034605ea038c50102fa068c0a98159004e01c407c918482fb06c411d829c81f303e40be423f8b7617ec324423b8346113c0bdc02702f61f4a119c2df0e1108a6017828312c1088e0b281491cfa0fe454083ff14e1086639b8f0481e7017c079420787861b5a032c22900c9045e3f5811683f3002c11f41e7806e1d120d3c045034d077e1248af483b7179c3a041d78cda0a2a0e9c5051345048eb138218821b177c2454065846a1812024c6751455006e00d80790219006e02481b108b201e44ed801a809306c40b2401b836201240e9829700ca1144013802f02464cfc018802703065204154801b0d2213e416841d3a69601ea0d6c33b06a639020d0cea11ee60ce435040c7807e2a4c0638a7c833f1bec38188dc832f0dc40689584832b38ac77e87d505ba40d20bbc101029905be6448b23075e2bea0b0c099140905561a783491cf9043600f863300ee006401381550cc227a407b8129021a2a9c8fa87c50fea2da2086c10d2251055600f863300ee055489486b50fe200820aac027003e01dc17e82ff050605543198aa702c2317465f825f0475058603b82ff051a007c319934d13c605842d785e3200d058603b82fd003e06b4af94155878232b489480b3033d007e33e80190062007c0b4803101b20a0406f801f133a51cc5bd800b01ea0094092913907f6519c77d911322a20594ae194370aba32343d3836b078a1d3a06cc0770032258409386b8803f00c400c8077003e454c06c89c10502444c77d815500164544a1b807b2b0a1c043d3837a803f01dc00c86470cf62674ad185e50e0a4d3403d838d003e0f7a0aac0770032009c0aa83c113d2454c4b08647050632b4059820682bb322457b83af163d04fe1d08670827324ac9b1847e8223522c4b241098be60d8a00cc01901a301341778019009a2652054c0c30149006603b800b009204dc054839f00be06cc00c928b006203445be8a210ec204240798a5f15ba2b8c577924f049a1bac1fe865519c9042603b83bd02220424ac58224822301dcac58b7a82131f8400583fd25a23562068c60b0c661d7447880f316f624bc1124019815206cc02f839f0016006400a8013026e0ed465f83c301ea0344305863311e203cc0a787e72722425458e40d181520f0c0098019002a32fc0d9839f00ee002c024829904f2034435a81090fe21fdc53440d181520f0c1da805f11e203440a74109801603d41e183b5073e01dc35a87f10fee1004660811127422e5a068c00b003200540098137195a32fc0798b2f13e902a6024804d022602a4024829f052a09e43198281029e18cc30585070c6a03cc47887e7126502a606880a900920a7c31980d1052a0a040a7812b2b8609e4305800b0c6a23c409c89330dd203cc0ae8b7a81a3) (ReplayFast.packedGroup 6 0xacc55e802116be09040ba808901ca0126605817300920182049c02116be0f0c5f28165168a024a088cc450042557205fc7e705662af40108b5f04824b1ca6b840f17ca045462240218222008458a80bf0a16310a05fc2b3157a008458a8507187a093c05f853b0fbe46c4476888b0f065a6c0cb8be480430acc55e817d187a473c622802117ca04dc62184fb2a6a30da09bc17d01d100860be8c3d239e0acc0c195c30566473c62287e1157a091c010955905ce307c15083f10ed2103c4428881104e21cc1ed9127043e30ec66681372c7505f60be8be50062065e1598183027600840189559188a0c2c60f40bf8a0e30f40388197187614fc0cf90d7073e02fa0cfc031188a0ff447c8be4832f01c412981d5042106169138c3c82fb46d4088417582ca2d147384115884e1532088c031188901ee060807a81cb0394018811081cb039460f411196be0ed4088852f162904460058bab076a0fbc0f1818d0222065c440870110e6310c0dc82e70542449c5658c3b07a630f2088cb15004e077c62181150772002c0be82cd0c460442074c505187903969788315004e0ed40c28367003227e2024c21d04422af40748c3324ba307c94c827922260a840ba8b5f05061a6c58c81fd01ca0dcc01383ef00920e7c1018a55033e32b41b68207061a140c6229311186e55c443b4049804e2b5c88d9451188a310c02482cc82eb00840188c450fc20fc456b840e819722144368889157a093404480cb1816068c0308175149630da0d1c0e90c5e30ca065c88510da539c97b40898386071460f8c3b129258ac57c8c0a80f3009c1cf83b318864d34936884b055e2572010c027004201e458a83b318861c8c0dc82f480f30e7c01380210196094c0388f2f19760c5c04440218346142c52a4009801206e403c81fb006200842f28027276e5204af982e3105a2784146823104560afc1064021804206e403c809b057e07ec018825300e2141c7d5402183fe06e403c869103f600c421283c72cea0a0411580f7147a00843a6919883ff487c03c41fb837207ea0fec285253107ee0fd80090bca19fcaf9807903fa562c940802112f615d42a293d3001620520fec00903f601e42f2868a83f701e40e6c7f100ee47d203cc1cd004601e409e41d98c3601c44e341d39c6628d46ea41cd839a179400441cd804606e433e87f3215a07343d3859704563bea0e6c5050299072e10a839483831dc43b7895d0381014e0f58052812f18cc0118079035e18cc0e586250046009c03c809708aa008c01380790cfa2b1c322847e8397008c03c80770c6618d4011807916d61e8467041b9804601e20d9c2e9138100ee6f4803b1ee106b61fd81ca8357128cb1641a394ca20345558bcb144e0c24a6341a1acaa4fcc9908e8c82f7050c33340f1a81a048c2b5407d81860024013800b037e12cc078822f181e4d540c690ed10c24464791833f00f903c638686cb0e1600c4061800901e200242838213223105ae8ee8635051e0a4c052880d0c5a2aca0b4d275127249b20b1cbbd24d9056e3a9850c82b3035c151823c82a7177cb1287b703a5050e351813b801600ba039c5d52099008e011809900e60a7a082c00b05a901ce04c80a50876041403984250f4e16441254073884a19f421293b100e6009c33b899680e71094744402388aa008c217813b004e109401181430eaa3a040ad880d078e10ec8b587a7006202645cf80730cda191459d80a705a5050e42e8022820b28941914023820a050c0a98023064e47540ac816300622e0c21d880d02ca2cec50187750da638d44c782d508be1a1a0b1c4250286475486c815300462e0c1694159884a050c0a98023020a1e843cd859104c5054e76781438496050c2ee84252a61050e125809923aa27bc06680d300460c9c33681d9004e04142ee880d084a2ed42fc88f30f7a1b2c2e0816b15e22d6c7ce4105820a04ee0cd824a820b109433e880d084a475406980d50a82561206cc127269e01c40b4406d87561132017c02f17020364036810507f20eec0e58aea820b036403683bb15d600bc5c0817d178a00c45e385bd175501b606c807702862efc02f8a91049a49d43e58713251e00bc5c0817d178a0ebc4b98bc7239e0fe410d86db000900be06c81591756050c5df80d9076a05f45e2802715d60ecc08280f51e7a05045e38e711826436c00c943500da00bc5d28713024a06845d9410582fa2f1406c83b3049200c45e386e3020a25345cd817b0ed2156c693410582fa2f140188bc70dc603641da83b3049201dc3e587610f86156c693817b293243445d984dd177503660a18bbf027604148e780d9078a0f0c5758b8107f2072a06cc143177e04148e780f504861fcc09d839f17262f143f381530eea058c1e08aeb02e62eac5a681410a2e27d436d8825105209e43d5886b123a036457f4163820a054c3ba8143177e473c5c083f902c5054e5e28143177e04148e780f5048604ec1cf8b93182a2e6c0a9945117022214440830f10da21ccabb83d504f225120b1c07702862efc08287f304721c4c0a98b81239e03d4121813b073e14845e28bab0dd24fa20a9c13b17260f0c1e084fd178904160a18bbf02c6095c09d815317020f0457583c3178a04145c981a302f616c20d1d12d00564a5a0b1cb930276054c5c083c115d60f0c5e284310b61)))) (q (q (ReplayFast.packedGroup 6 0x3e849ed90428143112ca1b84571b6211540348a530d55027635882ef0285025e41f859d1351003e31d800e810f36c46798d9a8083025c227800780821e447fa8041001606e47fb809d1dce021c1468f1d0be6470447d89012106211c0038dba810f01040508faf1dce0aac7fa81b9266a02747fb85c90016367c14c8787006e079c13c883f081a200430a839f0b3a17bc2f6864b0f1201941f8808707822c1c6438c00814301040dc82e6813b52f404bcee71fc201040dc8ff70baa025c7c4809d051a0a4c78e8ff5266a3cda04ecfe11b3e116c0f3828f107a1c6478e409788123eba020c041012e032c7fb8009053e026400d40419dce025c0658ff700123e2404e8e87069e010405080e50e6207447fa8f3b1fc103960058ff700122e8c7c440a1812e032c7fb80092431027e02f8b7a812f0274773828f1f120a446cf80970c6609a403b805f0502113c96280e5013e00b450f871f059e043c1b88af0812f079c36885d51ff2025c7fb409f80ee0bf407b8f3901ca02741488d9f089e3f8402e841500be3b9c01b828f1f1218cc41e8843120e00b47fc80f3014200648a981190252027c7f88e0f2c0a3ebcb0e8ff281cb063404e82911b3e113c7f0805d051e3e24773802d262e3fe2057c2b5195a00b41b8409d80ee002c78e80e51dce0bec17f822b046a03ec057809d001200b4149910d1b3e016c01b8d6f0bee113c7f0409d804e3b9c78e8f89052a114c7f082d9109a420c432883d03f23a1c00c809d12be3d7c1888ff081cb032c7fb8009052d032e32a8ff50d62050a007c2c5001d02fe22a80be8193410481984d31d3902fe22b80b580120a7a051c87f201d02760938a13137a2f8204ac027073242cc15890a68123366c6bd8db1046635aa044c38905dd01f64a1827c80f31754654406180120bba01dc0911c8d00b622792c500c200b43a985df007603c401880790076018421b8455012a00b403c803b0112018421b845521e2037c2ef875301e21e743d186d508b2009c227828f00fa075c563408980c200b42ef875301e201e421b845521e200c493f80de8077018401687530bbe00ec9b3851f00f700c42b6403b80f2018435b8437007600c403d82e701bd01ee03c8061086e00ec35b802705d601ec03b810c80f7018403c843705d61e8c319853b005a1d4c36d860b0c921c4c0958b3511e100ee22a80790d6e018421b8459089e1d4c2ef8c7b27a63cc4879847121be00ec04e910500f640d480a812114a624fa03dd10521f601ec7078fe11e723fc402e82cb0242215203dd10521f6121c6ef8e2b1c3618ec090805d1006214c153406180f211543a985df00c218cc0c1813900ae4f4c025406180f2115404b892b089e4b140d290f300622c0c06f404ba1e60692016c44f08aa1d4c2ef8097005a24ac025806100f64d9c38393d30d92438c29a8227046257bc2cb407b812e00b431280270bbe1fcc3db87ae80c3025c87f90f307a64f4a025c02d08aa025c0d2402d8c4a025c319850709f601e40138459089e11543a985df0db6182c2c9807b073e0a3c06180b501120b9c99190ed258a01f48238333076a293c160802d158e1a0c155804b213605640b680c921da002c43088c322323c8c5d381070206018448e873d01fa0c241f88c2880c322dc030811b0022028c0e481c7092a306a025c6db198615cc1a38a7516ae048c081873d223206f448b818f009502d68788dc9036501ee2c9844f258a025c22a800b00f643c438f8cb105d62c9c3b6407b889e4b1404b84fb00f2009c22a8753011201ec62b833121e6024e140823e8113037c03b8031201501ee31280970a0e11643a985df00f61ecc0b4815280f71a540b18af1158e05441734079a3ba1164089844f258a01e43128023101a040422c844f08aa1d4c2ef807b0112056c04990f301e200c427280270d1e1b2c1604093901a16ec2df81bf27a61edc0cd87a304721cb44c987848113177c3a98455089e1164011862500f21094406810100f602240d288df21e643fc2df8093016a3fcc13b880d0aba153c9e9803115a902d60118459017602d474d84831d3d02ee8358db0816b008c08080011022202c44b883f016a174c25481b4816b40ec26b85f51e05022604481a511be43cc87f85bf01262e640508483179e36c2050cd9f03263a1a049c80d0a1a013407780a08113203404490ed01e2064c01891190ada009c86d804d2af6285a044c0bb101a109435b90f321fe02d46ee93d30ace28044338a65225e2b443f4814105f2070c96d407b9b32315c7c98fa121e601740df83332aaa3b3203cc16b004e113c14792c523aa189401184550bbe01e42dd89ae80f30b048798ac70d961b24a0581a480931adc0d240219962438c8234005827600840028b1514aa0eb403c8be4804300142858202800b008462180bf111223a40c285070009008628580058092310c049804918860084013817500f61fbc38081c1000901ee0248c43022203a2024cb1500f630dc0108b5f0566170c3f380bf17ca2214444886d12320124a86860b019501ee1598abd00422d7c1208501162a13fc62180bf110a21b40728783022a022403d411580422bcc3858165168a3a82072c4ff188602fc442886d1112140458a802116be31140728049035a2f92024c2b3157a00845af824101120ed402440e5962a) (q (ReplayFast.packedGroup 6 0x4e8c6b5828d0522006c05d403583a2113c01a40378086474a007c00f1baa00dc01c8731005a0a7c00dc00b005a38bc008809908a2386c37b80831c621a7400d81b90736072a007c037007222e422c8037007237cc71988b90c6600446ea85db084600f41d882751086241c3988113001e38c40dc915b0dbe0e6c054400f8caa003a01cc009007238cc007ce311c061e340088423007a375485f84791c42176c1ab8843120e0c947158845104220f442f802705de24ac03b8f611bd204740078dc71bbe006409480b7045100e60168034806f002c02880371baa00440168e2f0b9a108c01e8273107e2004713803880a300dc22c803700a20044211803d1baa0024717828d266e3764085810880a338bc01b8df31baa0044719835122be00e62288e1a806f35ac01b8df30326371c14f8dd51be600442ed802d1c660d443688843120e01443ac8749007237a44e68e330022108c71589ad1a7d00e60168e33002200e435f85190f0618cc7bc8e030f1a38c2028cdf31baa00b47198351011a0da40168e331be637543688843120e0d4404680510c66015415e814c80ab00b47198df31baa1b44421890706a2023402886330022176c0428e2b22ea386c0bb92ae80a3380c6f98dd506a2004471893370f1a021437884791c56135471096510a3e38b201bcdd5002235ac01c8035005a1d74719803728fe00247188dd5011a0d7c70193371bd21e340c84037806a00b47198dd5002225e46e34035813a38ba008c011006a46ac70740359c1e371c008802d267a38bc6b58dd501aa386c02e80d28023375470784551c1e38bc0088035066612dc02880d8806b38bc0088e0f019a019a008ce3301c238ac35e84190bb2383c6f481d3024200d46e38055286e380c99b8457089638c413883071ad6386c41e8735006e0174acc826b0d0a1ff490292a30022091c34f9347038e0f34073880881c338cc2ec8e0f0946038471780e3006a371c2259437266e115c70d8e3104e235ac2f8883d108a20fc01b959900ce1ff440788010872329c6f440e38666076425b40679c5e383c01a8dc7286e019c99b88b90a8d038622a8e0e806b383c01a88eb107e20042e7860b01aa386c05d93c10012042a06ac44b1c1d034e30580d31be60276004809d1c61034e2e7914c819b17c41c540a9884638b426a887512561e0c053c0430cf900d601a84571ad5010e0538425003602a4053845703721094004807723ee026c21b92810fe215d41378042817737cc70d8e2f1baa038471940a9814e06e42128a31014e06e4212801b02fd029e05f863308b6113c22880b4808b01042688fc8800f142c053800b000e1cc405d81b90152405481f80451e0502a60dc845b0132002c24180cd0d4616640028901108e1d8c4309427036a0f9417380a9023e4272066cf01207210cc7f393bb07ca02a417384d1023e40ca05dc45b014e026400580070e6200bc05d949f0ec620fc40080cd090e050c0bd89411c5d033680a8e27207d02ee03b845b014e0264013800b000e1cc400d80a901763bcc7808e2711fe22546b685090c863c1205dc07708b6029c04c80270016001c4d8867d1ada00c432180df1cea4b14af040a99d3a39247498045808a0512053c7f5235102863a387510bce0a243d98b052b0e0b02039c5d900e5023e24d831909c501e64988e7c80470b6c3c68078800302640008d87011e475400080cd01a60aec0508023210a0102011c0010132023c01190eb0176047c17340a18132008c6d98069008202ec4d8812f1af5023e04c800123aa035415d8dab011e0284052c069008102866d9880d099e26c45f88d7b06665484335408f813200046d591d500020264034802d00823ae426880e51af5000600080a5005a475404780a7008200e406680d501a6008c40680a11e063c1432f81b502ca04bc199956d0882316c30440a18046029c8868099014a02848cd804123aa040415d93bb255e1b04094844f201e133c80b40018132029405080a70082008c08082bb0152443422780e90002064c72492af1d250006080800118f220447248f05112e168a054c02d014b029c04c841b053e030c052408f814e023c8ea80e5005a034c40680d5286a18d404c80a9019a109415d80e3052a127c500828714260da2072c4bb01530264054408f814e023c052d1d501320294050875708b627bc5cf80cd01a6203414c86e101ca0d8409a91dd0e65039605080a50eae25a2047c099011e0256016829e811f02645cf80a723aa03540698023101a1094047863501d605d40028ac91d4e1c8c2f48094811f07440728023014e44348ea809901d20334069880d084a057404793cc81d301040808f931a0a5272072c023014e4434020803923aa03340698099101a10940808001163e204444b84291a0a0574580808f852a0db4143808f11ad032e46c8e7c814300b40524097ab0a0592043c0970c95015602091ab0082028402a878d08aa4104225901708ae50dc0438f0505b6197c342405580aa0284225845708aa50dc6cd8fcd1f76172420a85f123563f4476d806904c200dc8e68f3b266e20f436e83790d090156050844b08aa1e0c028833303b203641fe8fcd1f763f247a985c9082a17c436282670196179c385842d0e6201547df40cb80a20d32050d4370f0601447e780a1066603647b883350682) (ReplayFast.packedGroup 6 0xbe01b802e81e700dc079414f806e053a09fc037027d05fe01b817e82cf00dc0b34117806e045a03fc03700fd05ee01b817a813f00dc04f41a7806e2f4a084c037021103f601b80fc834700dc5644123806e048a090c0370241067e01b8b54832f00dc6284191806e2d0a0c7c03717ad036601b80d8831700dc57b4185806e2ff20c0c037164105ce01b8c4a82e300dc60c40b1816205ae0f48efa82d30b7413085f10b9211b43429397107904f601b813c82af00dc07a802f130605d2081cbf100810396184810e81bb00dc07283091855025e02087330069006618480e08007007c06e8037089e1154878802d2ca6040c00c82ef015e01dc31a8165012e000c09e41038032002c01882ef00ee372431a81eb02ae454a06ec455003e113c06e81531b92069206ec019003e11540a981a5015a0b9c06e40ef806e09e430580f30276048c3f582811266053a074c33d1ee50136023818e805300ac026818e801b1f6c38a82a5001a00a4aec88c90d3e40b2073c70b29e20e8a027c0ad1d850006057804f0012078c077816908060fbc0c2810301ce1aec3ba80eb0fce0ed407580ef01d200045a686db10f5013e03b8309005e2ffcac5804e82d305a401781cd02d200bc07a855d02d60e7c0b894a9105e220c2078ce7196d05c607a839f007e3cf4081416981ea05042ae839f1055056e018812d0fde007c2828caa825b00b40968757053d04b699e802d08a2001a084c8c70211010e02193b0824f010c0c540f3815e03ca092c02b025903ee021817281ef0c8475d404f815e013a059c0092ab100363ed800c815f02bc00491d3015e04f41e083bb294102be90c863300ee03dc77d881f05fe0a0c01680b3015e03ec1b8862081f70db407c809e815f03dc3198efb00ee0bfc14180b3005a02bc501809e81670064038896b01660494093815b03c103de31980fb01ee026c4f981bb005a00645098ebb013d03c6122824101e105662f181b90086056471b401f8372010c005802f0612002c0dc818101de05c40b480f50282010c004801f1cfa102473841818372026c00481810c4a0a1414e4181808626740218009071a25bc00f89f2814f06e405341718372010c090414d808605320b4c031014d04e609c83ad0321057e01a8040829340cc351903480af3c0410c8ecc803b01940c08c508007007449585932ca6067c0d1823921e2015c00186b722564b1451f8315063a41b2001c92b0b2a068c65890f1000656d416b8f8702e20102001c35f05ae0f8c5938b2508de08040af815702d2000c0a440579256164c0d1823900ae0bb449585950b2643c40f486b70a4e426c86d8e23093213c44c34057834624ac87881970c9e1cac17586b722aa015c2f4401d9256164c0d1823921e2005400e8025016202dc609911d09ea0e4c18041a3925643c429280b1016e0bb477d419f925643c40cb819f0f961f343b9852507b2304c8e7961e833f594c199892b21e2065c409887b0e422744b0f871f05ae01045f88171a1e224ac26d833702e2065e28f93ef282e16ec2778c771a4637ec88e896b182505c6267800f090e40d2043c087221101f687190ff0b6a16b40df8b0502b201f20b6c16d02e23b441a58edc82e30d541a78f7e82db39340aa8e70811f0bc446e404980921c0404783c10a19023e8e7816d01be00b4047416d81be00240b640498062012201dc171034e00ea024c00901be012417341459ee240d47818f452b263f3a024c0df032e1bf438287a900921e743d182af0289012606f819726da0122047c08f053101260048049011e4a620cbc197001200c4aac80de832f14040cb935483370cf4731419780620474a158188814312840884001800207ba013c02701410276000809c8327009c78b41918002273a044c0010111063e0008a2880fb009c03e40af804e02ba0c5c001035d061600082228307009c563401f8002007a0a7c001029d031e00080c682ff0004112417d800257aa096c001025905ee000818a82ef009c2d4417580023d6a0b9c001082105b60008a6e82d700046614169804e32fa0b1c02711ed0576013861682b7009c4fc4159804e13120a9c0010b4105460008c04829b00040a64149804e29da07ec00101f9051601387288273000453041378002052209ac001278504be013897c8257000420e4129804e256a093c02703b9048e00088f082430004ae1411f80024dda08ec0012791046e01387ba822b009c10b40dd8002037206dc00101b5037e00080de8227000454e411180022a62087c001155104360008a968217000454f410980022a8a083c0011511040e0008a948203000454040f180022a3a077c00114bd03ae0008a9281d3000454140e780022a12072c001156d038e0008a6c81c3000456040d980022a9206ac0011519034e0008a8a819b000453840bf80022ac205dc001158902a60008aa0813b0f947e2409980861502042c93d00e2463a041c0bf05dd019e2e785c91dc1017e2af94a880ab31f41b8405189e217aa01cc33709b6594a000c00100bd00ce01980691ba500ce225845508ae02fc6c18fcd1dae00cc770401b83c6006c6da4035aa76133c26d8e9880370ccc3854011a17e008c42185a50f15003e00780350022108c31a8006801f00446ea85db084600f4007800b006a386c139883d108a420c40782d91bb2))) (q (ReplayFast.packedGroup 6 0xf4236816905ba20f425580bd033900fe20a800f032a40d46d590370dbe05a200ac069001e00048e7850702ca001c6b184550896008c00d8783235a005424780c901460794039841500ba00f4240846d02d20b7441e8845107e06743fe880f100202f42558438807b3a7c8218693206900568d68015003614140198069001e00048e7850702ca06fc06284730d9a3d9c392808902f900ce00087f30ac6105c2cb85150bce076c1138192805700ac01040238036008c8e7800f05de0c7a011d1cf000204746e080df057601a4282801b00460f4c0df8eef00fa0084430802b806e0d5488c4023a39e0004034811d1b82037c15d801b0fe6105c44387ab13a213ec3b8965d0fae03dc871803710c1006e00080090a0e473c0dc85050209000600f80230036000403d91cf0056037c005802f01ea43c48d5802d001e52bc0f693aa800321ec3b787750ee21f2c28391cf0056037c00d87f3006601541da803d05ae00bc07a80010612041a01ec2b9098e304c1b7403382c6525c878808102b900ae8e7802b007a0224019403d8fe61eac3b8801b03d219a2019c7f300561eac01191cf21e204740198507013900ce1b78371076a460a015c023003601ec0158032806f010488c95a704d900ce016800708b613ec24e80368057473c044402380361fcc2cb822b00461ec43d7925b0e0a33f434b8eb5034a41441df40238fe6165c1158efb239e037c00d833303d2001c3d8802d001e00fc878844b0dde1524355401b87a63e7c07d832e8023527c9dd9334800f00441df809b0022114422b8459003e002c01190f100ee001c0798dc9258a4d3417d82fd01da006a011c00b21e201dc0038dc9258a0bec17e894f00370a34427401188a2115c22c803d0082006c15d801100460a343b182e7107a20fc8418801264610cc0198d3323820b6480a4023807a0134011820902a6115c01e801b0022010415d93bb011605dc9e782e70056292435b402b8082446417884d1026209b2011c457007a006c0d284511b920b9a00dc047278a04d40bc401180860044016845100d2001c045809b1e022554020803d1e0621840a18023036a0584094802b00c6392408c8f3f0035010e034804108a200440168f011de60024146949f0e4e3aca011c423008500460118459002201440208b83293d0146028802308b2004402b8009293d01460118e491e0a136c22c8f010022527cace80091406096a021c861025606d2011c01f014a008c0da8f02804706c404e4011814a3c1422c8f010b96392426d85a3112622444838801008600440048ecc8023392478285a31122200422c8f010b963c0c008878d06b201644b84011802204ec15d89b11db500467508e9f0846446419b84832b3a392474d89ff1cfa008c008863726e200d2021c353246a1cdc308402b8a3e02b49b893790ca20b9c9e240198a0a00c400c817f0a0e03f402180d100ce00ac028816f010a1ba41f08f7301ba0c3c1f5806d0e2a01bc1848171031205ca037c0bf031202ea036c21b27d20924071402b80da00ac030406d83720ab448440678062030c016829b0e15010e018806700861c2a033c03101fa141c033805106de58eca89806c80cf00640338b2c80db00c400c817f006a0104035c0690105006600c8004808700c40bf825700d6035c021800905ce0ed41cf963b01fe0ccc79786db005a01bc018829900ea05fc0348eed2c7603fc08b80fd0016078c823803310c2242c27d840b0342046441f88010122052c0368de118210246a57948503e901be03480d704ae0a0c178828d02361472021c03106e20d9c0168043052e17f4173406b80620bbc030809906e1019e033830901c6051c07040678302051c002405181ca061201ec1b9024d00de012879d0f461e9c2ff8449089601ac03790f1047a047a019cc611e550096018802d004a4db40b0845b005a1e9c03d802526da3bb40968033037e43cc056812b0a3e149c01b842109320a2401880df09e214340c688cb057600f402082c727763c246948efd0696458a01ec0410ef63cfc0aa8409162d0096016807b025a00cc0df87a3006200dc3ce87a70db60094238814500ee0a243d981150bce00f4389853b266e003c017817d018e055c3f188e5087e24647e0873b073e415c1c89452807b14ec6e481a91b7203d4007815101e205f4063815711ca238c22d8827105e01d40cc83f301362b82012c025016e4fd4595942b05d6003c19f817c80671e8c018879d0f4e1c1437e803301be00f436a915505cd00f63d1807b006200cc0b0811f015a4db43ce845b0bfe10840c1828908d20142019c12d0f4e1e8c3ce803700f6147c01887050dfa00f4199814501620b5c01780f501e2144c007831f018e05d40c381ad0306295c0b580f5001e0c7c09680c7005a00bc3f187a70a761b6c211933d09be02440f6814118be00cc7e68067088906b63f187a30a761b6c32487130e72121c26f804103da050499e80331f7609ac6cd4187889605ae2438040828b1e9c177403da57a00f417680b18d6e4b142ff9154807b46ac51f82d7001e010401e802d1dda121c0a2407b80f600de2b180b1006d03fe0f48186816302c42b181e90f4e0baa058c56303d2473c3d382e701bd00de058846f01fe05aa00ec0370039001601b8004828700dc0a1413b806e04ea032c03700c9) (q (ReplayFast.packedGroup 6 0x2182014c33316f9009e692800e804b0ccc53f402396e2003a010c3331371007e004949e80370ed400740138df6003a006c361001d002e77f8009800600240038013012a00c2004c003001a0f0c010802d00220efc02493d3001a002400580070532004417383bf003e0ccc8ad801b07820f0c22d800105e21ccc011850d008a012c279823c80430034009836e803f010400dc00300d21154003829904f2002c00683b507860e7c009836f00c21b6c01787eb01e6048c9cf814e801b001c00d829f005a003c00983b719ae003200dc00f0026007c00d802d1ce5006e009863f1f9a030c00d401f8012003c0128037024a002c0078013000e335400f8021007600a43b18027107e1a8c40080870b321e0c398870a806f00240b380030052050c013402580d20092014c33d1f21009e0098f5906aa39a2012c009001e004c03080250186006c0a18f59068a3f72012c0070c160184004800f002633540a18077015e073c0138bf28043004c0038d9b06aa0cf46ba401b80260d5c0744013802601a40098455000e0a7c00482ef0021004e01080090036004c01680070f0e4d64aac8757015e453a009c0250042002400d828f00064434007800b000e00ec72582731b3639f441e835b21063c6c02d827b06e6004c01440258036002c003878700060092010c0170036002c00180208037006c00883330016006c004803d051e0d7c1da955926ca0cc401b401b803600f60008007053e0d841e1835f0782002c04b93bb008100960078013004900e60998cf51a064d92014c00b005a00969dd832c802f00b400b401b805a006a010c007001e05546cc8e7106aa3dd47e6801d1636051c26884d702b218347be816d1f0607c47bb401f803e0d54301401f833639f200dc00306e100661e1800e802f000c00e4013801e34d48678024801b39c4001c00d000e000c000813d053d0046000813c801b00340038003053d003600f802905dd000600081b900220bba000c001001600bc008850509f6141c00380a701e601dc00b8013271a006432f8a53020e034c075800d080a035200bc001014e004428284fb08aa113c49590f1258a388c2c995e501260bea009c02f000203d400d934d0fd6048c0bf8121007203ca008c03f002201a428284fb000e000400580b500421c2c01e8043008e005c9de8013008b0114026802f0556067a022c0451cf90136a57933509a20522009c00700d200fc22d85050002008463184fb008e004c224849d0e16010cb1d804e808f000401f84fb004214143858069007a001c02180ab01b658ec027851d0531010e003806908b60d940e84021807e0084003806908b602d401481d0804313ec0088069004100fe008806909f600b4001802193fe057c1c3800e802301a4282800100160044016844f00060534962812105ce00fc15582af2c7607dc01088611846040a01fc2e705560abc5a890f3208d00460028069000e002c05a8010807b001c0168c6314f500e60a786e316990036371800c806b001c01982950c6a03ba019c007053d00c61b680f9001d00ae1b7800e804b34bc72580788047445c22d401d94060dc4007401b8e16014a007c0250056008c00d800f000206140c88403003a222441880c100be001200ec00f00020614011819108061f84015818d003609340ef840f011a00740d1402b801e0094283818a804b0c2400d4023801e006400d8309004a1f8400d824d001e141c015808d034e103c4418911060600bc011818f0b720012015c505001d00960078019013e0fc400d80230612063a011c00f0a0a006c184800f0a0e02340d380010e160014a7880b31f4500761de807e8037003c282809f001e0364000810f0372039c089400f8036003c0894015800e0a72007c0150016003c1848100801f007caac800f00620074046810900360284087401d8036056c087801d02120054128858f11c6244400f82e7055604441f887dc801f003c00a8309019900762a78108801f042412280150aa6163c476888b003e0074007904e803b008c046802502b60072012c0150612008c046802502b6043a012c109048a00542a9858f11c624443c184030fba0444011808d0c520434281810f0212091400a85530b1e238446988e5119a078c0859115133606ac054401d802a0c240f18165073e04dc09c801d0195008e0848245002a154c2c788ed1116007c011800f28a1008e398839f00362f7c52d401b86120052007c309013e003c1f78110802b002c01780d90212007c3f68015030a00c40c8800f032e0ca40c74015801600bc00f801b0322005400780648037006c06c8109274247a41cf813f031e00760bd926c802b006c00a818b021201c4129855521ae0e7c09f809b2b8d006e00a850b03150056084800b005e007c00d80152905006e0c6839f00fe068a00ac01d001f05ec17340018002473c28381650046141400d87f3002a0104019803513ee06fc00780df05763cfc01285970a66089cb1190e2804b006c2b18025005500ce00a801b006600e48788025125500e60168007239e04740f980ce8067005400091cf0a0e0594011801b082e00cc08e84fb098100ce01c8040802b141400d8033002a13ec307401580d2003c00091cf0a0e05940038d6308aa112c011801b0f0600542f3848f0192028c01f803d13ca35ea01ec41500ba) (ReplayFast.packedGroup 3 0x400880350003000400b8001051e0efc000845503722c0c94c90f300110006001803300021d5c00083bd000a06e4003875b05320b9c69a955905e60082002c003000a00540dc82e700d6000400e80230026023a002c019000300cc0008025000e00a2000c003004a06e4002800700021434006806105ce4db414c802d0016035c09782f305e2198c11e8adb03d20692005c5750a8a002a002c01b03720bbc03481b90056003c0af801f00090096019802701360a641dd8501017206dc017860708b64614881925d004a0cfa017c06900c1003e01c800e805b012400740098012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39845 : (runProg 6 (evenMask 217) (s39845,get4 s39845 0) p39845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h40 h82 h84 h87 h88 h94 h96 h100 h102 h104 h106 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s39845 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,Z7758,(R u1 Z3 1)⟩,⟨Z704,Z4456,Z704,Z704⟩,⟨(R u32 Z1515 32),Z5595,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2633 113),(R Z6984 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3614,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u87 (R u84 Z948 84) 87),Z4785,(R u87 (R u84 Z948 84) 87),(R u87 (R u84 Z948 84) 87)⟩,⟨(R u38 Z1934 38),Z6068,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2805 u102 102),(R Z7125 u94 94),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z353,Z3800,Z353,Z353⟩,⟨(R (R u87 Z1181 87) u95 95),Z4987,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6480,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3004,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z550 79),(R Z4096 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1366 u31 31),Z5337,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6747,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3175,(R Z7640 u94 94),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3418,(R (R Z7800 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R u15 Z732 15),Z4632,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5691 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2681 100),(R (R Z7009 u40 40) u104 104),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u1 Z211 1),Z3651,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1023,Z4821,Z1023,Z1023⟩,⟨Z2029,Z6140,Z2029,Z2029⟩,⟨(R u24 Z2866 24),(R (R Z7157 u40 40) u104 104),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u1 Z426 1),Z3866,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1273,Z5055,Z1273,Z1273⟩,⟨Z2327,Z6548,Z2327,Z2327⟩,⟨(R u127 Z3050 127),Z7361,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z594,(R Z4164 u106 106),Z594,Z594⟩,⟨(R u32 Z1395 32),Z5393,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u49 Z2516 49),Z6842,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3214,(R (R Z7671 u40 40) u104 104),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,(R (R Z7831 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R u15 Z760 15),Z4692,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1797 100),(R Z5849 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2727 113),(R Z7040 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3704,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u24 Z1079 24),(R Z4888 u106 106),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2131 u106 106),(R Z6212 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2929 49),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z472,Z3954,Z472,Z472⟩,⟨Z1295,Z5111,Z1295,Z1295⟩,⟨Z2351,Z6628,Z2351,Z2351⟩,⟨(R Z3097 u44 44),(R (R Z7470 u40 40) u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z620 15),Z4292,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u84 Z1434 84),Z5413,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2537 113),(R Z6884 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7706 u94 94),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3555,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4737,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1875 38),Z5992,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2768,(R Z7096 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R Z298 u102 102),Z3758,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1101,Z4940,Z1101,Z1101⟩,⟨Z2189,Z6316,Z2189,Z2189⟩,⟨Z2976,(R (R Z7246 u82 82) u94 94),Z2976,Z2976⟩⟩,⟨⟨Z506,Z4030,Z506,Z506⟩,⟨Z1318,(R Z5176 u106 106),Z1318,Z1318⟩,⟨(R u38 Z2368 38),Z6713,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3124,Z7597,Z3124,Z3124⟩⟩,⟨⟨Z669,(R Z4396 u106 106),Z669,Z669⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5567 u106 106),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2570 113),Z6943,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7734 u40 40) u104 104),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3351,Z7767,(R u1 Z8 1)⟩,⟨Z712,Z4468,Z712,Z712⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5634 u106 106),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨Z2645,(R Z6990 u94 94),Z2645,Z2645⟩⟩,⟨⟨(R u100 Z176 100),Z3618,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u84 Z952 84),(R Z4792 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u38 Z1944 38),Z6080,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2814 63),Z7131,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z375 u40 40),Z3828,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5000,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R u108 Z2287 108),(R Z6500 u94 94),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3013,(R Z7282 u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z557 79),Z4108,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1371,Z5344,Z1371,Z1371⟩,⟨Z2454,(R Z6760 u82 82),Z2454,Z2454⟩,⟨Z3186,(R (R Z7645 u40 40) u104 104),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3437,Z7807,(R u65 Z30 65)⟩,⟨(R u79 Z743 79),Z4644,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1736 u36 36),Z5705,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2687 100),Z7015,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3670,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1048,Z4825,Z1048,Z1048⟩,⟨Z2089,Z6156,Z2089,Z2089⟩,⟨Z2886,Z7167,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z441 65),Z3874,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1282,Z5076,Z1282,Z1282⟩,⟨Z2331,Z6572,Z2331,Z2331⟩,⟨(R u127 Z3061 127),(R (R Z7380 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z602,Z4178,Z602,Z602⟩,⟨(R u32 Z1401 32),(R Z5399 u106 106),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u49 Z2524 49),Z6861,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3224,Z7683,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,Z7841,(R u65 Z63 65)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4704,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1817,Z5860,Z1817,Z1817⟩,⟨(R u113 Z2738 113),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z268,Z3716,Z268,Z268⟩,⟨Z1085,Z4901,Z1085,Z1085⟩,⟨Z2141,Z6236,Z2141,Z2141⟩,⟨(R u113 Z2943 113),(R (R Z7227 u82 82) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z478,Z3985,Z478,Z478⟩,⟨Z1299,(R Z5120 u106 106),Z1299,Z1299⟩,⟨Z2355,(R (R Z6640 u40 40) u104 104),Z2355,Z2355⟩,⟨(R u108 Z3105 108),(R Z7567 u94 94),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z633 15),Z4301,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1447,Z5417,Z1447,Z1447⟩,⟨(R u49 Z2542 49),Z6895,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3251 127),(R (R (R Z7712 u40 40) u94 94) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4748,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,(R (R Z6004 u40 40) u104 104),Z1911,Z1911⟩,⟨Z2781,Z7105,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z309 15),Z3762,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4948,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R Z2214 u44 44),Z6412,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2981,(R Z7251 u82 82),Z2981,Z2981⟩⟩,⟨⟨(R Z510 u106 106),Z4038,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5186,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2390,Z6721,Z2390,Z2390⟩,⟨(R u63 Z3128 63),Z7609,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z682,Z4408,Z682,Z682⟩,⟨(R Z1499 u95 95),Z5572,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2593 u82 82),(R (R Z6964 u40 40) u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3272 63),Z7744,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,(R (R Z7778 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R Z720 u94 94),Z4496,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1659,Z5642,Z1659,Z1659⟩,⟨(R Z2668 u36 36),Z6995,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u100 Z182 100),Z3633,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u84 Z1006 84),Z4796,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1977,Z6100,Z1977,Z1977⟩,⟨(R u127 (R u87 Z2841 87) 127),Z7136,(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3847,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1259,(R Z5037 u106 106),Z1259,Z1259⟩,⟨Z2300,(R Z6512 u94 94),Z2300,Z2300⟩,⟨(R Z3017 u106 106),(R Z7290 u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z576,Z4116,Z576,Z576⟩,⟨Z1382,Z5348,Z1382,Z1382⟩,⟨(R (R Z2479 u40 40) u44 44),Z6789,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3198,Z7651,Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z35,Z3456,(R (R Z7819 u40 40) u104 104),Z35⟩,⟨(R u79 Z748 79),(R Z4660 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1783,(R Z5819 u106 106),Z1783,Z1783⟩,⟨(R u84 Z2691 84),(R (R Z7020 u40 40) u104 104),(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3680,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1057,Z4837,Z1057,Z1057⟩,⟨Z2107,(R Z6184 u82 82),Z2107,Z2107⟩,⟨(R (R Z2908 u88 88) u104 104),Z7171,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z450 65),Z3879,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1287,Z5084,Z1287,Z1287⟩,⟨Z2342,Z6588,Z2342,Z2342⟩,⟨Z3071,(R (R Z7416 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u108 Z606 108),Z4260,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1410,Z5404,Z1410,Z1410⟩,⟨(R u113 Z2528 113),(R (R Z6867 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3228 u94 94),(R Z7691 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3517,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4716,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5870,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2745 113),(R Z7052 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z284,Z3722,Z284,Z284⟩,⟨(R u24 Z1089 24),Z4908,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2145,Z6256,Z2145,Z2145⟩,⟨(R u113 Z2953 113),(R Z7234 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z484,Z3996,Z484,Z484⟩,⟨Z1303,(R Z5131 u106 106),Z1303,Z1303⟩,⟨Z2360,(R (R Z6648 u40 40) u104 104),Z2360,Z2360⟩,⟨Z3110,(R Z7580 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z646 79),Z4305,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1464,(R Z5525 u106 106),Z1464,Z1464⟩,⟨(R u49 Z2546 49),(R Z6905 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3257 127),(R (R (R Z7717 u40 40) u94 94) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3579,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z886 u20 20),Z4754,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1920 u102 102),Z6028,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2792,(R (R Z7111 u40 40) u104 104),Z2792,Z2792⟩⟩,⟨⟨(R u79 Z331 79),Z3767,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u87 Z1167 87),Z4966,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u108 Z2223 108),(R (R Z6424 u40 40) u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2988,(R Z7256 u82 82),Z2988,Z2988⟩⟩,⟨⟨(R u15 Z517 15),Z4048,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5191,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R Z2398 u102 102),Z6729,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3152 127),(R (R Z7616 u40 40) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z690,Z4415,Z690,Z690⟩,⟨(R u32 Z1504 32),Z5579,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2597 49),Z6974,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3292 127),(R (R Z7748 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3395,Z7791,(R u65 Z22 65)⟩,⟨(R u15 Z726 15),Z4508,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5651,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2672 u20 20) u36 36),Z7000,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3642,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),Z4814,(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨Z2016,Z6124,Z2016,Z2016⟩,⟨(R u127 (R u87 Z2850 87) 127),(R (R Z7152 u40 40) u104 104),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨Z406,Z3860,Z406,Z406⟩,⟨Z1265,Z5049,Z1265,Z1265⟩,⟨Z2317,Z6536,Z2317,Z2317⟩,⟨(R u63 Z3031 63),(R (R (R Z7346 u40 40) u94 94) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4136,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1390 u95 95),Z5359,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u49 Z2509 49),(R (R Z6822 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3203,Z7665,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,(R (R Z7827 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u79 Z755 79),Z4676,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1788 u36 36),(R Z5843 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2706 49),Z7032,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z244,Z3688,Z244,Z244⟩,⟨Z1074,(R Z4884 u106 106),Z1074,Z1074⟩,⟨Z2122,(R Z6200 u82 82),Z2122,Z2122⟩,⟨Z2912,(R Z7200 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z460,Z3883,Z460,Z460⟩,⟨Z1291,Z5102,Z1291,Z1291⟩,⟨Z2347,(R (R Z6604 u40 40) u104 104),Z2347,Z2347⟩,⟨(R Z3092 u44 44),(R (R Z7446 u40 40) u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 Z611 108),Z4264,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1424,Z5408,Z1424,Z1424⟩,⟨(R u113 Z2532 113),Z6878,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3234 63),(R Z7697 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3531,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u79 Z789 79),Z4728,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5964 u82 82),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u38 Z2756 38),Z7067,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨Z294,Z3738,Z294,Z294⟩,⟨Z1093,Z4919,Z1093,Z1093⟩,⟨Z2155,Z6272,Z2155,Z2155⟩,⟨Z2961,(R (R Z7240 u82 82) u94 94),Z2961,Z2961⟩⟩,⟨⟨Z496,Z4004,Z496,Z496⟩,⟨Z1307,Z5137,Z1307,Z1307⟩,⟨Z2364,Z6668,Z2364,Z2364⟩,⟨(R u108 Z3114 108),(R Z7586 u94 94),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4312,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1470 u31 31),Z5530,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2550 49),(R (R Z6925 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3264,(R Z7728 u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3595,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z917,Z4764,Z917,Z917⟩,⟨(R u38 Z1930 38),Z6052,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2801,(R Z7118 u94 94),Z2801,Z2801⟩⟩,⟨⟨(R u79 Z341 79),Z3774,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z4977,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2241,Z6460,Z2241,Z2241⟩,⟨Z2992,(R Z7268 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z539 79),Z4068,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1356,(R Z5333 u106 106),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6738,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3163 127),(R Z7635 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z695,Z4440,Z695,Z695⟩,⟨(R u32 Z1511 32),Z5583,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u113 Z2621 113),Z6979,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R Z3316 u96 96),(R (R Z7753 u40 40) u104 104),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3321,Z7764,(R u1 Z4 1)⟩,⟨Z706,Z4458,Z706,Z706⟩,⟨(R u32 Z1516 32),Z5596,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2634 113),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3615,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u87 (R u84 Z949 84) 87),Z4786,(R u87 (R u84 Z949 84) 87),(R u87 (R u84 Z949 84) 87)⟩,⟨(R u38 Z1941 38),Z6072,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2806,(R Z7126 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u24 Z359 24),Z3810,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z4988,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R u108 Z2278 108),Z6488,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3006,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z551 79),Z4098,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1367 u31 31),Z5338,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6753 u82 82) u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3177,(R Z7641 u94 94),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3420,(R (R Z7801 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u15 Z735 15),Z4636,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1712,(R Z5692 u106 106),Z1712,Z1712⟩,⟨(R u84 Z2682 84),Z7012,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u1 Z212 1),Z3661,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1044 u23 23),Z4822,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2083,(R (R Z6143 u40 40) u104 104),Z2083,Z2083⟩,⟨(R u24 Z2872 24),Z7159,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1274,Z5056,Z1274,Z1274⟩,⟨Z2328,Z6556,Z2328,Z2328⟩,⟨(R u127 Z3051 127),(R (R Z7363 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4168,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1397,Z5394,Z1397,Z1397⟩,⟨(R u49 Z2517 49),Z6844,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3215,(R (R Z7672 u40 40) u104 104),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3493,(R (R Z7832 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4696,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u100 Z1798 100),(R Z5850 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2731 113),(R Z7041 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3706,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u24 Z1080 24),Z4891,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2133 u106 106),(R Z6220 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2930 49),(R Z7223 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z473,Z3976,Z473,Z473⟩,⟨Z1296,Z5112,Z1296,Z1296⟩,⟨Z2352,(R (R Z6631 u40 40) u104 104),Z2352,Z2352⟩,⟨Z3099,(R (R Z7471 u40 40) u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z621 15),Z4296,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u84 Z1435 84),Z5414,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u113 Z2538 113),(R Z6890 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3248 127),(R Z7708 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3557,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4738,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1885,Z5996,Z1885,Z1885⟩,⟨(R u38 Z2769 38),Z7097,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R Z299 u102 102),Z3759,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1112,(R Z4945 u106 106),Z1112,Z1112⟩,⟨Z2203,(R (R Z6323 u40 40) u104 104),Z2203,Z2203⟩,⟨Z2977,(R (R Z7247 u82 82) u94 94),Z2977,Z2977⟩⟩,⟨⟨(R Z507 u106 106),Z4032,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1324,(R Z5177 u106 106),Z1324,Z1324⟩,⟨Z2377,(R Z6714 u82 82),Z2377,Z2377⟩,⟨(R u63 Z3125 63),(R (R Z7598 u40 40) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z671,Z4400,Z671,Z671⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5568 u106 106),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2572 113),Z6944,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3269 63),Z7735,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3352,Z7768,(R u1 Z9 1)⟩,⟨Z715,Z4484,Z715,Z715⟩,⟨(R u32 (R u24 Z1620 24) 32),(R Z5635 u106 106),(R u32 (R u24 Z1620 24) 32),(R u32 (R u24 Z1620 24) 32)⟩,⟨Z2647,(R Z6991 u94 94),Z2647,Z2647⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3619,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u87 Z961 87),Z4793,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R (R u38 Z1946 38) u40 40),Z6088,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u127 Z2834 127),Z7133,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z380,Z3829,Z380,Z380⟩,⟨(R u24 (R (R Z1205 u20 20) u23 23) 24),Z5001,(R u24 (R (R Z1205 u20 20) u23 23) 24),(R u24 (R (R Z1205 u20 20) u23 23) 24)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6504 u94 94),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R Z3014 u106 106),(R Z7287 u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z562,Z4110,Z562,Z562⟩,⟨Z1375,(R Z5345 u106 106),Z1375,Z1375⟩,⟨(R (R Z2475 u40 40) u44 44),Z6777,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3194,Z7646,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3445,Z7813,(R u65 Z31 65)⟩,⟨(R u79 Z744 79),Z4648,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1754 100),Z5706,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u84 Z2688 84),(R (R Z7016 u40 40) u104 104),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3671,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1051 87),(R Z4831 u106 106),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2099,Z6164,Z2099,Z2099⟩,⟨Z2896,Z7168,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z446 65),Z3875,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1283,(R Z5081 u106 106),Z1283,Z1283⟩,⟨Z2338,(R (R Z6575 u40 40) u104 104),Z2338,Z2338⟩,⟨(R u127 Z3062 127),(R (R Z7381 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z603,Z4180,Z603,Z603⟩,⟨Z1404,(R Z5400 u106 106),Z1404,Z1404⟩,⟨(R u113 Z2525 113),(R (R Z6863 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3225 u94 94),Z7684,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,Z7851,(R u65 Z65 65)⟩,⟨(R u15 Z765 15),Z4708,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5861,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2739 113),(R Z7047 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z275,Z3718,Z275,Z275⟩,⟨Z1086,Z4902,Z1086,Z1086⟩,⟨Z2142,Z6244,Z2142,Z2142⟩,⟨(R u113 Z2946 113),(R Z7228 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z480,Z3986,Z480,Z480⟩,⟨Z1300,Z5124,Z1300,Z1300⟩,⟨(R u38 Z2356 38),(R (R Z6643 u40 40) u104 104),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u108 Z3107 108),(R (R Z7571 u40 40) u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4302,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1452,(R Z5514 u106 106),Z1452,Z1452⟩,⟨(R u49 Z2543 49),Z6899,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3253 127),(R (R (R Z7714 u40 40) u94 94) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4749,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1912,Z6008,Z1912,Z1912⟩,⟨Z2783,Z7106,Z2783,Z2783⟩⟩,⟨⟨(R u15 Z315 15),Z3763,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1126 u88 88) u94 94),Z4949,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u108 Z2217 108),Z6416,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2984,(R Z7253 u82 82),Z2984,Z2984⟩⟩,⟨⟨(R Z511 u106 106),Z4040,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R Z1337 u94 94),Z5187,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6724 u40 40) u104 104),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3140 63),(R (R Z7612 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z685,Z4412,Z685,Z685⟩,⟨(R u32 Z1501 32),Z5574,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2594,(R Z6971 u94 94),Z2594,Z2594⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7745,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,(R (R Z7779 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R Z721 u94 94),Z4500,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5647,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2669 u20 20),Z6997,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3637,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1016 84),Z4797,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1998 u40 40),(R Z6104 u82 82),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2846 127),(R (R Z7138 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3848,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1260,(R Z5038 u106 106),Z1260,Z1260⟩,⟨Z2312,(R Z6520 u94 94),Z2312,Z2312⟩,⟨Z3018,(R Z7291 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z579,Z4120,Z579,Z579⟩,⟨Z1387,Z5349,Z1387,Z1387⟩,⟨(R u108 Z2492 108),Z6791,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3199,(R (R Z7653 u40 40) u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3458,(R (R Z7820 u40 40) u104 104),(R u1 Z36 1)⟩,⟨(R u79 Z750 79),(R Z4664 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1784,(R Z5820 u106 106),Z1784,Z1784⟩,⟨(R u100 (R u84 Z2692 84) 100),(R (R Z7021 u40 40) u104 104),(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3683,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1058,(R Z4842 u106 106),Z1058,Z1058⟩,⟨Z2108,(R Z6188 u82 82),Z2108,Z2108⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z7181 u40 40) u82 82) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z452 65),Z3880,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1288,Z5085,Z1288,Z1288⟩,⟨Z2343,Z6596,Z2343,Z2343⟩,⟨Z3073,(R (R Z7427 u40 40) u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u108 Z607 108),Z4261,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u32 Z1413 32),Z5405,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2529 113),(R (R Z6868 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3229 u94 94),(R Z7693 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3521,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u79 Z785 79),Z4720,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1854 100),Z5872,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2750,Z7058,Z2750,Z2750⟩⟩,⟨⟨Z285,Z3733,Z285,Z285⟩,⟨(R u24 Z1090 24),Z4909,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2146,Z6260,Z2146,Z2146⟩,⟨(R u113 Z2955 113),(R Z7237 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z486,Z3998,Z486,Z486⟩,⟨Z1304,Z5134,Z1304,Z1304⟩,⟨Z2361,(R (R Z6651 u40 40) u104 104),Z2361,Z2361⟩,⟨(R u108 Z3111 108),(R (R (R Z7581 u40 40) u94 94) u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4306,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1465,Z5526,Z1465,Z1465⟩,⟨(R u49 Z2547 49),(R (R Z6906 u82 82) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3258 127),(R Z7719 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z139,Z3589,Z139,Z139⟩,⟨(R Z887 u20 20),Z4755,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1922 u102 102),Z6032,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2794,Z7112,Z2794,Z2794⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z3769,(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨(R u87 Z1168 87),Z4967,(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R u108 Z2224 108),Z6448,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2989,(R (R (R Z7258 u40 40) u82 82) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z518 15),Z4052,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1341,Z5192,Z1341,Z1341⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6731 u82 82),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3153 127),(R (R Z7617 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z691,Z4416,Z691,Z691⟩,⟨Z1506,Z5580,Z1506,Z1506⟩,⟨(R u49 Z2598 49),(R (R Z6975 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3293 127),(R (R Z7750 u40 40) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3397,Z7793,(R u65 Z23 65)⟩,⟨(R u15 Z727 15),Z4512,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5682,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z7002 u40 40) u104 104),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3644,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4818,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R Z2024 u104 104),(R Z6128 u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 (R u87 Z2852 87) 127),(R (R Z7154 u40 40) u104 104),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3861,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1267,Z5051,Z1267,Z1267⟩,⟨Z2318,Z6540,Z2318,Z2318⟩,⟨(R u63 Z3037 63),(R Z7352 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4140,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1392 u95 95),Z5360,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2511 49),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3208,(R (R Z7667 u40 40) u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3467,(R (R Z7828 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R (R u79 Z757 79) u95 95),Z4680,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1789 u36 36),(R Z5844 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2707 49),Z7033,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z247,Z3697,Z247,Z247⟩,⟨Z1076,(R Z4885 u106 106),Z1076,Z1076⟩,⟨Z2125,(R Z6204 u82 82),Z2125,Z2125⟩,⟨(R u49 Z2917 49),(R Z7215 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z463,Z3884,Z463,Z463⟩,⟨Z1292,Z5103,Z1292,Z1292⟩,⟨Z2348,Z6608,Z2348,Z2348⟩,⟨(R Z3094 u44 44),Z7450,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z612,Z4268,Z612,Z612⟩,⟨(R u84 Z1428 84),Z5409,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2534 113),Z6879,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3237 63),(R (R (R Z7698 u40 40) u94 94) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3545,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z791 79),Z4732,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5968,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u38 Z2761 38),(R (R Z7075 u40 40) u104 104),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R Z295 u102 102),Z3739,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1094,Z4920,Z1094,Z1094⟩,⟨Z2156,Z6280,Z2156,Z2156⟩,⟨Z2965,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z497,Z4018,Z497,Z497⟩,⟨Z1308,(R Z5173 u106 106),Z1308,Z1308⟩,⟨(R u38 Z2365 38),Z6672,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u108 Z3116 108),(R Z7587 u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4372,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1471 u31 31),Z5531,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2551 49),Z6934,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3265 63),(R Z7729 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3596,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z938 u20 20) u23 23),Z4765,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u38 Z1931 38),Z6056,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2802 u102 102),(R Z7120 u94 94),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3793,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z4978,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z6467 u40 40) u104 104),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z2995,(R Z7270 u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z543 79),Z4072,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1362 u31 31),Z5334,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6741 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3164 127),(R (R (R Z7636 u40 40) u94 94) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z696,(R Z4444 u106 106),Z696,Z696⟩,⟨(R u32 Z1512 32),Z5584,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u113 Z2622 113),Z6980,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3317,Z7755,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3324,Z7765,(R u1 Z5 1)⟩,⟨Z708,Z4460,Z708,Z708⟩,⟨Z1520,Z5597,Z1520,Z1520⟩,⟨(R u113 Z2635 113),(R Z6986 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3616,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u87 (R u84 Z950 84) 87),Z4787,(R u87 (R u84 Z950 84) 87),(R u87 (R u84 Z950 84) 87)⟩,⟨(R u38 Z1942 38),(R (R Z6075 u40 40) u104 104),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2808 63),(R Z7127 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u24 Z365 24),Z3813,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z4989,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6492,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3009,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z555 79),Z4100,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1369,Z5339,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6754 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3182,(R Z7642 u94 94),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3432,(R (R Z7802 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R (R u15 Z741 15) u31 31),Z4638,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u38 Z1729 38),Z5701,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z7013,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3665,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1045 u23 23),Z4823,(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨Z2084,(R (R Z6144 u40 40) u104 104),Z2084,Z2084⟩,⟨(R u24 Z2877 24),Z7160,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u65 Z437 65),Z3869,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1277,Z5074,Z1277,Z1277⟩,⟨Z2329,Z6564,Z2329,Z2329⟩,⟨(R u127 Z3056 127),(R (R Z7370 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z599,Z4172,Z599,Z599⟩,⟨Z1398,Z5395,Z1398,Z1398⟩,⟨(R u49 Z2518 49),Z6847,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3217,Z7674,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,Z7838,(R u1 Z45 1)⟩,⟨(R u15 Z762 15),Z4698,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1799 100),(R Z5851 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2732 113),(R (R Z7042 u82 82) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u38 Z265 38),Z3708,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1081,Z4893,Z1081,Z1081⟩,⟨(R Z2134 u106 106),(R Z6228 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2932 49),(R Z7224 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z474,Z3978,Z474,Z474⟩,⟨Z1297,Z5113,Z1297,Z1297⟩,⟨(R u38 Z2353 38),(R (R Z6632 u40 40) u104 104),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u108 Z3100 108),(R (R Z7472 u40 40) u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4298,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u84 Z1440 84),Z5415,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2540 113),Z6891,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3249 127),(R Z7710 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3559,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4744 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1887,Z6000,Z1887,Z1887⟩,⟨(R u38 Z2773 38),(R (R Z7100 u40 40) u104 104),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z300,Z3760,Z300,Z300⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z4946,(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R Z2211 u44 44),Z6404,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2978,(R Z7249 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R Z508 u106 106),Z4034,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1330,Z5180,Z1330,Z1330⟩,⟨Z2378,Z6719,Z2378,Z2378⟩,⟨(R u63 Z3126 63),Z7601,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z676,Z4401,Z676,Z676⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5569 u106 106),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2573 113),Z6959,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3270 63),(R (R Z7741 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3355,(R (R Z7769 u40 40) u104 104),(R u1 Z10 1)⟩,⟨(R Z718 u94 94),(R Z4488 u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u32 (R u24 Z1621 24) 32),(R Z5636 u106 106),(R u32 (R u24 Z1621 24) 32),(R u32 (R u24 Z1621 24) 32)⟩,⟨Z2652,Z6993,Z2652,Z2652⟩⟩,⟨⟨(R u84 Z179 84),Z3620,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1004 84),Z4794,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R u38 Z1948 38) u40 40),Z6092,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u127 Z2837 127),Z7134,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z390,Z3830,Z390,Z390⟩,⟨Z1235,(R Z5029 u106 106),Z1235,Z1235⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R Z3015 u106 106),(R Z7288 u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z565,Z4112,Z565,Z565⟩,⟨Z1376,Z5346,Z1376,Z1376⟩,⟨(R Z2477 u44 44),Z6785,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3195,Z7648,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,Z7814,(R u65 Z32 65)⟩,⟨(R u79 Z746 79),(R Z4652 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5707,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u100 (R u84 Z2689 84) 100),(R (R Z7018 u40 40) u104 104),(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3672,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1052 87),Z4835,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2104,Z6168,Z2104,Z2104⟩,⟨(R Z2906 u104 104),Z7169,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z447 65),Z3876,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1285,Z5082,Z1285,Z1285⟩,⟨Z2339,(R (R Z6576 u40 40) u104 104),Z2339,Z2339⟩,⟨(R u127 Z3063 127),(R (R Z7382 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4184,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u32 Z1406 32),(R Z5401 u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u113 Z2526 113),(R (R Z6865 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3226 u94 94),(R Z7689 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3503,Z7852,(R u65 Z66 65)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4710,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u100 Z1848 100),Z5865,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2743 113),(R Z7049 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z276,Z3719,Z276,Z276⟩,⟨(R u24 Z1087 24),Z4903,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2143,Z6248,Z2143,Z2143⟩,⟨(R u113 Z2947 113),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z481,Z3987,Z481,Z481⟩,⟨Z1301,Z5125,Z1301,Z1301⟩,⟨(R u38 Z2357 38),(R (R Z6644 u40 40) u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3108,Z7577,Z3108,Z3108⟩⟩,⟨⟨Z643,Z4303,Z643,Z643⟩,⟨Z1454,Z5518,Z1454,Z1454⟩,⟨(R u49 Z2544 49),Z6900,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3254 127),(R (R (R Z7715 u40 40) u94 94) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4750,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1918 u102 102),Z6016,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2788,(R Z7107 u94 94),Z2788,Z2788⟩⟩,⟨⟨(R u15 Z318 15),Z3764,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1127 u82 82) u94 94),Z4950,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u108 Z2218 108),Z6420,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2986,(R Z7254 u82 82),Z2986,Z2986⟩⟩,⟨⟨Z512,Z4044,Z512,Z512⟩,⟨(R Z1338 u82 82),Z5189,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6727,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3149,(R (R Z7614 u40 40) u104 104),Z3149,Z3149⟩⟩,⟨⟨Z688,Z4413,Z688,Z688⟩,⟨(R u32 Z1502 32),Z5577,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2595 49),Z6972,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7746,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3392,(R (R Z7780 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R Z722 u94 94),Z4502,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5648,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6998,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u84 Z184 84),Z3639,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u88 88),Z4798,(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R u84 (R Z1017 u82 82) 84) u88 88)⟩,⟨(R Z2001 u40 40),Z6108,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 (R u87 Z2847 87) 127),(R (R Z7145 u40 40) u104 104),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3854,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1262,(R Z5039 u106 106),Z1262,Z1262⟩,⟨Z2314,(R Z6528 u94 94),Z2314,Z2314⟩,⟨(R u63 Z3024 63),(R (R Z7300 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z586,Z4126,Z586,Z586⟩,⟨(R Z1388 u95 95),Z5350,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u108 Z2493 108),(R (R Z6811 u40 40) u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3200,(R (R Z7660 u40 40) u104 104),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,(R (R Z7821 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R u79 Z751 79),(R Z4668 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1786 u36 36),(R Z5839 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 (R u84 Z2693 84) 100),Z7023,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3684,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u87 Z1063 87),Z4846,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2109,(R (R Z6192 u82 82) u94 94),Z2109,Z2109⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7191 u82 82) u94 94),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z455,Z3881,Z455,Z455⟩,⟨Z1289,Z5086,Z1289,Z1289⟩,⟨Z2344,Z6600,Z2344,Z2344⟩,⟨Z3082,(R (R (R Z7437 u40 40) u94 94) u104 104),Z3082,Z3082⟩⟩,⟨⟨Z608,Z4262,Z608,Z608⟩,⟨(R u84 Z1422 84),Z5406,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u113 Z2530 113),Z6870,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3232 63),(R Z7695 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z88,Z3524,Z88,Z88⟩,⟨(R u79 Z786 79),Z4724,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5956,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2753,(R (R Z7061 u40 40) u104 104),Z2753,Z2753⟩⟩,⟨⟨Z287,Z3735,Z287,Z287⟩,⟨(R u24 Z1091 24),Z4917,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2153,Z6264,Z2153,Z2153⟩,⟨(R u113 Z2956 113),(R (R Z7238 u82 82) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z488,Z4000,Z488,Z488⟩,⟨Z1305,Z5135,Z1305,Z1305⟩,⟨(R u38 Z2362 38),(R (R Z6652 u40 40) u104 104),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3112,(R Z7584 u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z648 79),Z4307,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1468 u31 31),Z5528,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u49 Z2548 49),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3260 127),(R Z7722 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z141,Z3591,Z141,Z141⟩,⟨(R Z888 u20 20),Z4756,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1923,(R Z6036 u82 82),Z1923,Z1923⟩,⟨Z2797,Z7114,Z2797,Z2797⟩⟩,⟨⟨(R u79 Z335 79),Z3771,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u87 Z1171 87),(R Z4972 u106 106),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨(R u108 Z2225 108),(R Z6452 u94 94),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2990,(R Z7261 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z519 15),Z4058,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1343,Z5327,Z1343,Z1343⟩,⟨(R (R Z2400 u102 102) u106 106),Z6735,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3154 127),(R Z7633 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z693,Z4420,Z693,Z693⟩,⟨Z1508,Z5581,Z1508,Z1508⟩,⟨(R u49 Z2606 49),Z6976,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3295 127),(R (R Z7751 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3412,(R (R Z7797 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u15 Z728 15),(R Z4624 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5689 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2679 100),Z7003,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨Z194,Z3645,Z194,Z194⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z4819 u106 106),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R Z2027 u104 104),Z6132,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2859,(R (R Z7155 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),Z3863,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1268,Z5052,Z1268,Z1268⟩,⟨Z2319,(R (R Z6543 u40 40) u104 104),Z2319,Z2319⟩,⟨(R u127 Z3045 127),(R (R Z7355 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4144,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1393 u95 95),Z5361,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2514 49),(R Z6835 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3209,(R (R Z7669 u40 40) u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3488,(R (R Z7829 u40 40) u104 104),(R u1 Z41 1)⟩,⟨Z758,Z4684,Z758,Z758⟩,⟨Z1791,(R Z5847 u106 106),Z1791,Z1791⟩,⟨(R u49 Z2717 49),Z7034,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u38 Z251 38),Z3699,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u24 Z1077 24),(R Z4886 u106 106),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2128,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2128,Z2128⟩,⟨(R u49 Z2920 49),(R (R Z7216 u82 82) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z469,Z3885,Z469,Z469⟩,⟨Z1293,(R Z5108 u106 106),Z1293,Z1293⟩,⟨Z2349,Z6616,Z2349,Z2349⟩,⟨(R Z3095 u44 44),(R (R Z7461 u40 40) u104 104),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z618,Z4284,Z618,Z618⟩,⟨(R u84 Z1429 84),Z5411,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2535 113),Z6880,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3238 63),(R Z7701 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3546,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z793 79),Z4733,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,Z5980,Z1871,Z1871⟩,⟨(R u38 Z2765 38),Z7081,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R Z296 u102 102),Z3741,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1095,Z4938,Z1095,Z1095⟩,⟨(R Z2157 u44 44),Z6288,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2966,(R (R Z7244 u82 82) u94 94),Z2966,Z2966⟩⟩,⟨⟨Z499,(R Z4024 u106 106),Z499,Z499⟩,⟨Z1311,(R Z5174 u106 106),Z1311,Z1311⟩,⟨(R u38 Z2366 38),Z6696,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u108 Z3117 108),Z7589,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4376,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1490,Z5563,Z1490,Z1490⟩,⟨(R u113 Z2568 113),Z6936,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3266 63),(R Z7732 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3602,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z940 u20 20) u23 23),Z4766,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u38 Z1932 38),(R Z6060 u94 94),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2803 u102 102),(R (R (R Z7121 u40 40) u94 94) u104 104),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3794,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z4979,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R u108 Z2275 108),(R (R Z6468 u40 40) u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z2998,(R (R (R Z7272 u40 40) u82 82) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z544 79),Z4076,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1363 u31 31),Z5335,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6742,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3165 127),(R Z7637 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z697,Z4448,Z697,Z697⟩,⟨(R u32 Z1513 32),Z5585,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u113 Z2624 113),Z6981,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3318,Z7756,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3325,Z7766,(R u1 Z6 1)⟩,⟨Z710,Z4464,Z710,Z710⟩,⟨Z1525,(R Z5625 u106 106),Z1525,Z1525⟩,⟨(R u113 Z2636 113),(R Z6988 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3617,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z951 84),Z4791,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u38 Z1943 38),(R (R Z6076 u40 40) u104 104),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z2811 63),(R (R Z7130 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u24 Z370 24),Z3823,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u24 Z1198 24),Z4999,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6496 u94 94),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R Z3012 u106 106),(R Z7279 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z556 79),Z4104,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1370,Z5340,Z1370,Z1370⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3184,Z7644,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3434,Z7804,(R u65 Z29 65)⟩,⟨(R u79 Z742 79),Z4640,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1730 38),Z5704,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u84 Z2686 84),Z7014,(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R u65 Z221 65),Z3666,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1046 u23 23),Z4824,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2086,Z6148,Z2086,Z2086⟩,⟨(R Z2880 u40 40),Z7162,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z440 65),Z3873,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1280,Z5075,Z1280,Z1280⟩,⟨Z2330,Z6568,Z2330,Z2330⟩,⟨(R u127 Z3057 127),(R (R Z7379 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4176,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u32 Z1400 32),(R Z5397 u106 106),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u49 Z2522 49),(R (R Z6856 u40 40) u104 104),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3220,Z7677,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3496,Z7839,(R u65 Z62 65)⟩,⟨(R u15 Z763 15),Z4700,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1800 100),Z5857,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2733 113),(R Z7043 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3713,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1082,Z4898,Z1082,Z1082⟩,⟨Z2135,(R Z6232 u82 82),Z2135,Z2135⟩,⟨(R u113 Z2940 113),(R Z7226 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z475,Z3980,Z475,Z475⟩,⟨Z1298,Z5114,Z1298,Z1298⟩,⟨Z2354,(R (R Z6639 u40 40) u104 104),Z2354,Z2354⟩,⟨Z3101,(R (R Z7473 u40 40) u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z632 15),Z4300,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1443 u96 96),Z5416,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2541,(R (R Z6894 u40 40) u104 104),Z2541,Z2541⟩,⟨(R u127 Z3250 127),(R Z7711 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3561,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4747,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,(R (R Z6003 u40 40) u104 104),Z1897,Z1897⟩,⟨Z2775,Z7104,Z2775,Z2775⟩⟩,⟨⟨(R u15 Z302 15),Z3761,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z4947,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨(R Z2212 u44 44),(R Z6408 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2979,(R (R (R Z7250 u40 40) u82 82) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R Z509 u106 106),Z4036,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5183,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2384,(R Z6720 u94 94),Z2384,Z2384⟩,⟨(R u63 Z3127 63),(R (R Z7605 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z677,Z4404,Z677,Z677⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5571 u106 106),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2575 113),(R Z6960 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7742,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3357,(R (R Z7776 u40 40) u104 104),(R u1 Z12 1)⟩,⟨Z719,Z4492,Z719,Z719⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5640,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2658,(R (R Z6994 u40 40) u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u84 Z181 84),Z3632,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1005 84),Z4795,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R u38 Z1950 38) u40 40),Z6096,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u127 Z2840 127),Z7135,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3842,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1236,Z5034,Z1236,Z1236⟩,⟨Z2295,(R (R (R Z6508 u40 40) u94 94) u104 104),Z2295,Z2295⟩,⟨(R Z3016 u106 106),(R Z7289 u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z567,Z4114,Z567,Z567⟩,⟨Z1381,Z5347,Z1381,Z1381⟩,⟨(R Z2478 u40 40),(R (R Z6786 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3196,Z7650,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,Z7817,(R u65 Z34 65)⟩,⟨(R u79 Z747 79),(R Z4656 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,(R Z5817 u106 106),Z1765,Z1765⟩,⟨(R u100 Z2690 100),(R (R Z7019 u40 40) u104 104),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3675,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1053 87),Z4836,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2105,(R Z6172 u82 82),Z2105,Z2105⟩,⟨(R Z2907 u88 88),Z7170,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z449 65),Z3878,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1286,Z5083,Z1286,Z1286⟩,⟨Z2341,Z6580,Z2341,Z2341⟩,⟨Z3068,Z7387,Z3068,Z3068⟩⟩,⟨⟨Z605,Z4188,Z605,Z605⟩,⟨(R u32 Z1407 32),(R Z5402 u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u113 Z2527 113),(R (R Z6866 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3227 u94 94),(R (R (R Z7690 u40 40) u94 94) u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z767 15),Z4712,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5869,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2744 113),(R Z7050 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z281,Z3721,Z281,Z281⟩,⟨(R u24 Z1088 24),Z4905,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2144,(R Z6252 u94 94),Z2144,Z2144⟩,⟨(R u113 Z2952 113),(R Z7232 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z483,Z3988,Z483,Z483⟩,⟨Z1302,Z5126,Z1302,Z1302⟩,⟨(R u38 Z2359 38),(R (R Z6647 u40 40) u104 104),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u108 Z3109 108),(R Z7578 u94 94),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4304,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1457,Z5519,Z1457,Z1457⟩,⟨(R u49 Z2545 49),(R Z6902 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3255 127),(R (R (R Z7716 u40 40) u94 94) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3578,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z885 u20 20),Z4752,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1919 u102 102),Z6024,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2790,Z7108,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z328 79),Z3765,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),Z4951,(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨(R u108 Z2219 108),(R (R Z6423 u40 40) u104 104),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2987,(R Z7255 u82 82),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z513 15),Z4046,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5190,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2397 u106 106),Z6728,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3151 127),(R (R Z7615 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z689,Z4414,Z689,Z689⟩,⟨(R u32 Z1503 32),Z5578,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2596 49),Z6973,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3291 127),Z7747,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3394,(R (R Z7781 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R Z723 u94 94),Z4504,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5650,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6999,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u100 Z185 100),Z3641,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u88 88),Z4813,(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R u84 (R Z1018 u82 82) 84) u88 88)⟩,⟨(R Z2002 u40 40),Z6120,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2849 127),Z7148,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3858,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1264,(R Z5040 u106 106),Z1264,Z1264⟩,⟨Z2315,(R Z6532 u94 94),Z2315,Z2315⟩,⟨(R u63 Z3025 63),(R Z7344 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4128,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1389 u95 95),Z5351,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2504 u104 104),(R Z6818 u94 94),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3201,Z7663,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3463,(R (R Z7822 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R u79 Z753 79),(R Z4672 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1787 u36 36),(R Z5840 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2700,Z7026,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z239 65),Z3686,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1064 87),Z4848,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2121,(R Z6196 u82 82),Z2121,Z2121⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R (R Z7195 u40 40) u82 82) u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z459,Z3882,Z459,Z459⟩,⟨Z1290,Z5087,Z1290,Z1290⟩,⟨Z2345,(R (R Z6603 u40 40) u104 104),Z2345,Z2345⟩,⟨Z3086,(R Z7442 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u108 Z610 108),Z4263,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1423,Z5407,Z1423,Z1423⟩,⟨(R u113 Z2531 113),Z6873,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3233 63),(R Z7696 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3525,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u79 Z788 79),Z4726,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5960,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2755,Z7062,Z2755,Z2755⟩⟩,⟨⟨Z290,Z3737,Z290,Z290⟩,⟨(R u24 Z1092 24),Z4918,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2154,(R (R Z6268 u40 40) u104 104),Z2154,Z2154⟩,⟨(R u113 Z2958 113),(R (R Z7239 u82 82) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z491,Z4002,Z491,Z491⟩,⟨Z1306,Z5136,Z1306,Z1306⟩,⟨(R u38 Z2363 38),Z6660,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u108 Z3113 108),(R Z7585 u94 94),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4308,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1469 u31 31),Z5529,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u49 Z2549 49),(R Z6915 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7727 u94 94),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨Z146,Z3593,Z146,Z146⟩,⟨Z889,(R Z4761 u106 106),Z889,Z889⟩,⟨(R u38 Z1929 38),Z6040,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2800 u102 102),Z7117,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3773,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u87 Z1174 87),Z4976,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2235,Z6456,Z2235,Z2235⟩,⟨Z2991,(R (R (R Z7265 u40 40) u82 82) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z531 15),Z4060,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1355,Z5328,Z1355,Z1355⟩,⟨Z2401,(R Z6737 u94 94),Z2401,Z2401⟩,⟨(R u127 Z3162 127),(R Z7634 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z694,Z4424,Z694,Z694⟩,⟨Z1510,Z5582,Z1510,Z1510⟩,⟨(R u49 Z2610 49),Z6978,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3298 127),(R (R Z7752 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R (R Z7799 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u15 Z731 15),Z4628,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5690 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2680 84),Z7008,(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨(R u1 Z200 1),Z3649,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u88 88),Z4820,(R (R u84 (R Z1022 u82 82) 84) u88 88),(R (R u84 (R Z1022 u82 82) 84) u88 88)⟩,⟨(R Z2028 u104 104),Z6136,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2860,(R (R Z7156 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z415 1),Z3864,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1271,Z5054,Z1271,Z1271⟩,⟨Z2326,(R (R Z6544 u40 40) u104 104),Z2326,Z2326⟩,⟨(R u127 Z3049 127),Z7356,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z593,Z4160,Z593,Z593⟩,⟨Z1394,Z5362,Z1394,Z1394⟩,⟨(R u49 Z2515 49),(R (R Z6841 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3211,(R (R Z7670 u40 40) u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3489,(R (R Z7830 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R u15 Z759 15),Z4688,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1796 100),(R Z5848 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2719 49),Z7036,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u38 Z256 38),Z3703,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u24 Z1078 24),(R Z4887 u106 106),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2130 u106 106),(R (R (R Z6208 u40 40) u82 82) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2921 49),(R Z7219 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z471,(R Z3946 u106 106),Z471,Z471⟩,⟨Z1294,Z5109,Z1294,Z1294⟩,⟨(R u38 Z2350 38),Z6624,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3096 u44 44),(R (R Z7468 u40 40) u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4288 u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1430,Z5412,Z1430,Z1430⟩,⟨(R u113 Z2536 113),Z6881,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3241 63),(R (R (R Z7705 u40 40) u94 94) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3553,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z810 u96 96),Z4735,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u38 Z1873 38),(R Z5988 u94 94),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2767 38),Z7095,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R Z297 u102 102),Z3756,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1096,Z4939,Z1096,Z1096⟩,⟨(R Z2162 u44 44),Z6292,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2968,(R (R Z7245 u82 82) u94 94),Z2968,Z2968⟩⟩,⟨⟨Z502,Z4028,Z502,Z502⟩,⟨Z1317,(R Z5175 u106 106),Z1317,Z1317⟩,⟨Z2367,Z6700,Z2367,Z2367⟩,⟨Z3119,(R (R Z7590 u40 40) u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z660 79),Z4392,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1491,Z5565,Z1491,Z1491⟩,⟨(R u113 Z2569 113),(R (R Z6939 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3267 63),Z7733,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3613,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z941 u20 20),Z4767,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u38 Z1933 38),Z6064,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2804 u102 102),(R Z7124 u94 94),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z3799,(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R Z4984 u106 106),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6472,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3002,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z545 79),Z4092,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1364 u31 31),Z5336,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6744,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3166 127),(R Z7639 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z702,Z4452,Z702,Z702⟩,⟨(R u32 Z1514 32),Z5586,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2632 113),(R Z6982 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3319,Z7757,Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39845 ok39845)
