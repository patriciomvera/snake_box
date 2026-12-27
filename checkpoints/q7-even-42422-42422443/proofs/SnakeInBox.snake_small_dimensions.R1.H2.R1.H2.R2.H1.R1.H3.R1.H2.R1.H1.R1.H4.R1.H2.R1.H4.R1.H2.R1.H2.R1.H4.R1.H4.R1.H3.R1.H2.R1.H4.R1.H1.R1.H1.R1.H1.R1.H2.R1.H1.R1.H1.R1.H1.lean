import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s34486 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 2214830105) (lf 900805697581842456) (lf 2214830105) (lf 2214830105)) (node (lf 8486430125394151096454) (lf 1080987067951743028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911023) (lf 6789167508031340363788) (lf 16040911023) (lf 16040911023))) (node (node (lf 110511187370117) (lf 89620667170844) (lf 110511187370117) (lf 110511187370117)) (node (lf 11142328850567594819598) (lf 85766202261532) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512453668972421186) (lf 119860459274330) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8389615675) (lf 111063828348996) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035389081661512712200) (lf 109963377926198) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 135801968418983) (lf 117653515894824) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101305051) (lf 9127583752) (lf 15101305051) (lf 15101305051)) (node (lf 8658034801) (lf 101162318168120) (lf 8658034801) (lf 8658034801))) (node (node (lf 12416458905) (lf 123159128072270) (lf 12416458905) (lf 12416458905)) (node (lf 68723839311925) (lf 109963645501484) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443580645) (lf 945863680263340100) (lf 16443580645) (lf 16443580645)) (lf 3506491))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 83567179038744) (lf 1368227) (lf 1368227)) (node (lf 12175256455500754599946) (lf 1008923976489680950) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443662547) (lf 11140726822) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476787339) (lf 13086752808) (lf 11476787339) (lf 11476787339)) (node (lf 30240126951443) (lf 810733699129049116) (lf 30240126951443) (lf 30240126951443)) (node (lf 16443482309) (lf 119860190183514) (lf 16443482309) (lf 16443482309)) (node (lf 68727329366077) (lf 13556645962) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161240211) (lf 123158390063162) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136297) (lf 123157516566568) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353229) (lf 12819333180) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 990895278289190972) (lf 3326217) (lf 3326217))) (node (node (lf 14698373275) (lf 138553498820732) (lf 14698373275) (lf 14698373275)) (node (lf 138551150149788) (lf 13422755884) (lf 138551150149788) (lf 138551150149788)) (node (lf 15503777959) (lf 990907373118521426) (lf 15503777959) (lf 15503777959)) (lf 3211591))) (node (node (node (lf 1613957) (lf 89619861864464) (lf 1613957) (lf 1613957)) (node (lf 1035923583015338118) (lf 1008906382290108440) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058123378647646346) (lf 1080987068354396218) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16980549875) (lf 134151828045866) (lf 16980549875) (lf 16980549875))) (node (node (lf 86321394720907) (lf 13423108140) (lf 86321394720907) (lf 86321394720907)) (node (lf 8929061901273685835922) (lf 927827290380304412) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116066455) (lf 1135024767532761174) (lf 135804116066455) (lf 135804116066455)) (node (lf 1139548161054572732) (lf 14764703832) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1482909) (lf 138549404860480) (lf 1482909) (lf 1482909)) (node (lf 12416630936) (lf 13422755880) (lf 12416630936) (lf 12416630936)) (node (lf 1153045214564941984) (lf 14094426194) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522845) (lf 1044956066809086032) (lf 3522845) (lf 3522845))) (node (node (lf 103914654638221) (lf 112159850037264) (lf 103914654638221) (lf 103914654638221)) (node (lf 680003) (lf 131949449314348) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 107761266884616) (lf 7315742795) (lf 7315742795)) (lf 3277139))) (node (node (node (lf 7305658333200028598407) (lf 107212584779800) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129204361715851) (lf 981896879154085912) (lf 129204361715851) (lf 129204361715851)) (node (lf 100949364644900102929432590) (lf 13691191360) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577650871) (lf 12348751928) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956875) (lf 112163273687086) (lf 9731956875) (lf 9731956875)) (node (lf 12685090997) (lf 1080976071224852508) (lf 12685090997) (lf 12685090997)) (node (lf 121510733439179) (lf 8855419053356566134862) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105535) (lf 828755795293700138) (lf 2105535) (lf 2105535))) (node (node (lf 14429642887) (lf 113263389466702) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 131949449314344) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892547) (lf 1044926379995160614) (lf 1892547) (lf 1892547)) (lf 3457327)) (node (node (lf 1319067) (lf 123158725263376) (lf 1319067) (lf 1319067)) (node (lf 13758931077) (lf 1135006070465888308) (lf 13758931077) (lf 13758931077)) (node (lf 13429788193594314407980) (lf 74774039101448) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3162467)))) (node (node (node (node (lf 548869) (lf 3178869) (lf 548869) (lf 548869)) (node (lf 4362346521) (lf 9297861658262689251352) (lf 4362346521) (lf 4362346521)) (node (lf 110514274869385) (lf 1135006070466347060) (lf 110514274869385) (lf 110514274869385)) (node (lf 13577380161132323242088) (lf 828739302619283468) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 900799099506311300) (lf 112163273539612) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745419407) (lf 1134992876326158364) (lf 11745419407) (lf 11745419407)) (node (lf 16309215443) (lf 138552156946556) (lf 16309215443) (lf 16309215443)) (node (lf 16980599003) (lf 120959433146436) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731940489) (lf 981884785264377910) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 109962840096808) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853197) (lf 14966423564) (lf 14832853197) (lf 14832853197)) (node (lf 17249050849) (lf 1044936275599753272) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269787) (lf 123159664943190) (lf 1269787) (lf 1269787)) (node (lf 33538661785629) (lf 13422297132) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892455) (lf 1004423676336767044) (lf 1892455) (lf 1892455)) (lf 3440961))) (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 123155503218712) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206509478091) (lf 112162668806202) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846315731) (lf 11140956198) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624500363) (lf 15033720872) (lf 13624500363) (lf 13624500363)) (node (lf 92487031319405306755432466) (lf 810733702887145500) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134155184259268) (lf 138553499123836) (lf 134155184259268) (lf 134155184259268)) (node (lf 114852675792889672658288700) (lf 127556905664586) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1253523) (lf 13691543616) (lf 1253523) (lf 1253523)) (node (lf 66524816023605) (lf 123157785034792) (lf 66524816023605) (lf 66524816023605)) (node (lf 9298167940976811278492) (lf 13154902084) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3408145) (lf 990895278289256508) (lf 3408145) (lf 3408145))) (node (node (lf 10478164998020239958042) (lf 684626310882066448) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516143) (lf 15034056748) (lf 516143) (lf 516143)) (node (lf 66528037642281) (lf 1099000918718709842) (lf 66528037642281) (lf 66528037642281)) (lf 3195211))) (node (node (node (lf 2617319431) (lf 112163273441296) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999399) (lf 123155503382552) (lf 57728185999399) (lf 57728185999399)) (node (lf 121509793849485) (lf 13691846720) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980549813) (lf 108863597101106) (lf 16980549813) (lf 16980549813))) (node (node (lf 112710479126669) (lf 113262784528428) (lf 112710479126669) (lf 112710479126669)) (node (lf 64325524299827) (lf 1134992876326354972) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553853078) (lf 131956429389936) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1056879) (lf 127558113624156) (lf 1056879) (lf 1056879))) (node (node (lf 1677910035) (lf 113263121031246) (lf 1677910035) (lf 1677910035)) (node (lf 94905178124558541550665754) (lf 15034056744) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 14765514844) (lf 942181) (lf 942181)) (node (lf 3473695) (lf 1099005860212703312) (lf 3473695) (lf 3473695))) (node (node (lf 14832607389) (lf 109960826814480) (lf 14832607389) (lf 14832607389)) (node (lf 1728707) (lf 810743598491795502) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 9127526408) (lf 16040943787) (lf 16040943787)) (lf 3490135))) (node (node (node (lf 22541666164741) (lf 112160387129368) (lf 22541666164741) (lf 22541666164741)) (node (lf 1053937981793255562) (lf 1135019266484961304) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405532717199) (lf 123159127375936) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528306077753) (lf 134152767569976) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745222795) (lf 1080959579020197934) (lf 11745222795) (lf 11745222795)) (node (lf 1098981675520925874) (lf 8043708243428550230044) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 120410684874907) (lf 123159127720014) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056383) (lf 846770195682263082) (lf 2056383) (lf 2056383))) (node (node (lf 48929945346057) (lf 119860459233370) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738222026805) (lf 837768490630152236) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925283) (lf 1004410480989077554) (lf 1925283) (lf 1925283)) (lf 3309875)) (node (node (lf 1826977) (lf 963882480107700240) (lf 1826977) (lf 1826977)) (node (lf 12027664488512300269574) (lf 109963243356212) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584211047) (lf 93467883945996) (lf 7584211047) (lf 7584211047)) (lf 3309923)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 15100813469) (lf 83567179005976) (lf 15100813469) (lf 15100813469)) (node (lf 110514207752328) (lf 100063611715638) (lf 110514207752328) (lf 110514207752328)) (node (lf 17248952553) (lf 8117414146134136815628) (lf 17248952553) (lf 17248952553))) (node (node (lf 1138699) (lf 123156242333724) (lf 1138699) (lf 1138699)) (node (lf 1425552) (lf 112160655376412) (lf 1425552) (lf 1425552)) (node (lf 120410953375891) (lf 1080977173689270350) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846250203) (lf 111063962566726) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570453523) (lf 102265520652346) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 98960341893160) (lf 1515577) (lf 1515577)) (node (lf 121510733389981) (lf 12819185706) (lf 121510733389981) (lf 121510733389981)) (node (lf 3187075) (lf 9003056044246666379320) (lf 3187075) (lf 3187075))) (node (node (lf 10537361555) (lf 123159933378650) (lf 10537361555) (lf 10537361555)) (node (lf 103916399665309) (lf 131948912050220) (lf 103916399665309) (lf 103916399665309)) (node (lf 16040927463) (lf 1044943972181205062) (lf 16040927463) (lf 16040927463)) (lf 3547567))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 810731500105793560) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206375243915) (lf 1135009369000771642) (lf 129206375243915) (lf 129206375243915)) (node (lf 2007157) (lf 107763548586026) (lf 2007157) (lf 2007157))) (node (node (lf 24740957888523) (lf 138549404860456) (lf 24740957888523) (lf 24740957888523)) (node (lf 133602945179827) (lf 900822190524940316) (lf 133602945179827) (lf 133602945179827)) (node (lf 48934106587159) (lf 963883583645859918) (lf 48934106587159) (lf 48934106587159)) (node (lf 139105067049149) (lf 720976) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10537345157) (lf 117660831105088) (lf 10537345157) (lf 10537345157)) (node (lf 35737953443865) (lf 15032909864) (lf 35737953443865) (lf 35737953443865)) (node (lf 778319) (lf 13288333382) (lf 778319) (lf 778319)) (node (lf 3522833) (lf 990895279363031100) (lf 3522833) (lf 3522833))) (node (node (lf 10537361549) (lf 684626316250775568) (lf 10537361549) (lf 10537361549)) (node (lf 11806208975238779568160) (lf 123159127375916) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 132506789404873) (lf 1044956066809110620) (lf 132506789404873) (lf 132506789404873)) (lf 3211601))) (node (node (node (lf 10134560903) (lf 89620398571544) (lf 10134560903) (lf 10134560903)) (node (lf 1333122668064743432) (lf 112163609051160) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 112713499443340) (lf 131954818023488) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121147507) (lf 11946262578) (lf 8121147507) (lf 8121147507))) (node (node (lf 918813498284261508) (lf 15033983020) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11363716799950966136882) (lf 123158725361692) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 189121973370904) (lf 1135039061183922288) (lf 189121973370904) (lf 189121973370904)) (node (lf 974959) (lf 16375513196) (lf 974959) (lf 974959))) (node (node (lf 5838921751) (lf 15034024099) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393267) (lf 123159127375912) (lf 138001394393267) (lf 138001394393267)) (node (lf 106994141370981130044981282) (lf 15570108511) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 1099005860212736104) (lf 3326247) (lf 3326247))) (node (node (lf 270359) (lf 1008905282241593360) (lf 270359) (lf 270359)) (node (lf 1459221259480481796) (lf 6863008549512073887796) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1126030764498567338) (lf 134149546344456) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3277145))) (node (node (node (lf 9740061028098481635332) (lf 123156242300952) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59927477723179) (lf 8043744270026546003992) (lf 59927477723179) (lf 59927477723179)) (node (lf 1071978770998018190) (lf 131956428636224) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 113643749955258445950812216) (lf 12617121852) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892968591) (lf 107214463828020) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 9298239962830412316700) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 981902374564741206) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958111) (lf 846777892263657528) (lf 1958111) (lf 1958111))) (node (node (lf 10330573028833030774806) (lf 15034056899) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 33539064504365) (lf 123157382332460) (lf 33539064504365) (lf 33539064504365)) (node (lf 8929278100447367282850) (lf 101161445752888) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359031)) (node (node (lf 1826971) (lf 1135019265948090384) (lf 1826971) (lf 1826971)) (node (lf 127007486189767) (lf 112162266611764) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449731119) (lf 108861046964236) (lf 7449731119) (lf 7449731119)) (lf 3309929)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 1008894837687255184) (lf 1080947480969150488) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 127556839309448) (lf 123158994010166) (lf 127556839309448) (lf 127556839309448)) (node (lf 7852679219) (lf 103365233573926) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597722763) (lf 1134996726765027356) (lf 9597722763) (lf 9597722763)) (node (lf 16107552912) (lf 1080949679992438812) (lf 16107552912) (lf 16107552912)) (node (lf 1810643) (lf 1080981571735781462) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 120959567364166) (lf 2072701) (lf 2072701))) (node (node (lf 1728659) (lf 112162669617210) (lf 1728659) (lf 1728659)) (node (lf 35737953558569) (lf 98964099989544) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101304989) (lf 14966734898) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 891816087560699964) (lf 3350935) (lf 3350935))) (node (node (lf 12550627475) (lf 131956429054064) (lf 12550627475) (lf 12550627475)) (node (lf 103916332548252) (lf 117661166649388) (lf 103916332548252) (lf 103916332548252)) (node (lf 16040911047) (lf 122609103372362) (lf 16040911047) (lf 16040911047)) (lf 3260741))) (node (node (node (lf 1122437) (lf 878287698908119056) (lf 1122437) (lf 1122437)) (node (lf 127005875364007) (lf 810731503863889944) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314768011) (lf 123158994042938) (lf 129207314768011) (lf 129207314768011)) (node (lf 13724936103172250681444) (lf 11409227818) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9887652990688889487364) (lf 100066497314860) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 133603213631667) (lf 837755300651417628) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215052822) (lf 981902380201885782) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664395965) (lf 16375513168) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1253509) (lf 131952334995520) (lf 1253509) (lf 1253509)) (node (lf 101717107974297) (lf 13691846696) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827023) (lf 14966931530) (lf 1827023) (lf 1827023)) (node (lf 3490073) (lf 107759387934788) (lf 3490073) (lf 3490073))) (node (node (lf 121506572230797) (lf 918820095554453520) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705568800) (lf 1080983764853276716) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 128108541542600) (lf 91268592222216) (lf 128108541542600) (lf 128108541542600)) (lf 3342673))) (node (node (node (lf 13355835527) (lf 819744752580083736) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 109961364307992) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 117661435084864) (lf 1695823) (lf 1695823)) (node (lf 16577880279) (lf 108863999754296) (lf 16577880279) (lf 16577880279))) (node (node (lf 1171471) (lf 837765199141748782) (lf 1171471) (lf 1171471)) (node (lf 134702591025331) (lf 927853683893977116) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133398278219) (lf 8855401038958056620110) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105595) (lf 828753598149492774) (lf 2105595) (lf 2105595))) (node (node (lf 14429659287) (lf 131954818703472) (lf 14429659287) (lf 14429659287)) (node (lf 102816351084699) (lf 123159932780584) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 1826924) (lf 1876163) (lf 1876163)) (lf 3375405)) (node (node (lf 221199) (lf 123154966511632) (lf 221199) (lf 221199)) (node (lf 125907840344261) (lf 109963242897460) (lf 125907840344261) (lf 125907840344261)) (node (lf 68727060930605) (lf 828737105475076104) (lf 68727060930605) (lf 68727060930605)) (lf 3244381))) (node (node (node (lf 110510650499207) (lf 89620667007004) (lf 110510650499207) (lf 110510650499207)) (node (lf 11068532865973856059404) (lf 1135030261601239064) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 184723389923344) (lf 1135039055815114816) (lf 184723389923344) (lf 184723389923344)) (node (lf 2056315) (lf 127555966140476) (lf 2056315) (lf 2056315))) (node (node (lf 10035172900632860393480) (lf 123158390014004) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107859607) (lf 4295327784) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 131956428701808) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 891813888537444408) (lf 2105473) (lf 2105473))) (node (node (lf 10268893321) (lf 13691805816) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860077) (lf 112162400288812) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047258181) (lf 990896933999181884) (lf 7047258181) (lf 7047258181)) (lf 3522871)) (node (node (lf 1564815) (lf 1135030261064368144) (lf 1564815) (lf 1564815)) (node (lf 127008023109831) (lf 8043744285419708792884) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194287) (lf 127552744914956) (lf 16175194287) (lf 16175194287)) (lf 3244397))))) (node (node (node (node (node (lf 90117) (lf 3457393) (lf 90117) (lf 90117)) (node (lf 2214830097) (lf 918820096091324440) (lf 2214830097) (lf 2214830097)) (node (lf 8486466154191170060422) (lf 123157382889524) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040714415) (lf 6936804511016068513804) (lf 16040714415) (lf 16040714415))) (node (node (lf 110511187435657) (lf 107212853215260) (lf 110511187435657) (lf 110511187435657)) (node (lf 11745452199) (lf 112160655343644) (lf 11745452199) (lf 11745452199)) (node (lf 12470512451469747699730) (lf 15034056904) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255135803) (lf 13153992772) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956877) (lf 109964250497078) (lf 9731956877) (lf 9731956877)) (node (lf 135801968418967) (lf 15032746024) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709890977997) (lf 14966390792) (lf 123709890977997) (lf 123709890977997)) (node (lf 8658034753) (lf 1098979471933440056) (lf 8658034753) (lf 8658034753))) (node (node (lf 12416393353) (lf 123159128334414) (lf 12416393353) (lf 12416393353)) (node (lf 35738221912093) (lf 112162668757036) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638241477) (lf 1004418178778546244) (lf 15638241477) (lf 15638241477)) (lf 3350935))) (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 109961363685400) (lf 1400995) (lf 1400995)) (node (lf 12175328513094792527882) (lf 1080987068085960758) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443662515) (lf 11140792358) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624270987) (lf 13423108136) (lf 13624270987) (lf 13624270987)) (node (lf 63225475784723) (lf 900818891990007836) (lf 63225475784723) (lf 63225475784723)) (node (lf 1810629) (lf 1135026966287581274) (lf 1810629) (lf 1810629)) (node (lf 68727329235005) (lf 115462277578826) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161436819) (lf 102265521111098) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136281) (lf 100063611633704) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832738461) (lf 12617244732) (lf 14832738461) (lf 14832738461)) (node (lf 3178765) (lf 1044938474622943292) (lf 3178765) (lf 3178765))) (node (node (lf 8043618171440365453450) (lf 138553499082876) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532543) (lf 138551887888428) (lf 532543) (lf 532543)) (node (lf 1908841) (lf 1044950569250971730) (lf 1908841) (lf 1908841)) (lf 3227975))) (node (node (node (lf 1105927) (lf 107212047908880) (lf 1105927) (lf 1105927)) (node (lf 1035927981061849222) (lf 819738703118647320) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478159274122) (lf 1135030263882940474) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662517) (lf 101167015591986) (lf 16443662517) (lf 16443662517))) (node (node (lf 112709673787531) (lf 13691543596) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 123155771818012) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951430) (lf 123159933714522) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153060609204125884) (lf 15570108504) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1482885) (lf 138551552344128) (lf 1482885) (lf 1482885)) (node (lf 12416614552) (lf 138551887888424) (lf 12416614552) (lf 12416614552)) (node (lf 140752589668512) (lf 14966997074) (lf 140752589668512) (lf 140752589668512)) (node (lf 3359007) (lf 120953527566416) (lf 3359007) (lf 3359007))) (node (node (lf 121506840682637) (lf 123154966315024) (lf 121506840682637) (lf 121506840682637)) (node (lf 1614019) (lf 1135039055815114796) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 108860778528776) (lf 7315742763) (lf 7315742763)) (lf 3293523))) (node (node (node (lf 1122313) (lf 109964250251288) (lf 1122313) (lf 1122313)) (node (lf 129205167022219) (lf 123158993764376) (lf 129205167022219) (lf 129205167022219)) (node (lf 100949364644899552838074382) (lf 138552156323904) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1112522164304265398) (lf 120958627840056) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 9731956871) (lf 981880387217866798) (lf 9731956871) (lf 9731956871)) (node (lf 134702859493557) (lf 112160655999004) (lf 134702859493557) (lf 134702859493557)) (node (lf 138003542139083) (lf 981897976518230094) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056439) (lf 8560118005998136262698) (lf 2056439) (lf 2056439))) (node (node (lf 14429905047) (lf 117661435715670) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 138546787581992) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892515) (lf 122606687453222) (lf 1892515) (lf 1892515)) (lf 3506479)) (node (node (lf 1319063) (lf 1080973871396290576) (lf 1319063) (lf 1319063)) (node (lf 8412634141899923931268) (lf 112163609280564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13429788191944845590572) (lf 1098953083654373384) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3195235)))) (node (node (node (node (lf 90119) (lf 3228021) (lf 90119) (lf 90119)) (node (lf 4362346513) (lf 83565836828696) (lf 4362346513) (lf 4362346513)) (node (lf 128106595147913) (lf 109963377115190) (lf 128106595147913) (lf 128106595147913)) (node (lf 13577380161132323242064) (lf 8560117989505461846028) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 900803497552822404) (lf 927831143905607708) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040452263) (lf 810733698323677212) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 963883583377424462) (lf 14430134419) (lf 14430134419)) (node (lf 16980598971) (lf 127556503011396) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805715085) (lf 123157517459510) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925142) (lf 123156979630120) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353243) (lf 860288693293219852) (lf 16980353243) (lf 16980353243)) (node (lf 17248952545) (lf 8560280143281303289912) (lf 17248952545) (lf 17248952545))) (node (node (lf 3959660571) (lf 123159665205334) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810925) (lf 13690732588) (lf 68723570810925) (lf 68723570810925)) (node (lf 7047274567) (lf 107759388057668) (lf 7047274567) (lf 7047274567)) (lf 3473729))) (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 25841275035655) (lf 1080947480969183256) (lf 25841275035655) (lf 25841275035655)) (node (lf 113813212455051) (lf 123157785083962) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846315699) (lf 134151559610406) (lf 16846315699) (lf 16846315699))) (node (node (lf 7453250302387237781643) (lf 15033983016) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031319406406267060242) (lf 9297969746852769595420) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1761367) (lf 131954818089072) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672121417788) (lf 13556875338) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12147990675) (lf 13691805760) (lf 12147990675) (lf 12147990675)) (node (lf 31339638497305) (lf 1135009369000722472) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826911) (lf 13154115652) (lf 1826911) (lf 1826911)) (node (lf 3440913) (lf 1044938474623008828) (lf 3440913) (lf 3440913))) (node (node (lf 85837127663781805736280076) (lf 684626312492679184) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 131955086458924) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044900) (lf 120952655151192) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3244363))) (node (node (node (lf 4764803079) (lf 123156242235408) (lf 4764803079) (lf 4764803079)) (node (lf 57727112241161) (lf 1080947480969347096) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793800333) (lf 113263120072768) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443547829) (lf 111062620389426) (lf 16443547829) (lf 16443547829))) (node (node (lf 112710479093893) (lf 117658683621420) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325524332597) (lf 112163609083932) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798001593970114710) (lf 15034056824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056863) (lf 14764834908) (lf 1056863) (lf 1056863))) (node (node (lf 1677910023) (lf 117661167542358) (lf 1677910023) (lf 1677910023)) (node (lf 94905178124558541550600218) (lf 131955086458920) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 14764728412) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 134148204101712) (lf 3490079) (lf 3490079))) (node (node (lf 121508719730829) (lf 112159850070032) (lf 121508719730829) (lf 121508719730829)) (node (lf 1613893) (lf 112161863499822) (lf 1613893) (lf 1613893)) (node (lf 16846250187) (lf 120955406614536) (lf 16846250187) (lf 16846250187)) (lf 3178841))) (node (node (node (lf 22541666230281) (lf 112163273506840) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053944578863022218) (lf 7896134288639582126104) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998051014) (lf 981902372551442496) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528305946681) (lf 107764756545596) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13892706443) (lf 1135002774548742190) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 1008919576698273820) (lf 1499191) (lf 1499191)) (node (lf 138003407790235) (lf 1135030265225117774) (lf 138003407790235) (lf 138003407790235)) (node (lf 2023663) (lf 846777890921480248) (lf 2023663) (lf 2023663))) (node (node (lf 48930482233353) (lf 15034056739) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738222026797) (lf 98960341893164) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990851) (lf 1004411580500721714) (lf 1990851) (lf 1990851)) (lf 3391797)) (node (node (lf 1269911) (lf 981896878617214992) (lf 1269911) (lf 1269911)) (node (lf 12027736546106338197510) (lf 1135017069340753972) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211023) (lf 101164465455116) (lf 7584211023) (lf 7584211023)) (lf 3178857)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 10805780625) (lf 109961363652632) (lf 10805780625) (lf 10805780625)) (node (lf 1044945627757707400) (lf 1135007169977516086) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140753663541480) (lf 93469628776486) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 2885787659) (lf 123158389817372) (lf 2885787659) (lf 2885787659)) (node (lf 1966254) (lf 927827290380140572) (lf 1966254) (lf 1966254)) (node (lf 8929206034056095482002) (lf 113263120416846) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846250171) (lf 13288210502) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237139) (lf 107214866481210) (lf 1237139) (lf 1237139)) (node (lf 35737953558581) (lf 109963242799144) (lf 35737953558581) (lf 35737953558581)) (node (lf 139103053766813) (lf 11409285162) (lf 139103053766813) (lf 139103053766813)) (node (lf 3219847) (lf 1098979471933669432) (lf 3219847) (lf 3219847))) (node (node (lf 10537361547) (lf 123159933640794) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021045) (lf 8053588012) (lf 139100906021045) (lf 139100906021045)) (node (lf 16577798375) (lf 122608834936902) (lf 16577798375) (lf 16577798375)) (lf 3178821))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 900818891721572376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 123158725607482) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867123) (lf 108863060230186) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15944059559941) (lf 95668450738220) (lf 15944059559941) (lf 15944059559941)) (node (lf 102816485367955) (lf 918836589034422300) (lf 102816485367955) (lf 102816485367955)) (node (lf 65426915254295) (lf 981897982155374670) (lf 65426915254295) (lf 65426915254295)) (node (lf 141304224719069) (lf 14764703824) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12147990681) (lf 119859854393408) (lf 12147990681) (lf 12147990681)) (node (lf 66524816023593) (lf 131948912050216) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843423) (lf 14966898758) (lf 1843423) (lf 1843423)) (node (lf 3375385) (lf 9003002003250161090620) (lf 3375385) (lf 3375385))) (node (node (lf 12684861595) (lf 702640709660016656) (lf 12684861595) (lf 12684861595)) (node (lf 11806492703664705601592) (lf 123159664312364) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 132506789388489) (lf 122610311331932) (lf 132506789388489) (lf 132506789388489)) (lf 3244369))) (node (node (node (lf 11208302727) (lf 107212584615960) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 981894680130830360) (lf 1400875) (lf 1400875)) (node (lf 120960038027404) (lf 13422755904) (lf 120960038027404) (lf 120960038027404)) (node (lf 8121147479) (lf 134152364916786) (lf 8121147479) (lf 8121147479))) (node (node (lf 918820095555379338) (lf 10939727916) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1387172460931514421) (lf 1080973872201596956) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1549304248486510616) (lf 138552156323960) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 974943) (lf 6789167522324991524902) (lf 974943) (lf 974943))) (node (node (lf 10268893331) (lf 15034024131) (lf 10268893331) (lf 10268893331)) (node (lf 103916399583387) (lf 981902372551442472) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892581) (lf 15571083368) (lf 1892581) (lf 1892581)) (lf 3424553)) (node (node (lf 270351) (lf 810727105817378832) (lf 270351) (lf 270351)) (node (lf 1459221259480481796) (lf 819754092523339828) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930667) (lf 6789149491433807593480) (lf 68727060930667) (lf 68727060930667)) (lf 3391835))) (node (node (node (lf 9740061028098951421958) (lf 123158389784600) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 59926403964941) (lf 1008926173499703320) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092016033906830) (lf 15033368640) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 113643491687329514818043960) (lf 115461338054716) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1187857) (lf 109964250480692) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 1134992876326813724) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 9298140915524447191126) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958079) (lf 9002857885863061717048) (lf 1958079) (lf 1958079))) (node (node (lf 10330573028832560988168) (lf 131955086876784) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 33539064504349) (lf 98964099989548) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 122607895183416) (lf 1876069) (lf 1876069)) (lf 3408183)) (node (node (lf 1237135) (lf 1008923973939544080) (lf 1237135) (lf 1237135)) (node (lf 113812943986823) (lf 1135019268364009524) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175194347) (lf 111060070252556) (lf 16175194347) (lf 16175194347)) (lf 3342697)))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 83570937102360) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 112162400829494) (lf 1663051) (lf 1663051)) (node (lf 7718199347) (lf 107763280150566) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403029131) (lf 10939105320) (lf 10403029131) (lf 10403029131)) (node (lf 1966224) (lf 85769960390684) (lf 1966224) (lf 1966224)) (node (lf 16443400389) (lf 1135024767264325718) (lf 16443400389) (lf 16443400389)) (node (lf 68727732019261) (lf 127556637229126) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12013723795) (lf 927843788759089210) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558553) (lf 100059853537320) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218701) (lf 12819300408) (lf 139103322218701) (lf 139103322218701)) (node (lf 3178761) (lf 909830484728037436) (lf 3178761) (lf 3178761))) (node (node (lf 14698111123) (lf 131956429316208) (lf 14698111123) (lf 14698111123)) (node (lf 138551150198964) (lf 119860189937708) (lf 138551150198964) (lf 138551150198964)) (node (lf 16040911015) (lf 1099000918181838922) (lf 16040911015) (lf 16040911015)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 89619861700624) (lf 13221568645) (lf 13221568645)) (node (lf 127005875298439) (lf 819738699360550936) (lf 127005875298439) (lf 127005875298439)) (node (lf 8634058124478226456770) (lf 1135019268766662714) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 112434676557187077582389300) (lf 120957688315946) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9887652997286160605194) (lf 102265520603180) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 6863008549520194945170) (lf 9297996768450533867548) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038389123694614) (lf 123159665279062) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153060609606975708) (lf 14093582418) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1482905) (lf 131954482479168) (lf 1482905) (lf 1482905)) (node (lf 101717040857240) (lf 113263120072744) (lf 101717040857240) (lf 101717040857240)) (node (lf 140752589668572) (lf 1564752) (lf 140752589668572) (lf 140752589668572)) (node (lf 3375389) (lf 1098986069003206724) (lf 3375389) (lf 3375389))) (node (node (lf 10805813389) (lf 1008892088101863440) (lf 10805813389) (lf 10805813389)) (node (lf 565315) (lf 131956428636204) (lf 565315) (lf 565315)) (node (lf 131957033582792) (lf 93467615510536) (lf 131957033582792) (lf 131957033582792)) (lf 3162451))) (node (node (node (lf 11208417415) (lf 878301993096364056) (lf 11208417415) (lf 11208417415)) (node (lf 90068884532267569981440010) (lf 1135017067461705752) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535523139655) (lf 119860458373184) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880247) (lf 111063023042616) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154255887) (lf 95668450885678) (lf 3154255887) (lf 3154255887)) (node (lf 12685058227) (lf 963882480913006620) (lf 12685058227) (lf 12685058227)) (node (lf 67626072694811) (lf 963883578008715342) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105591) (lf 846767996659007526) (lf 2105591) (lf 2105591))) (node (node (lf 12282159251) (lf 13423370360) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109979) (lf 131956428636200) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876131) (lf 16376127604) (lf 1876131) (lf 1876131)) (lf 3457325)) (node (node (lf 778267) (lf 79172890787856) (lf 778267) (lf 778267)) (node (lf 15369576645) (lf 112162266153012) (lf 15369576645) (lf 15369576645)) (node (lf 13429788193594314408036) (lf 9002839845076273135624) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277149))) (node (node (node (lf 110511187370119) (lf 783715955829489692) (lf 110511187370119) (lf 110511187370119)) (node (lf 1351139265865949196) (lf 1080947481506611224) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1513271052884099088) (lf 138546787582016) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8389615731) (lf 12617351228) (lf 8389615731) (lf 8389615731))) (node (node (lf 10035389073414974177288) (lf 837769597188259894) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135802102669479) (lf 13422133288) (lf 135802102669479) (lf 135802102669479)) (node (lf 191323345494106) (lf 1135039062526099568) (lf 191323345494106) (lf 191323345494106)) (node (lf 8658067577) (lf 909828287046959160) (lf 8658067577) (lf 8658067577))) (node (node (lf 12416393367) (lf 138552156643452) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860061) (lf 123157516566572) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852630117) (lf 105015977803836) (lf 7852630117) (lf 7852630117)) (lf 3359035)) (node (node (lf 1826959) (lf 702645107438092312) (lf 1826959) (lf 1826959)) (node (lf 118211393151111) (lf 1008923976355463220) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943823) (lf 9396125708) (lf 16040943823) (lf 16040943823)) (lf 3260781))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (node (lf 4362346525) (lf 1008892088638734360) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 1135030263480287284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974385) (lf 7305739392490930634764) (lf 1974385) (lf 1974385))) (node (node (lf 684626317392527492) (lf 109964250284060) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745452175) (lf 123155771621404) (lf 11745452175) (lf 11745452175)) (node (lf 12470512453668770955282) (lf 131955087179888) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980599027) (lf 115461874925636) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731956873) (lf 112162401181750) (lf 9731956873) (lf 9731956873)) (node (lf 135801968320663) (lf 8053424168) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103322218715) (lf 12818939916) (lf 139103322218715) (lf 139103322218715)) (node (lf 8657969217) (lf 945857084065988664) (lf 8657969217) (lf 8657969217))) (node (node (lf 101715631349897) (lf 981902377450422358) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723839311917) (lf 123157785034796) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443547845) (lf 107758515585092) (lf 16443547845) (lf 16443547845)) (lf 3375425))) (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 112160386940952) (lf 1466531) (lf 1466531)) (node (lf 12175328519691862294538) (lf 123157517107254) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880275) (lf 120957419880486) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476885643) (lf 13423370280) (lf 11476885643) (lf 11476885643)) (node (lf 92487031319406406334308386) (lf 918833290499489820) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 2007261) (lf 131956429357168) (lf 2007261) (lf 2007261)) (node (lf 68726792364093) (lf 13556711498) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537345171) (lf 1135009371618508858) (lf 10537345171) (lf 10537345171)) (node (lf 35737953542185) (lf 102258876825640) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353181) (lf 14966816828) (lf 16980353181) (lf 16980353181)) (node (lf 3293453) (lf 103361341423676) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 1135039058432458864) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 117661435084844) (lf 516155) (lf 516155)) (node (lf 66528037642343) (lf 115455969452114) (lf 66528037642343) (lf 66528037642343)) (lf 3260743))) (node (node (node (lf 1006706695) (lf 109964250185744) (lf 1006706695) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 109961363849240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849541) (lf 9298239979323086733370) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980549861) (lf 103366038880306) (lf 16980549861) (lf 16980549861))) (node (node (lf 86321394720901) (lf 13691805740) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538930286643) (lf 1080949679992602652) (lf 33538930286643) (lf 33538930286643)) (node (lf 999917328870719638) (lf 1080983771027472474) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1056891) (lf 884824) (lf 1056891) (lf 1056891))) (node (node (lf 810733705035399300) (lf 13691846819) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1531963) (lf 113263388508200) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 1564760) (lf 843877) (lf 843877)) (node (lf 3408159) (lf 1098999263142838352) (lf 3408159) (lf 3408159))) (node (node (lf 12684861581) (lf 79172890591248) (lf 12684861581) (lf 12684861581)) (node (lf 1630403) (lf 138546787581996) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 111059801817096) (lf 7181262891) (lf 7181262891)) (lf 3359063))) (node (node (node (lf 22541666164743) (lf 112160386867224) (lf 22541666164743) (lf 22541666164743)) (node (lf 837765199679471754) (lf 1080976070956417048) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532717255) (lf 963883575726948416) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528440393833) (lf 127555697705016) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11745239183) (lf 123156980588590) (lf 11745239183) (lf 11745239183)) (node (lf 16443187381) (lf 1135019266753396764) (lf 16443187381) (lf 16443187381)) (node (lf 121510733373595) (lf 9298140911126400680014) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056431) (lf 828755797172748330) (lf 2056431) (lf 2056431))) (node (node (lf 7896026202252887867526) (lf 117661435977814) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227823600260169882) (lf 112161863352364) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 1099000915765919782) (lf 1990891) (lf 1990891)) (lf 3522863)) (node (node (lf 1319055) (lf 109960827437072) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 981894682009878580) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314358828) (lf 1098953083654602760) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3228003)))) (node (node (node (node (lf 155659) (lf 3277173) (lf 155659) (lf 155659)) (node (lf 10805813401) (lf 810731499300388888) (lf 10805813401) (lf 10805813401)) (node (lf 128106595131529) (lf 112162400370742) (lf 128106595131529) (lf 128106595131529)) (node (lf 13577380161132323209296) (lf 828739304498331660) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 900803498022609030) (lf 963877533110681628) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8781505959233624260750) (lf 85766202294300) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309248211) (lf 981897981886939214) (lf 16309248211) (lf 16309248211)) (node (lf 16846315739) (lf 13154222148) (lf 16846315739) (lf 16846315739))) (node (node (lf 10805715081) (lf 123158390030390) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651826838) (lf 819754091852234792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853149) (lf 12819152934) (lf 14832853149) (lf 14832853149)) (node (lf 141304157569248) (lf 9003002001051137835064) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 6107144219) (lf 117660831383638) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810909) (lf 117653516058668) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047274535) (lf 945864779774967878) (lf 7047274535) (lf 7047274535)) (lf 3506497))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239321546759) (lf 83570937135128) (lf 30239321546759) (lf 30239321546759)) (node (lf 129207314784459) (lf 1080966172667019322) (lf 129207314784459) (lf 129207314784459)) (node (lf 16309182643) (lf 101166478721066) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155085) (lf 10939727912) (lf 1155085) (lf 1155085)) (node (lf 102816619602099) (lf 918834390011133980) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106587207) (lf 1135039060915486832) (lf 48934106587207) (lf 48934106587207)) (node (lf 139105067245789) (lf 134153975529546) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1286291) (lf 113260637044800) (lf 1286291) (lf 1286291)) (node (lf 66524279119913) (lf 13422297128) (lf 66524279119913) (lf 66524279119913)) (node (lf 778331) (lf 14966882372) (lf 778331) (lf 778331)) (node (lf 3457297) (lf 103361341489212) (lf 3457297) (lf 3457297))) (node (node (lf 10478164998020038606860) (lf 918817896531165200) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564855) (lf 13691191340) (lf 1564855) (lf 1564855)) (node (lf 13282160193960349040680) (lf 7248535640) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3490127))) (node (node (node (lf 4765048839) (lf 123158389719056) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999369) (lf 83570937298968) (lf 57728185999369) (lf 57728185999369)) (node (lf 120960038027460) (lf 119860189937728) (lf 120960038027460) (lf 120960038027460)) (node (lf 1135041812513980596) (lf 11946033202) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 702640716170477700) (lf 119857706909740) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1387141674337476658) (lf 927851484870721564) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 66526426882073) (lf 138553499156604) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007727) (lf 15570141288) (lf 1007727) (lf 1007727))) (node (node (lf 3691192343) (lf 119860190535770) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648939) (lf 13691191336) (lf 103916399648939) (lf 103916399648939)) (node (lf 942183) (lf 14967079004) (lf 942183) (lf 942183)) (node (lf 3522847) (lf 127550597431384) (lf 3522847) (lf 3522847))) (node (node (lf 8117414157133615939724) (lf 123154966347792) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 178127595151426) (lf 123158725509166) (lf 178127595151426) (lf 178127595151426)) (node (lf 16846250155) (lf 127552476479496) (lf 16846250155) (lf 16846250155)) (lf 3211609))) (node (node (node (lf 9739988966106397196292) (lf 963859940656201752) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8633913991695749628042) (lf 8043708241229526974488) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 999912930287337614) (lf 123159664312384) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66527500640313) (lf 108864268189756) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11745222791) (lf 819754099167117364) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796967) (lf 8043744272225569259548) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 1008926177660452950) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023647) (lf 8117414170323392626744) (lf 2023647) (lf 2023647))) (node (node (lf 48932092846089) (lf 15034056867) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738222026781) (lf 109963242799148) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990819) (lf 1004418177570586674) (lf 1990819) (lf 1990819)) (lf 3424565)) (node (node (lf 1269903) (lf 123158993698832) (lf 1269903) (lf 1269903)) (node (lf 12027736550504384708614) (lf 963882482523619380) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584210991) (lf 103363488743436) (lf 7584210991) (lf 7584210991)) (lf 3211625)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 15100813465) (lf 112160386908184) (lf 15100813465) (lf 15100813465)) (node (lf 1044945627757707400) (lf 123158725574710) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1990771) (lf 97867675353126) (lf 1990771) (lf 1990771))) (node (node (lf 5033271307) (lf 1080953531236483100) (lf 5033271307) (lf 5033271307)) (node (lf 16107552912) (lf 963856087935975452) (lf 16107552912) (lf 16107552912)) (node (lf 14832787653) (lf 981902379933450326) (lf 14832787653) (lf 14832787653)) (node (lf 16846119099) (lf 115462009143366) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269907) (lf 109963646361658) (lf 1269907) (lf 1269907)) (node (lf 31339772813353) (lf 112162266054696) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305037) (lf 14966669354) (lf 15101305037) (lf 15101305037)) (node (lf 3285391) (lf 8117450201319434911804) (lf 3285391) (lf 3285391))) (node (node (lf 12550643867) (lf 1080983768276009050) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021021) (lf 138546787123244) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638257863) (lf 1099000917913403462) (lf 15638257863) (lf 15638257863)) (lf 3195205))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 918833290231054360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416439435) (lf 1080973874214862906) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528306159669) (lf 111062083518506) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 24740957921293) (lf 98966985670700) (lf 24740957921293) (lf 24740957921293)) (node (lf 133603213615283) (lf 1008908581581832220) (lf 133603213615283) (lf 133603213615283)) (node (lf 103367511432038939215151174) (lf 123159128408142) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141304224719037) (lf 15570108496) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1286297) (lf 15033720896) (lf 1286297) (lf 1286297)) (node (lf 66524816023577) (lf 8053588008) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 13557555274) (lf 1827035) (lf 1827035)) (node (lf 3408153) (lf 1044938474891575356) (lf 3408153) (lf 3408153))) (node (node (lf 14832345243) (lf 702640711002193936) (lf 14832345243) (lf 14832345243)) (node (lf 96718788228421268288241696) (lf 1080981565829988396) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131957033582820) (lf 127550597431391) (lf 131957033582820) (lf 131957033582820)) (lf 3260753))) (node (node (node (lf 13355786375) (lf 810737553325326360) (lf 13355786375) (lf 13355786375)) (node (lf 32438747504683) (lf 123158725328920) (lf 32438747504683) (lf 32438747504683)) (node (lf 990904631520952460) (lf 138551887888448) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121147447) (lf 103366441533496) (lf 8121147447) (lf 8121147447))) (node (node (lf 918820095354028164) (lf 138549404860460) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 103916265447603) (lf 109961632743452) (lf 103916265447603) (lf 103916265447603)) (node (lf 189124053770264) (lf 8043744299713359953998) (lf 189124053770264) (lf 189124053770264)) (node (lf 909407) (lf 7453313359374526644262) (lf 909407) (lf 909407))) (node (node (lf 10268893319) (lf 131954818023459) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393259) (lf 123159664312360) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925349) (lf 1564780) (lf 1925349) (lf 1925349)) (lf 3457321)) (node (node (lf 516129) (lf 109960826978320) (lf 516129) (lf 516129)) (node (lf 1459221259480481796) (lf 837768494790950964) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129722712109) (lf 7231952413996934955016) (lf 62129722712109) (lf 62129722712109)) (lf 3490139))) (node (node (node (lf 9740061028098951421956) (lf 107212585238552) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 59927477723149) (lf 1080987066072694808) (lf 59927477723149) (lf 59927477723149)) (node (lf 62127843434513) (lf 138553498501184) (lf 62127843434513) (lf 62127843434513)) (node (lf 113643749955258445145505848) (lf 12617187388) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 44531361898505) (lf 112163273736244) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107957911) (lf 98959536521256) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 1080987070233444438) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1827007) (lf 882806687403638840) (lf 1827007) (lf 1827007))) (node (node (lf 84628054252200188107210760) (lf 131955087138928) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723570860085) (lf 1135006070465789996) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315726437) (lf 1004418177973239864) (lf 7315726437) (lf 7315726437)) (lf 3424567)) (node (node (lf 1564823) (lf 1080987065535823888) (lf 1564823) (lf 1564823)) (node (lf 127008023060679) (lf 1008919578308886580) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194343) (lf 9395896332) (lf 16175194343) (lf 16175194343)) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 1134990677302902808) (lf 352291) (lf 352291)) (node (lf 58829979639883) (lf 1008919578443104310) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577896691) (lf 108862791794726) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476770955) (lf 100066497314856) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 1134992876326191132) (lf 1466419) (lf 1466419)) (node (lf 1728709) (lf 123159933681754) (lf 1728709) (lf 1728709)) (node (lf 70926889492541) (lf 13288439878) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14161207443) (lf 981886984287633466) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 109963377033256) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709890863261) (lf 14966784056) (lf 123709890863261) (lf 123709890863261)) (node (lf 3211529) (lf 909830486070214716) (lf 3211529) (lf 3211529))) (node (node (lf 12550627467) (lf 15033720952) (lf 12550627467) (lf 12550627467)) (node (lf 1135011022429913244) (lf 15034023980) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16577781959) (lf 115455096979538) (lf 16577781959) (lf 16577781959)) (lf 3342661))) (node (node (node (lf 1155205) (lf 783715955024183312) (lf 1155205) (lf 1155205)) (node (lf 819750800901554310) (lf 900819991233216536) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8043708269824413548682) (lf 1008919578711539770) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13724918087124272316468) (lf 127554758180906) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9887652997285959254020) (lf 10939269164) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8929043885775664726162) (lf 109961632284700) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164807) (lf 1080981572004216918) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609606975676) (lf 127557442535506) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12147990661) (lf 10939727936) (lf 12147990661) (lf 12147990661)) (node (lf 12416630964) (lf 119860189937704) (lf 12416630964) (lf 12416630964)) (node (lf 123709958095008) (lf 778320) (lf 123709958095008) (lf 123709958095008)) (node (lf 3391773) (lf 127550328864848) (lf 3391773) (lf 3391773))) (node (node (lf 12684894365) (lf 79167790317584) (lf 12684894365) (lf 12684894365)) (node (lf 581699) (lf 15033368620) (lf 581699) (lf 581699)) (node (lf 131957033566408) (lf 101164197019656) (lf 131957033566408) (lf 131957033566408)) (lf 3195219))) (node (node (node (lf 13355901063) (lf 837759151089598488) (lf 13355901063) (lf 13355901063)) (node (lf 102816082649227) (lf 927853683625541656) (lf 102816082649227) (lf 102816082649227)) (node (lf 61028331806795) (lf 15034056768) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577781975) (lf 12348686392) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301739535) (lf 107214061174830) (lf 5301739535) (lf 5301739535)) (node (lf 134702859460787) (lf 981896879422521372) (lf 134702859460787) (lf 134702859460787)) (node (lf 104576584825608357357961242) (lf 9298122896727891165262) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 6936804527508742930474) (lf 2105583) (lf 2105583))) (node (node (lf 14429642899) (lf 138551888470140) (lf 14429642899) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 15033368616) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925351) (lf 16375513183) (lf 1925351) (lf 1925351)) (lf 3359023)) (node (node (lf 778263) (lf 112163608985616) (lf 778263) (lf 778263)) (node (lf 13490495621) (lf 123157382430772) (lf 13490495621) (lf 13490495621)) (node (lf 110016824881924623630630956) (lf 846751502105542664) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3318163))) (node (node (node (lf 84122371432581) (lf 819744752848519196) (lf 84122371432581) (lf 84122371432581)) (node (lf 1433647) (lf 85764860084252) (lf 1433647) (lf 1433647)) (node (lf 184725470322704) (lf 113263389507662) (lf 184725470322704) (lf 184725470322704)) (node (lf 8389615723) (lf 134153036005436) (lf 8389615723) (lf 8389615723))) (node (node (lf 10035389081661512728588) (lf 100066497396790) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 135802102669463) (lf 13690568744) (lf 135802102669463) (lf 135802102669463)) (node (lf 1567320846287716380) (lf 138553498501240) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8658067569) (lf 101160975990840) (lf 8658067569) (lf 8658067569))) (node (node (lf 101715094462601) (lf 138552156905596) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738221977645) (lf 100063611633708) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315693637) (lf 1098983325056270396) (lf 7315693637) (lf 7315693637)) (lf 3391803)) (node (node (lf 8191210140627507527822) (lf 702645107706527768) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489772093634) (lf 1008926175378751540) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943791) (lf 134149814779916) (lf 16040943791) (lf 16040943791)) (lf 3309933))))) (node (node (node (node (node (lf 286725) (lf 3539313) (lf 286725) (lf 286725)) (node (lf 2214797329) (lf 702645112806801432) (lf 2214797329) (lf 2214797329)) (node (lf 128106595147973) (lf 1080962874669400116) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722695761) (lf 7453313345080875483148) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7379382255801213173892) (lf 112161126055964) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040452267) (lf 85769960357916) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 13691846776) (lf 14698602707) (lf 14698602707)) (node (lf 16980599019) (lf 13154058308) (lf 16980599019) (lf 16980599019))) (node (node (lf 88520417976457) (lf 112163273752630) (lf 88520417976457) (lf 88520417976457)) (node (lf 7010591510958326464662) (lf 138546786959400) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890977949) (lf 9396019212) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050865) (lf 990893079266000952) (lf 17249050865) (lf 17249050865))) (node (node (lf 828750302635278472) (lf 981902379597906006) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723839311901) (lf 1135009369000722476) (lf 68723839311901) (lf 68723839311901)) (node (lf 134155989721284) (lf 122608700555332) (lf 134155989721284) (lf 134155989721284)) (lf 3408193))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 981868287690637336) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 109963645550650) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577880243) (lf 127554489745446) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624369291) (lf 13691543592) (lf 13624369291) (lf 13624369291)) (node (lf 92487031301390908245950482) (lf 1008905283046899740) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2007237) (lf 15034024056) (lf 2007237) (lf 2007237)) (node (lf 114852675792889672658419772) (lf 120959835799626) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12147957907) (lf 13423370304) (lf 12147957907) (lf 12147957907)) (node (lf 35737953542169) (lf 109963645501480) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103053652125) (lf 13153894463) (lf 139103053652125) (lf 139103053652125)) (node (lf 3326221) (lf 1098981670956695612) (lf 3326221) (lf 3326221))) (node (node (lf 10478020867438799962124) (lf 5756068777307456864272) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 516151) (lf 119860458373164) (lf 516151) (lf 516151)) (node (lf 66528037642341) (lf 122609640243282) (lf 66528037642341) (lf 66528037642341)) (lf 3162443))) (node (node (node (lf 1543577607) (lf 112161125957648) (lf 1543577607) (lf 1543577607)) (node (lf 31338833174537) (lf 112160387104792) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713566560397) (lf 1135009369001230394) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104664461493) (lf 107764085456946) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 112709673787525) (lf 113260637044780) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325255864371) (lf 85769960554524) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553951382) (lf 119860458618970) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1056887) (lf 16375513176) (lf 1056887) (lf 1056887))) (node (node (lf 1237015) (lf 13691846851) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 117661435084840) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 1826904) (lf 876645) (lf 876645)) (node (lf 3440927) (lf 127550597431376) (lf 3440927) (lf 3440927))) (node (node (lf 14832345229) (lf 79169132527632) (lf 14832345229) (lf 14832345229)) (node (lf 1663171) (lf 6862999539014284247086) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 9127460872) (lf 16040943819) (lf 16040943819)) (lf 3424599))) (node (node (node (lf 22541129293829) (lf 112161126023192) (lf 22541129293829) (lf 22541129293829)) (node (lf 1053944579064422562) (lf 112160387563544) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 113813078204559) (lf 981897974504865856) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306077785) (lf 12348915768) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13892722831) (lf 123158389964846) (lf 13892722831) (lf 13892722831)) (node (lf 16443220149) (lf 7896134290838605381660) (lf 16443220149) (lf 16443220149)) (node (lf 138003407855819) (lf 1080987069696573518) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056415) (lf 846770194340085802) (lf 2056415) (lf 2056415))) (node (node (lf 1253401) (lf 119860458971226) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 123156979630124) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 860288695306485802) (lf 1925315) (lf 1925315)) (lf 3162419)) (node (node (lf 1564833) (lf 1135017066924834832) (lf 1564833) (lf 1564833)) (node (lf 12027736550504854511682) (lf 123158725558324) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1957999) (lf 91268860657676) (lf 1957999) (lf 1957999)) (lf 3260771)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 819738698689347608) (lf 10805813393) (lf 10805813393)) (node (lf 127556839325892) (lf 123157516648502) (lf 127556839325892) (lf 127556839325892)) (node (lf 16175194345) (lf 846753701128798220) (lf 16175194345) (lf 16175194345))) (node (node (lf 900803498022609028) (lf 981874339434151964) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16174669969) (lf 109961632120860) (lf 16174669969) (lf 16174669969)) (node (lf 14698569875) (lf 123159128375374) (lf 14698569875) (lf 14698569875)) (node (lf 16846315707) (lf 134153572876356) (lf 16846315707) (lf 16846315707))) (node (node (lf 720655664502898824) (lf 1135007172595253302) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653868811560468630) (lf 837768490630152232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766861) (lf 14966636582) (lf 139103053766861) (lf 139103053766861)) (node (lf 3162371) (lf 1044936275868319800) (lf 3162371) (lf 3162371))) (node (node (lf 6107389979) (lf 1135024766928781398) (lf 6107389979) (lf 6107389979)) (node (lf 68723570745373) (lf 15032909868) (lf 68723570745373) (lf 68723570745373)) (node (lf 6912794663) (lf 990900776048754758) (lf 6912794663) (lf 6912794663)) (lf 3522881))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 1134990677302935576) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410282221707) (lf 102262634971194) (lf 120410282221707) (lf 120410282221707)) (node (lf 9224480056519836713138) (lf 103365502009386) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944059559947) (lf 13087211560) (lf 15944059559947) (lf 15944059559947)) (node (lf 100617462112403) (lf 837755296893321244) (lf 100617462112403) (lf 100617462112403)) (node (lf 65426915254355) (lf 138551887888504) (lf 65426915254355) (lf 65426915254355)) (node (lf 139105067245757) (lf 14093533264) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1482899) (lf 113262784528448) (lf 1482899) (lf 1482899)) (node (lf 66524279119897) (lf 13690732584) (lf 66524279119897) (lf 66524279119897)) (node (lf 778327) (lf 13289119814) (lf 778327) (lf 778327)) (node (lf 3490065) (lf 1098981670956761148) (lf 3490065) (lf 3490065))) (node (node (lf 10478164998020239958028) (lf 1008889889078575120) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564847) (lf 138552156323884) (lf 1564847) (lf 1564847)) (node (lf 13282196222757368004648) (lf 14966161496) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3178833))) (node (node (node (lf 9597689991) (lf 107212584583192) (lf 9597689991) (lf 9597689991)) (node (lf 1333122668064743462) (lf 1134990677303099416) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 990904631520952460) (lf 15034024000) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023543) (lf 11946098738) (lf 2023543) (lf 2023543))) (node (node (lf 7526974222789667537028) (lf 15033720876) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11363716799950966136882) (lf 981894680399265820) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 189124053770326) (lf 131955086524528) (lf 189124053770326) (lf 189124053770326)) (node (lf 1007711) (lf 134155988795496) (lf 1007711) (lf 1007711))) (node (node (lf 5838675991) (lf 119860190797914) (lf 5838675991) (lf 5838675991)) (node (lf 103916399648923) (lf 138552156323880) (lf 103916399648923) (lf 103916399648923)) (node (lf 942187) (lf 15570821224) (lf 942187) (lf 942187)) (node (lf 3162407) (lf 134148204101720) (lf 3162407) (lf 3162407))) (node (node (lf 270363) (lf 1134986279256424464) (lf 270363) (lf 270363)) (node (lf 178125514752004) (lf 1080973873409556526) (lf 178125514752004) (lf 178125514752004)) (node (lf 15772246187) (lf 9127690248) (lf 15772246187) (lf 15772246187)) (lf 3227993))) (node (node (node (lf 9740061023700435124228) (lf 963877532842246168) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33538124898317) (lf 1008919576429838360) (lf 33538124898317) (lf 33538124898317)) (node (lf 1071978770998050958) (lf 117655797940288) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 113643749955258445950943288) (lf 111063291478076) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13892706439) (lf 98966985769012) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 1135030261869674524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 8855419057754612645974) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023615) (lf 8560136028093227171896) (lf 2023615) (lf 2023615))) (node (node (lf 10330428900450345598984) (lf 15034056771) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723839311931) (lf 112162266054700) (lf 68723839311931) (lf 68723839311931)) (node (lf 1597603) (lf 1099000916571226162) (lf 1597603) (lf 1597603)) (lf 3473717)) (node (node (lf 1564827) (lf 112159850692624) (lf 1564827) (lf 1564827)) (node (lf 118211393167559) (lf 123158993993780) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449960527) (lf 107761535320076) (lf 7449960527) (lf 7449960527)) (lf 3260777)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 15100813457) (lf 123155503185944) (lf 15100813457) (lf 15100813457)) (node (lf 127556839325832) (lf 109963377573942) (lf 127556839325832) (lf 127556839325832)) (node (lf 7852679251) (lf 101166210285606) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033517067) (lf 107212853674012) (lf 5033517067) (lf 5033517067)) (node (lf 16107552912) (lf 123155771654172) (lf 16107552912) (lf 16107552912)) (node (lf 16443482323) (lf 123159665246294) (lf 16443482323) (lf 16443482323)) (node (lf 9298289549712696230074) (lf 13288276038) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1466515) (lf 109964250529850) (lf 1466515) (lf 1466515)) (node (lf 66524279136309) (lf 123157382332456) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980386013) (lf 12819251250) (lf 16980386013) (lf 16980386013)) (node (lf 3293443) (lf 891816086218522684) (lf 3293443) (lf 3293443))) (node (node (lf 14698127515) (lf 1135026963804553306) (lf 14698127515) (lf 14698127515)) (node (lf 139100905971869) (lf 13691846700) (lf 139100905971869) (lf 139100905971869)) (node (lf 15638257831) (lf 122609103208522) (lf 15638257831) (lf 15638257831)) (lf 3227973))) (node (node (node (lf 9463472261) (lf 734172510832263184) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360903) (lf 1008905282778464280) (lf 100617059360903) (lf 100617059360903)) (node (lf 129206509461643) (lf 1135017069743407162) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727597867061) (lf 11409162282) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9887580933094851559428) (lf 107214463729708) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816619585683) (lf 8855274910680699322396) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215151126) (lf 113263388852302) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224522429) (lf 884816) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12147957893) (lf 15033983040) (lf 12147957893) (lf 12147957893)) (node (lf 66524279021593) (lf 138546787123240) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827031) (lf 13556768842) (lf 1827031) (lf 1827031)) (node (lf 3424537) (lf 9003056046445689634876) (lf 3424537) (lf 3424537))) (node (node (lf 103914386186381) (lf 900805697044971536) (lf 103914386186381) (lf 103914386186381)) (node (lf 11806492703664705601568) (lf 123159932780588) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1080992019110461640) (lf 76974940848136) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3293521))) (node (node (node (lf 11208351879) (lf 878300893584719896) (lf 11208351879) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 1080973871933161496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120960037978252) (lf 113263388508224) (lf 120960037978252) (lf 120960037978252)) (node (lf 7986667575) (lf 107764488110136) (lf 7986667575) (lf 7986667575))) (node (node (lf 918820095555379332) (lf 810743601377476654) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416622771) (lf 1135017067730141212) (lf 12416622771) (lf 12416622771)) (node (lf 1794139) (lf 1008923978100293710) (lf 1794139) (lf 1794139)) (node (lf 115457138689183988937637950) (lf 8560118003799113007142) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282175639) (lf 131954818023491) (lf 12282175639) (lf 12282175639)) (node (lf 138001394393243) (lf 117655797940264) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990885) (lf 884831) (lf 1990885) (lf 1990885)) (lf 3162411)) (node (node (lf 778273) (lf 112159850233872) (lf 778273) (lf 778273)) (node (lf 13758963909) (lf 9297996781644673400884) (lf 13758963909) (lf 13758963909)) (node (lf 62129722662957) (lf 828737103596027912) (lf 62129722662957) (lf 62129722662957)) (lf 3539291))) (node (node (node (lf 84122371432583) (lf 89620666974236) (lf 84122371432583) (lf 84122371432583)) (node (lf 1351112876580225036) (lf 123155503841304) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 184725470322766) (lf 131949449314368) (lf 184725470322766) (lf 184725470322766)) (node (lf 113643749955257345633878072) (lf 120958896275516) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 44531361882121) (lf 123157383241780) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669491) (lf 100059182366760) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 1135030265761988694) (lf 1810525) (lf 1810525)) (node (lf 9445859000902036996286) (lf 8560172056890246201400) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10330573028833030774792) (lf 13691543672) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 33539064438813) (lf 100059853537324) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852597349) (lf 122607895412792) (lf 7852597349) (lf 7852597349)) (lf 3473719)) (node (node (lf 1826967) (lf 123154966970384) (lf 1826967) (lf 1826967)) (node (lf 118210990497927) (lf 927840487338524724) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194319) (lf 9395961868) (lf 16175194319) (lf 16175194319)) (lf 3195245)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 417827) (lf 810731499300421656) (lf 417827) (lf 417827)) (node (lf 12175328519692063694914) (lf 8043744286519220420662) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846332147) (lf 111061815083046) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624254603) (lf 10939269160) (lf 13624254603) (lf 13624254603)) (node (lf 32439284441139) (lf 6862999529118679597084) (lf 32439284441139) (lf 32439284441139)) (node (lf 2007251) (lf 1080983770759037018) (lf 2007251) (lf 2007251)) (node (lf 68727329366109) (lf 134153707094086) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013756563) (lf 123157785894970) (lf 12013756563) (lf 12013756563)) (node (lf 31339772715033) (lf 112162400288808) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218653) (lf 12616982588) (lf 139103322218653) (lf 139103322218653)) (node (lf 3293449) (lf 103359999246396) (lf 3293449) (lf 3293449))) (node (node (lf 14698111115) (lf 15033983096) (lf 14698111115) (lf 14698111115)) (node (lf 138551150198940) (lf 131954818023468) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781927) (lf 122609640079442) (lf 16577781927) (lf 16577781927)) (lf 3162439))) (node (node (node (lf 13221601413) (lf 837759150552727568) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531652258) (lf 918834389742698520) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634004080183119200394) (lf 8043744288718243676218) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13724936101522781798452) (lf 11409391658) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9887652997286160605188) (lf 13086752812) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8929061900174174208146) (lf 112160655540252) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 118211661586583) (lf 117661435363414) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606779068) (lf 14093746258) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1286277) (lf 13087211584) (lf 1286277) (lf 1286277)) (node (lf 101717040857240) (lf 15034023976) (lf 101717040857240) (lf 101717040857240)) (node (lf 1153045214564941984) (lf 1826896) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490077) (lf 134148203937872) (lf 3490077) (lf 3490077))) (node (node (lf 14832378013) (lf 79169132494864) (lf 14832378013) (lf 14832378013)) (node (lf 614467) (lf 138553498501164) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 103363220307976) (lf 1925227) (lf 1925227)) (lf 3227987))) (node (node (node (lf 13356032135) (lf 89620398735384) (lf 13356032135) (lf 13356032135)) (node (lf 129205167055019) (lf 963882480644571160) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644900102929465358) (lf 131955086458944) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577781943) (lf 115461069619256) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301985295) (lf 112161864310830) (lf 5301985295) (lf 5301985295)) (node (lf 16443154611) (lf 123158993797148) (lf 16443154611) (lf 16443154611)) (node (lf 104576584825608357357895706) (lf 1008926177123582030) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105567) (lf 7453313361573549899818) (lf 2105567) (lf 2105567))) (node (node (lf 12282159239) (lf 113263389204558) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 138553498501160) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990887) (lf 16376389748) (lf 1990887) (lf 1990887)) (lf 3408175)) (node (node (lf 86441664369572614215221262) (lf 981894679593959440) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15369609413) (lf 98964100087860) (lf 15369609413) (lf 15369609413)) (node (lf 13429734148749317144620) (lf 846751503984590856) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3514795))) (node (node (node (lf 110510650499205) (lf 837759151358033948) (lf 110510650499205) (lf 110510650499205)) (node (lf 11142328850567594852366) (lf 837755296490520604) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 117661436018774) (lf 1728595) (lf 1728595)) (node (lf 8389615707) (lf 108864805060676) (lf 8389615707) (lf 8389615707))) (node (node (lf 10035389081661512728584) (lf 107214598045750) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 100617327796375) (lf 113254932512808) (lf 100617327796375) (lf 100617327796375)) (node (lf 191323345494044) (lf 12818907144) (lf 191323345494044) (lf 191323345494044)) (node (lf 8658067521) (lf 1044936275599687736) (lf 8658067521) (lf 8658067521))) (node (node (lf 10805780617) (lf 963883580894396494) (lf 10805780617) (lf 10805780617)) (node (lf 35738221977629) (lf 102258876825644) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852564549) (lf 1004413780731969604) (lf 7852564549) (lf 7852564549)) (lf 3473723)) (node (node (lf 1318945) (lf 702645109048705048) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 981883682867068980) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911055) (lf 6789149493632830849036) (lf 16040911055) (lf 16040911055)) (lf 3342701))))))
set_option maxRecDepth 524288 in
private def p34486 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x100e1e28402899714dc26544c98a6e1322263c537098d0c1e1d6830686170eb418542c1844a0b0215fc225057d09b6111826c880b0f142024401878a10021fec3c507f90ffe1e283fe887f0f1c21f4441878e1102261c5370985131629b84c49ecb17dc7b244f58a6a13d2278c53509e113be29a84ee89e714d42794f5b878e3d6a29ec5330a7914ee299853a8a8314cc2a05039878a416a80ec223203915be2b790389f4714dc7d14fc3844a3f0a7d3c3ad1f4d178611085e08e6f206439b47458e8a077a837c5810b6a41b62af864c8ea720643a9506b80d636f23e4c7df0f911dd640c8774a0d31a545ff50678c7a41961ea90638f36203a830c285014209a282fc05720b2090282ec05300be105282dc05f0b421012342c2250d161a14160505981da03a401650578ac20084120453f8a2e14fa3f8d0570fe2284c18d8b1c8fe30cc43f85057948a302c18f8b2ca0ab08141b6818b0351414e0cf80e103f91d063c88740a0a31a2c1af504f84be0d7a826c5970b712c6e2fa85f30ae128ee1d68157060d283e0c8802c902f206440b48a1914228ec508831d141d28ee19a83231635228619b8321066628ea427d04d109e0cd4450504d866e0ccc430504b8b2e16d2824c053208f00e404250458506099a821c28b0c1e0a4a591c7670f25290e5918a42a08314dc32e83f50991279652c806b13c922be3838a3d205a15c243ac8af127e0cc443a503f878e173c2b8503d807a3e5a81dca7716ba01ac4fb50398ac20084121436187560d82608c2150a7d2c8e608833106362c8a608cb35063e3042521ca4314360c645265037803200840425035803a0212819c2c1005a09740ce8362a0631b7435f502f80a6090a816c59f0b361bda153c21f054d40ae34583609f97170c10e82711f6528f63838fca8fe328f418c8a448e3f1fc43ee871ea053084c0c35027861a055c0af808aa04b08842cb823ea047036c140436387560d8a810c3ab0d160d8a80fc195039940762e780a904d5406e37d86370d5108d610d80490469406630085fd0ae1134e25684d28a871c2c2a1501793ba2b2c05a8b968e2309cc3885015899a329a1e9c57907a51c8e7c08722a027056426350118756187c311836487a300d41e847118afa170c1dd821d012600d4388479b8fba1e6a807c1e103d6061a806c6110c1e1bda805c55d0abe1a5a7b3c5a11ecd11be29980e708dd402637f83b4a00f0eec1e8c57d07a140160498fb6a00715ec35085e2a0030f1429c853708093ffe04b82568ecf207c3b34ffd975217646664ffb84263fe6073810e9fef395c1238e1a9e773a342bd8e8e9e733cec79c857f1e953cee2bd857d1e753fd6091849285df0e9c1774ff380660f440368ff18e3a1e527f7c03307a13fb61e2805901e210127f5c2f31ecd3fa604f843c9fcf065c0c9843c9fcb14dc0b0802d032207f23aec82f0eb93f8e0f381f9021d1cf6413873c9fc305640c340d78d0e1a142b840d381a6004c06b4241844209027efc09f087d3d9e1108f669fbb172c21f843b004a1a342b84fdb8b0216d27ecc1d901f93f5e0c684de9f1b14e40788f8c9fab027c2204fd38d1a12342784fd18426043c04f8fcf807a044c0164fcd87561a4c7e5c5f30ded3f2629985190a7d3f1e29a83ab0d2a1bda7e2c04107c53f0e316812305793ece2a88fb30bc53f06198831f18193efe2c7804d07d91c76410871c9f7b1a2c37b4fbb8e0e1aea3e2c7c5105e1cca7dcc69f0bc53ede01880f701713ed63cf8792879b0eec1e64fb38fea207c3f04fb18b82177a7d7c037021203421eac3bb07a93eb62e182730bbd3eae06681b1037607f27d4c3d10bc61fe63cb875790221fe2083c1c1020e033238ac715101a18fa388c2590eae1c443c983d49f4f19840b1830a8f4f1e9c40f87929f4b05fc0bc81fc9f4719840b184c69f43077c3e988270e893e7e01f83e29f3b053c32981750cea3e6e39c87df10353e6634484f09f2f0274066408f844636ea046c08f002202327c4c5330a8517961e38f888bc3165c17c805b0485151e2f285470bc13e567c9818102893e4e08981fd02f605127c4c5cf015210fa003c007000a3e227c8c09d050609a27c7c1450046044c08580cc8227045408981fc9f0b1304331474f9f0a1d3a7c6c60308dd38ee1388e3a8d8738d41388e6e8d831b0436c86c29f1701740164f61844a0b7c7b04f798012000c7bc4f898c320a9a3a8c53908dd1c6638c87509eef3ddc3ab4f87903e1e9a3cfc7110f3d3e1640f87ea9f07170c2e08e349f03207c3ab4f7f8f421ea27bec15903f91f0638a87c09ef7002400087ed8b160faa389c7130fd91e8638987a09ef317042114f77903e1fd27bac5810b063a3a7b9ce5705c239aa7b8c81f0e9d3dbe2c685ae9edb002400284828e5b2014396416182ba05840164f6b82be056c016415382aa054c0164f698d12065c2784f6780be090a7b2c535084e11ba1dbc3a3076d3d8e16b811705790c5e05a80f886270c5c1948313064a2c8a18bc31718220c5459a4317862e0cb458d4f61822e188c15e4f5d841a055c0c34f5b8326065c2204f5983ca07b40e64e539ca63d6c7ae8e7c9ca73d6416582c51ca53d7e37086d9032a0d827aec2c71c893d6e72a8f599cd20b247214f57864e0ca443a4f558dc21b7c7a9c05700b607f21e7c3bb079d) (ReplayFast.packedGroup 6 0x34c8528c02a24f2dcc4e98aa9016a080c5ef83830e0a425c86b878d03b2449639f81a6a247146c2a04bc996e6274c55480b517922f7a890c5d91e49447e1088fc98e163f2288ec2110a3a43ca88dc3b70356446639f878ca22f148422b50f98d82129c22b4bc993a6080c85b878d0e7e1cbc1c390f901fa3f645e480dd09f22fdc5f890a317fd445631386629fcb03147f251138322064c01650e583120634872511183fa0bfc1465021832a4082887c5e30e4e1ffa886c68b0d7d442e32c86f6a2131a3c1b091078c4e1bda882c5f104fd440e3498362a203121c27886e3098d43fe34485050d7d43f6384853ea1f7062c1b681aaa16f0e1c85b50f981b603f287bc6eb051943d60c58681069543ce38585409efb14dc7be50f18dfe43be1db90ed8d5643ae4068786a1d304c4092802ca1cf0f5c20c50e589e62ffa845c7092115117e20d845ea1c71c2428d8b18a1c30ed486fd07502e943767b5830ca1b71a5427a50d982ae0c2a86bc3b7211e03f286ac1a109e51d1639e8744a1a71d0441550d1831e1a0c1a550cf8c821aea866c3d70821432e2919090a1930f5c22847df8836109c3ef8bfea18f055c18650c58b2e4302861c4270899430602982409fb33f640d550bf839e0d2a83cc70b20f142f62fc8612a177165c12050b9829e05d285bc6ff076d28e651c8c02a16b065c27950b38b42100a51ccbf1147242c628e90af842214f2856c1ed021d28e651c8709074142ae0c684f90cfe137a854c4f70a79429e10885190a7920a63c18828a14b146c29d50a3884e3e32850c2110a3a150284fc217213b14542a0509b884e068434a84f2a1330fbc23886eb0991425e10290958e0a0eda849c2171f1142461eb8456a11f1cbc3c6508d8a6e121c289508b8a3e41da844c3b704f6421e3ad878a947328e460150858c8a1aea841c03d01a942060738f64a0ff200c306507b831606aa819c09f01a928e651c82150a82145c81948078f1e201a51cd07b147141f63878792a0f713dc29d4b19842e150239ac73d0e6928e651c903316322f7c1a183310a2e398a83cc2170a7d41de1088540a0eb1ce43c65073a04e0222838c5f10501419e2cb902e8e6303fc398860ca0c31f043cc505f8cfe1372829c6050535413e0f98186a08b08547c4503387423f7c6015027809e01440fe412d827e04b4016400f801e1d2a811c1df0fcd402607e860b0e631cc440350058bee11c27ffc01b01093fce2ec8e669fdf15fc8334fdd89323e8a7ebc3431fa304d41d04fb98bee184a7d5c3ef09911f7e33f87de9f53048c31682be9f3b0f1c7e848af844222ba7c8c22520653e3e01e8f8e948700f47d54a3d87763ea2450c3ad204d21d61dd8ff2909f13347ce48358442417a419c57b1f710c5e10183168a7f14cc29f48318a6a414a417c3af209d0f4e01983d2905b1a1c51e4827909e21d2412c221208920861d49022903f2284521481987464022408c3bb1fdd20162e28ffe8fdb09cc80247df8a5a3f5a3eec3bd0fd9041e01b81068fab0f1c7ee479184463e421dcc3a3077109fe1d4827e84b3087412c425b843a096a12bc21d04ad0f9e1de83e687db0ef41f642f1874e0bc2119c21b046508c610d823085030ea41404423877e108a155c21f05550aa610f82a8854b087c15243b587460ed21d9c3a307650ec61d183b089070f0424143e9877a0fa21f5c3bd07d512061e0848089bf14b426f445f8a62117a3a3c7910e8d1e3e3c8878e8ef31e443bc47658f221d92398c7910e61077e3ef81de8e7f1f7c39f47ad8fbe1eb23c1c7df0fa91cbe3ef872e8e731f7c39c47278f061c9a390c7830e41003e3ee800e8f6f1f743db47258fba1c923e1c7dd0f85200e40288028ec320143b0475b900a1d6a3aac8050ea91db640c876c8f8f20643e3480d904e20923e9c8270fa51df6413877c8ed7209c3b547e5905e1f9238bc82f0e2d1dee417877a8ee320bc3b84801900220323edc8010fb51f4640087d08fb320443ec47b390221eca3d5c8110f551f3641087cc8f6320843d8474d903e1d32387c81f0e1d1eee40f87ba8daf20d436b47e990621b5a3f3c8330dad1f9641686d68aa31f9c2a847e38fca15423f0c7e30aa11d363f085508e971fa42a841df8e96077a3a4c74903bd1d1e3a681de8e871d1c0ef47178e86077a007c717001d1c3e387800e86930e941a4434b874a0d2a26ec52d09b912d629784b4896f14bc25b44bb8a5e12ea25cc52f0971118e298846288c314c42304421877e1082212c3bf0849107e1df841e890b0f04242505b84464182828c3ab20a13e6629a8f988a8714cc2a14c118a663042818c6e5206140be110902ea02714dc809503f844640fa815c3ab20553fae2d08fea9fcf0f1c7f34fe9878e3fa27fac62d1fe93f561e38fd49fbf08447e44fd3878e3f7a7dfc3bd1f7d3f161e18fc49f3f0f0c7cf4f698a6a3f4a289c5131ed10a361d7828c88e714e4239426584460992134c22304d1099e111826687c70f0c1f144ed8a6a13b2221c3c7088510f61e3843c88770f1c21d4f63844a3d8a236c53908d911ae29c846a88e314e42384309875a0c22186c3ad06190c3e1d6830e86cb0eac1b2435f87560d7a1aec3ab06b9090e1108242847f088411f424584420912135c22304d50aee11282ba857b089415e44938792124a11ec2210479)) (q (ReplayFast.packedGroup 6 0xe041c68aae978f0eb419d4b0f87560bb4690826d1a2e34a468282c5101646c46888347075a2f4468683af178e08a4587480b9a2e350440547fb90021fea6a0cd1b05ca356c30c857f058634848d78005022235046a490650c7d352635184991a9146be1a3861905521d9c404863f0d4235528d3c7030ce220743c783b89a8b1c0c1dc463d870e2e1a176c26d1a520b1468d8d0507560b848d742c5a406345c68282c51a1a0bb48d38d5b0c7a35146a0463d8c32343417681110c7a0a9a8d3cd0d05da127c6a08111234d0b161d582c3058a46bc6904d459ab61b840f383ad093215046a2866b1849469e24f8d410c360a9c59183cc8c7b1d9c404863d0cd6351238cc7190f3909b68d3826d05be356a405d1b11a2109b69028d05234e47946aa856504da34442e191bb1a82185c16182db1a421a84138863f10161d5c80152079ee208c2902cd29240715f46aa5201802a008c06851ff8b86177a8fec01b01a1120e830848284db0eac1d7826ca3f719a431e48338b8620ca8d4c4d908493dfe0258f7e9a1b1bcc3708d0d235147e62c591f78c0e16b28fac06f23e71c7c2d651f18f3e0faa7bfc45b07d53dee22d8f791efe3dea8f7c58b0b5947b67bf8422a3d7071406a4ff180660f547f8806e8e2b1c543d251e986460cd45bb51c787560eb41d78267238e09928f3c3af052147961d583ad022e0b028f1c04b00e147862b2864c84db027413651df8aba16247e9845907d5477604980b8a3b70eac1d785cf015209b28ecc5c30e9947268e88cba9a1b472468651d780220f8a8eac5c50845474e53391cfa39e306a8e8cccb099a298a8e7c31b064631828e6c7c10f4927ce26689f2a39714c406f81dea3930eb41d79024a38f157400d8244a38b44640d451c380aa100a8e0c0970b8a10927dbc0951f6d46fe333863ca37b0dec5bf51a9875e46a28ddc3ab075a46e6091862d058146de20691b580760f8a8d9c141073d46c61d583af235946be0e28398953f2a8454f836f155546b604e826487db162c02583eca357186c0888482a353184c14951a787560eb48a351a5875a0ebc029823ca2ff13348bf51a3874a1a043f251a18ee21e1286bc7050416435a8cfcca5191e11d44f051078c56441a8cec6810d55466e3858b18a33319043229018a32f1b6c264519583ca1d428c9c1eb09e94646064820f0399463e024803300e246367f883ce9f1707f40908f8aa317068434a84f0a3130384071802c8323064c0c8918780fa01dc0165123842a1c248915185a11e0ee28c1c18b0d020d228c0c65f061d195e32b815105e143d61c7825521e945fe0a78653096d45f67b5802d055e0c2a7e7c09d04463f3a8bdc655064619ba8bcc323029a195417851779ffa33228bad1751e1e19ac7a851758cce19b4789517394aa405680a8c96a2e3407411184f5014a066c1358567005945be0b184caa2db194c3384121824204740fe516b890e130a8b4c20907021bfc19383b4a2cf0eac0ca81fca24f03bc2fb9126a2cb06541b151638a46032c1f0845697bf09a42fd8bdea2c333e44fb847519d1457e30180f108e144f60a8913ca2bb0dac12a90d0a2b70b0c8a38e52a2b30d2c84383b6a2730d2c843c77d0f0d09e68438278a0430e54810475984aa0dac13c87590eb61d743c5827f0d920eda86ac195205516f689c81a121aa0d8a2ddc5bb0aa616f27ecc2030e5e1cfc7ec5157825204e40165155806e03328a9c487098d454639b816ea29f0124119514d8b9a09aa8a5c67f0d5543ce87981a8a293056c1835147822e0aea8a2c1630991450e0ac84c8a27744ec8a0c4870dc613c289fc3c9078e13ba89ec65705dd44ee24384ef098e10bc0b05139885e067c2795137803a051289ac42722551cd639a81a6a01302d48045133833607f2896c73f035144ae36c86dd224313cc884c1ed0ea143e686981aaa1e71cfc3c050e5807a033286fc1ed09e541a62438fa29f9300d41ea8f5981721c9c3ce4c098e261e52603c0c921f12f267ac81cd1792043a507c53908e207f41f98a0e980708448794bc9807201e4889451b9792146c8578c0297ff437c1dc4bf7875644225f8c039204e00b24e9d0270109146e28d912b13a62fc25f4c7370f120ee24e9c52113a62fc25efc5cf0ea12aa610b854293a72aa45ef8205181242dc3c6873f070e13dc2848bff0fbf06340d4451b8fbe146c60187090a75146e3ef8bf10a36300a3efcc0917e2274c5e48c030fbe301c51cc70b0a751f7e5e48c0315522f7c10290b70f1a1cfc3c18a3908ea2fdc5f480ad0fbe13e45ff8bd5884e14f429d81e10db213ca3efc387040a1f7c0d590fb031a43948348bd497d328e423a8bf717d22f245548fc909f22ffc213901f87ae113a7e4ca3908ea2fdc5e48aa917be081485b878d0f061f7c2294bc9980614545f844b18f06063433f81df096213725b9cf67082d28e65e4912d147203245f84a3997be44b45b98bc9041e28e47e4901f17aa0dac7384fc9a2662f24896820f180644847e48c06a24330245ef8b73070a28e489051338a4a44b2898c1970a0e0732897c21721f944b65548b73225a0e0c5ef512d947239c286ac26904ca173c86a512b980644a610b853ca24f0fcc2384e0f8e0e1afa5e4cbc9180642c45f84bc996e6274c51c8aa9016a2f246049127180e1c1c5ef83831c1e) (q (ReplayFast.packedGroup 6 0x4a7e205805524114a760ca8360a537024405c4b8788923f4a5bfcb7f07020da45c34b7f96fe0dd45ca5299806e034294bc055080142b685683d4a52b2cdc1c78a80960f2c1c53e838715f14a4e00d8268a52302941344c078a4e301a8fdc57723f53fd62bd8ff4a3ef15d48fb45bd8d2a16f292fc11f24bd4a3e08491549f7b0eac7de45af8b1a16ba946c03507a947e62ba91f8a3970ea48e550858a42421212bc27304ad35061258d40a3070dec8c1528b8a2a14f285bc205216d44c61089130a51308547f0482f8d2620ba1e8c3bb07a1201610e8804a50f039c80245138a6a144a942c22504464a0e1cd9281874249fe0ca8364a4fb15e4408527b807e111c81942578126170c12b52798afe0f525e4c20f179149de21580eb08d945163309144a4eb16442c986f6a417165c90551b78b0646da7cfc5831f3d49c6286927085df195417752738a0e300a938c48724df065c278526d8dd61b943178b1aa4d701741ff52698b8e110a933c5990801499602c81fca4c7037c2f88462a4c3083c07181fca4bf07c40f789a7a20e0afa437c20902e121b6436886f0ae11f66102820b0412269a3dfc7d90f7d0b4614f82d0a4bb17ec2b84bd58a062f5292dc09d04d544ce36e86e50d7520c61098831230e14d48995259841e03247fc50fb840a43ea917c31d063629da6bbc3d701150f4e25383d29ae70f5c64a43d39a8e35dc2d1849f1b1234b41f2840f1b12343c1de8d731aca34646a183d3095a120e30d8111090536a625691aa87a70f4c6814d778b4602f46848d0f1ec20bcc68e8d8907ca168c24f8d0f1ec20bcc6b98da91a8e350c69c922f09b235d62528d4c9ae7351c2998d730cda329a6b9c6f10dbe168c30985371aea35dc6b984ad0c0e326292bc6230c9949560e2903ca4a70a0c1a690c124a31574133524f85c60d0a926c023002a03326d4cda9081d492e1eb80d09b1314dc29c8d88a4930bcc19e5247838a4392922c037021202226a4c2f3057a00746a452438076358a920cf710e35364e29b85391b2548fe04e8268a47b07146ca523b821202125fdcbfb146d48be29b85350cda12b467851d982124122832c5350a72027c2214da98a6a14e42238fe8947b1e7c7df47fb843a15d48ec4711864e10760b89075076902f66ac841d2452354c68a90651a9a02f4696849d1a86351c38884a71abd1c462ba86670c2e20cc3fd8ff4817b36a46af80350b8609cc0498575147a0f5438887930f3a0d143dd87271b0602f468c84f9161e46a624f8d42a0cb48a468a85c304e615d42518d2d006a0f543cb875720ca34fa7fac69f0c7136a61dd88330ff20f426d3d0650ff20f526cfc1170289013622d804c84631634024824b0461366e2518d2c883b356469f841d015a354c37886df0a66181c30984a308a233226cbc1830109365617083a09b2716342c58d899a1e40e46994d7f88a214a220ec41d1b1235346bf841d1b2612746a98d970cce367c26c85330a6a36526cbc5330a6a36a426c8d95a45e330a6c9cd531b3636243338d969b1314cc6538d6f87ae332a663cf71046510766968d7f1a9a354c6af841d0cce351a20eccc70839359601c81831ac7014c0454cc78af215342c6858b198e00d429b853907aa1e6440086390d3e358c81c8d92998f14dc29c8d652072365220ec0350af20eec05685370a6a36246cd83d50f263e1c6d384a907923fd46b7821f0e9a10742278cc6883b14cc29c841d19d136ce29b85352425369e29b85350a9e18548d492131b51362601a857907aa1e644008d890951366608b82be9b1315e429b85350232124c30a86390d3e35626c1c623022e0b7c15f4d7f893e129c05685330a6a11546cc8da71b0635fc91d8d889b4f35341dd83d10f263e1c69c85c12352350a6ccc0ad08aa14cc29a8d991b66369c91dc4d9198548e61798f60a06b005481a523788923fa2026c04d0b1e0faa427c337109d48d602a9000a4671e4c1e652318f320f3a917c3d7193920ce1398832a45b1594249522b894a1af2914c5350a72489e05485cf0885489600d80cca447200431c5221a1d61a9a90fc34d073129ce5028a7309f229e2882c0df2209487632486ba8f9b1f343ca521b809241f290cc7050bd6082c23a907fa0fe0ee290bc705076541fe83f878aa42b43ac35450158a6614dc80a52138232124a5fdc4cd17f5484602a83fe901f1a540d08362800f15fc404880f0ece1e6c00383d4a1df1bfc33f90eea167017c859520f872640aa7dec7071f7942b660485ac8b5f15e433682490b5d27de0f090ac93e727cc4fb520d8b2e3522905c283048146a604a91a8a41316542005205869a40723e1c7c30ed1480e3758612a3cb199c26751bb8d1213b28d7c6670b5545be134914f8aba090288dc5cf0881419630385dea0c302542e084229eff162c02583ea9ab7162c7bf4d4985e6090a6a0c58d229d34a617982bc9a2f1b8c36d8d118c8e1af2682c0a701520d8a117c66122dd08b683083d4801f086c116822f001d304e85b87170f092f46102870322352f1e102911a961f044430d84849017003415442ed86de2daa162c78f103909b61368d291a0a0b14176880b1a42346c68b86e90dc20eb458782c91ab62f1c1ba829f06d2304c25286be978f34841648d5b0dd20eac37081e7094a15045e3813517a21afc6214bd18756) (ReplayFast.packedGroup 6 0x4f3e6df8e790496386282bd3bb279d22be37986e50de21bac82b88aea69b1b949a653b986da4ee29e7d2a119054f3672e8dc7048e38829e5c34105aa4c0a9e4c5fb1faa4de29e3d3c11b8d4f161458292a78738f41258e12a7833ad41258e20a77f37e43038df4a0571724133902b0ae14e5e0a98186a21f08949cb40b9806a170c1398093221e02e29dec57d1e7530ae6158ac2a7771b9436e933d8c924cf29d0c6470b0d2ac65588abd17120ddc6135319a7424c62615cc2b06ee2e3a558cab107060db45c04ab1951e0dac55853b983162f1a9dbc36d07062e0a339c7030ce60ee29dac6dd21254ece1bb8c28a763005c01280d4a69b1b749a6522f95a243ec6194c25a45e309419a8a40a55b4ab451153af84120814500494988b625229d6c705077131b663684cd149130863298c20a74f0c7419a8a3e8c171c14305502b87260ad48154ab5a74e2ad41b58a96a7571c1430453a98e0a18244039094a74f0e0c1b68b84a67f030c0638f6aa057414499f902aa74b078c0f9810e896b194c25a53a3878a0f0c20853a184120814502539fa73e0dbc1c38ab4a73f310c1b68aeea6f719fc0c684f909b94bbe372819925de0d92612d22f1849311e0cd937a9573311c1b783871571311e579836d188d4e7610a939b8dba3e229ccc50b0d7519ce1628672a713018c8a8441d899a10721bac52f0ca6408a1b9c37306ea2b2285ac50721694d3e38193888eef1d843bb516d8d8e45ca0d4c38d03513cfe9a78c629e7b0b148b64f03842a42724dac209040226d277fceff0cce3c0a77ecefd1e7e19a479e5397a5de00b29cac5050d754d76156935d06c14b969728f88a7271cfc0d653918e064db2993c6eb264e49729c7c11909514e3600b8025019d433e37286dd219d4e2e14f90f2a7131bec63a52c98de61bc4375830f03fa4bbc964538785ae0d82977c6f30de2046c97753858e0a0ed29c1c70307694e065618c2b06f631d29bfc36f156133d667c8a75099a33d29bec59908094dee24784f4a6f3039c23653778e0631c2965c70325954b3607180609eaf1c0c9664c7998a232ac19a8a56985b45148b94ac581c6057c03048f198f22b141bd8c2c8d8f4c7c363485791e23d5c28d833510ad23c6478893f065e21829bac36906fe0e0455d531994920804561441d829e10720d7c37f263244640d74c218caa30829b9c4f919854dc63229132a6df15f47f8536d840a0dfc98c9119034d249e2e3843e910b249c442837f11e54dae04d809903f94da601f80cca6cf17241345365814a07f29b1c12700594d860d880d4a6bf0e3c0e8520f855a483c9aec1eb06154d6e1e483c309514d66008801b01a94c760b1931d061d4d5e0f68364a6ab14648cd451f8a3e466a9a9c01b080106a633f84f9031a06a29a8c5c904cd1f263e4878ca69f13e462d529d87220ad494e534d8c921af29a5c2290cad4d263d6878ca68f16442db5319840a0dfc1da50d386724c620d4c1a921a6406a9a2c3270a354d0e37986e50de21bac58d88af0446089499b51a3a3461e129a0c30b0612057c120533f833a09a299ec5210d754cee37286eb05724cde99b830ea6731224263533783d60d9299ac48d084e13b2999c03d02894cc60ca8391055a0d82950c64925414cbe110822506114cb62e4923ea6571b9436e83970d794ca62c885b4a1e7460c1bd818b21e54c9e1f79314a4bb17fc92e5325871a2a32991c1a1073d3e6e7cd886e883b08241bf841ca6430b8435e531f87920f14261531d844a0f24316857090a72144429857091a3233c4688570a63706e406a53198562436298bc683031e1372363c161099119de24490128ce719dc3638672a62b1224261531389123e8a988c2150a854c3e0508268a61b19fc0c686a921a606a2870c14f21c14c2e2918456943f4c2c19a8329143d4c2e510832f16d54c261c38a96a60f0d341335305855a3e9a981c163061d4c060c1841882e3053c0b852ff80aa11b297ec1e109e11f163e28174a5f7145429d52f983d60c3a97bc14d05dd41ee1bb907a8973194c25c4735901a20520b8c2010e6a05c238fc04b0e3e47ba97ac35903f94bce1ed864b0b0d4bc632583df0b0d4bbe08f81fca5db13dc22652eb82c60c32974c01d010d4b9e1ca86bea5cb078c26452e383c63e2295cd2b917794b8608f92c89a2308141c388188fa71f4c3c341d1831a43e48a541ad835a073c0d741778dca1b74688417382ee07440b952dfa5a2017c3019266981330241e652dd8a46115296dc70321c1292e19b8a4aa5b3016c12150e18412438295bc09b256d3ea67d4830ea5af176464452d58a1e1aea969c1a106c94b4602f8240a567016c95952cf8bb22d3a118c58d04621d3e3a785aca3431c0c10491a0a59b0824965c3b5058a19d2950c6e50dba4a82964c34f057d4b1e2848487095119c637d86370ce14b1613492c38026006c04552c18caa053481152bf80a6014418752bd8022489295dc7890eda0b4a95cc4cd17654ade0db80cc817f00f405f52b58ff2401a959c2f904854ac626690b8a55f026c0db80d4a55b2e8419a8b88a34345e48d083b4a3bb095c39191dca5570d4c13552a9822e0af2953c1cb01a54a960898144a547148429280d28e3f1c7c03752a18a2e1aea7a7c6691e9d02fe0e281450046033205dc1210925000e05f80030175)))) (q (q (ReplayFast.packedGroup 6 0x14e438385950a2600e40458fa5032215a47ad45138dd2144c35d81c90d79144e2c085b8897f042403ac8c501ce17dc3a892870a72083c087925900ea14e42fb93fb0e0e12fa03ac6ef0b3a283c7ad8fd503fa01d42894a0f8e0e15542dc8612918b039c94383c50bee1d4429c87070a3e083c1f783f10c26102c08792590182031425f93fb118a15942b486631ed6283a462cf5b1faa07f42898625118a198c17e81572822501e7718e60a7f71c1c41686f70d123f5225fc6e9038e071435f4075897e0174201400180ea000403953e597120ccc5d053bf8b3a1bda0c9c131024a0ebc82c81fd032643a29ddc22105194e8680e828ca73f43dc18753818b523bba9bbc20b076d4d2690a83b6a6734d241db5321a30a03f298ac3c70786113297bc2c507652db69758b6d17120e045d152eba5d62f641c28beaa5d70df41c58c54a5a30224027805508e12da61388e7885db2da41768b74a2b3015404450958dca1b643094fa98b6216cc06b4b3782c645147d18ee11f510d2e32486c083b3055c1a141cf86d6095438285ed039e09fc0e981d922b1073e3af875d0efa1e141a581cf21290f4e1e98d5294ff0dbc53f4b2595022cdc1bd8b2495e30dbc57852b9a73e4e02950cb5f09f22a1294ec153106126d610389b4a4f3196499c513b8e024dda888c32325ed435632c93148a7f085429f50d3806649e2815c65b21a53e2e347929c8cef196433b4ef58cc24baa770c5a125a1302e1ca90d4918b0f147c544b18a5a12c2391d13f227505de1d79110817302e437986e50de21bac0bb900d0b7505de09d9321017205dc37592c325be1c8c01d808b00a6015445086c7103e4a84730472382ee02e439188c52586115c228850f163e49a2462c6dd212605dc05c92df0e464c843758b1f255a3b8c7309173263e130c24493a11636231258fc6030bee0a4a58ecb1f18162c746304c0b86320ccc60d4b1d86423032413cb1d06130c24190833318150c2660b831918a502e60bb80b9081a0f0c990807901061bac770881f265e486c18482b1104e4bcc58d482785264bcc4134ee1817205dc99086dd2126020c9dd84090dca1b7437586490d76125426191c91cc1191e95c8a28817305dc04180b927763b8a05cd3bb26421c8c0bb86dd2126020c34c80f31cce191c20793a1078a166405c8223050e40aa05cc0b91dc1191e37286dd0dd6183c20593290c8e398435d91c90932130a05cc5750172181c77a85db1def170c7164ef58ffa1e6c9df8e569dc74f94771941518c13b8e1998337148d3b8677b857d1dc502e67048ee101723bd2771ce0b1dc602e477b53bf87aa00d46f548c585264feca0393bf118a230c80c541b8bb61fe63fc83cca833176c3d887f6a77f4d347338607277d505e0cb9190904f1bac40f8827265e0c2415890189c4b092471254158662299aa09c015003a022aa08c99d10e213344c4540fa80639ea9a6d34d1d6d4a869509172a0671124819540d9bde09cc7185403a80a500aa05c5c708754ede5c593b715214efe9df940984e638f2a03c97512e64062a02c27504e237a2a01d3f51bd950063038e78a63b4c747d152df802e007c04552ad80aa499a5aacb5d16aa133450b40078afe001a83ac17520ea0ec290ec0532655483e0f584f0947b28f43c94007800e18fa391c10902ef05dc39193a5264240a4554860f0bf217d490e920f1c4e2cfa907c6eb25be166c8a2920f22e64d4473092ad27e34fc4762521da43a1c8c30784a308314fae9f58e66a6431b9436e82e526414ffe1998a76a7fb4f149f0460b840a182a9fbc2171ff1415e82b8dca8b37166c11f53efa7de4eb2636cc6d18e52c765968b41063a2c729f9cb2d16820cd4509460b8c164eb276fc5c10b863b7a9f5ce2d04e637aa90ec6e50dba48729e2c7ed27e64f0a57bcaf9160a0c7457b4b1f969a2cbc18e8b1e98572be4505833516091c8e9fb8c2b02ee1bac9e2829327f609f4072810f042e4fac9fe93cd0e4636f29fecb030fda4d34391ce2d0e4637aa9fdc28705254fe673393f91b9d4fde61593c527ee399a9fcc2471c514fde375817727d54fd613982751c5d4fce13993d88fdb1fb46db53f19c7209cc6fb534d9bea09cc71b47ed84e636ea391c7ed0e46095a615c177278a1bac615934ca7c34f846e74c2ba74a0b54149830f01ca4fa41a04ab5956a30aa9f7c80727554fb65988a8507062c0a9f5d3a505260c34072881f27d3084c08753e7a12a182e403860aa3ab025c8ea53dd8682389a9eccdf90496379a82bcec9049638920bbd05702ee4f7432493d8a7cb28545a68335165d4f8e754824b1c3d4f86714824b1d994f7e024804b1c394f7637286eb0de61bc4806841896ef0ccc1908b76a7b71af425086be82ef19240bb93d98dba1b9425186ba82ef05dc994841920ad389e7138dcd1b7209246de4e27a7b209341238e26a7b3385c1258e64a7af15f42bc8ecca657166c120521b8b360a2c1204fef80663fba0bbd05707b6155436e86e50c8e1aec149860302164f1408181770726496c1b3932b0ab6156482b86f30de21bac20893d726fa00f417082db022600b49758fe10122207c24c8dbd1ee638b47348e5f1c86385c1dd803324f20874088921aa7af1bcc378801b003a01749ac81fd0a1e068a9eac04b10e94f4e30c863ea7a33a2c70d824b1b81) (ReplayFast.packedGroup 6 0x142c5758ceb0872363427a8c47187a067c01690f30cef050c14f8bf4887314c42858ceb1302260c346852f19ae49c4575850909ee41a460e81d70bca139421c843f0aca19dc00a814317ea0af41b2938b187919de2988983130200b40978bf50c6e33a221cc5311302260c346852f19ae49c4575848703ae004c01184390ae21efc33b862f028a0a7415a90f3187935ce298852f19ae3234210841f1ae6121c2548db18a1232d26b9c531130626042978cd7081200ec6a5c48721aa45ac26286e30cba07ac0b08571087213d2646c531191e108464684871a9534062fb9346991b14bc64b84210912323437586e508ca464c2634c8d991a10840f9875119ab109c6414c8d89120fe41e28421083e131c37186590a261d4421989510ae1144e0f6846709e9122626284c303e61bac23844218a5a32344c8853119be14bc67689930912107c66a8421264e144c2624cd5991a14b464e4c8d8a5e14b46468489197214546b984a8997314bc2968cb8991b14c42968c8d1a0233546594dada1da0ed266acc8d1a021224261852d19a9340624484c703c64a2a646c4890db63e240f184c50a7614b428a8c8d19ab0fbc6404c8d8a6214b465944898a5a14bc6d68cd50912231467944899b5a14bc2968cd518d61ea46ae86d503ae34043858cef214e2bb41c384890d3e4ea2244ccd51b5a1224680870b083e32343d491e50b6a36c28f2c52f0a5a145465c4d018a5a14bc97d8cb899ab122420f8dad191a33541f785310a5a340467288c58e122312680c5310912357420f87a91b5a323466a83ef0a5a340410a8a6d214e2ba463386d503b6075c1c38cb325f61c2c6718ce1066a4e0c884d3a90f1a1a7c8964d01a516340266accd50a7a150c24a85b5081d3356298852d03c6079426486db0dd64bec8844c8d9f563e2436e85310a5a323466a904107ea07cc884c471196533562af855d0a6214b42978cd509260fc4011844108d53eae298852d0a5e078c0f2904119aa0fc42ff8470991b157c94581e32082484a244cdad083e44247d585150a7614f436d86dd03c60f24298852d0a5e3254646894d091213243a883f91b4944260f290df8a7a436e28a8fab8a5a32026d6c52d193a14b44c8853119be14bc67683c9083e10849938dab88e207cc66194331f561bac32c846b1b4b10a42b84da183e6132a6cec46b08da1b9486f4d8f89da13bc37291089b1b068486d468d8d1a1a442b84d858bee1d426c0c0e708e1352e2978c969a6f1bac23284ca8f7f164c32c85708f670a0c77047a99aba1ea46c686070a6214bc6c78d370946352c3df8d9d0cce11dc3d984ce9a6f14bc6c28d810cce34dc2674d8f9aba1ea4303853128aa35743d48d8d1b0a36846ae8d8f0f51368624a8daa9b1b15dca2b4d8b81de00b23e7c5310a5e336a3d9c7b30f9d352e6d58da123ca34dea2784809a0314c429683ef090e32ca3e5c7b30f451ea66d68d5d0a5e199c26787a90f961eec240849d1b491ea66c58d5d0aee3632210c5310a5a14bc67683ef19bd107e6808d5d28c210846ab84a3083e352a27ec7b10f51107e30385310a5a1a7c23b87af0f6a3e1c3ed841f09fa069493d8d36a8ab11dc3da87d123c9511602a84090115341e3e887ee8843160c2988d571a0e181c23b87af0f6a3e1c3ed84211a6e0f6ca22844528aa352aa22c5312889518e01d840922b1518668085831aba36d41ef94611b621efc24e8da2a8c314b41ed8c830a023202a2fc1c728bb00f4819545b87de4a1a8f2c52f23c934ae0c183429a0334046955459813e03426c7c5310c0e11dc3da87db28a936366c78d8ca8af515c298860708ed48ce3e087990799363e2978667079a1f342674d8d8a620f343ca87b108ee181c6d644218a6214b42104d019b1a363c6805053838e4392680c573102234026c7c7950f6215cc298945908ee03cc8294d8d9aba355c2b985310a5e48cc0218055079a1e4c3cc879f0f761f6c1f4848128aa363424c8d8ea46715cc91987bb0902355ca2d8573007202140b383cd0f321f6c3e8852f09a251546d584991b39516e079857328b314c423c9457a84e0f32240c6170a5a14bc24047bf8a5a14bc30b94550f7e1202a2ac52d28a1514e04f802ca8a31a7c27d544f8f761f2aa26c7d10f49512e04c809f0ea1107e298852d0b82107aa24c06f0e421ee2210c0950841511e08c802ca88b321463e9443990651063858fb8854f186c153543f80ee40a2a1ec5c1084950ee018806e8bbb1a842bd85dc909f081c035884ea23702a488d543580be50d28cad1950a7950e610a853ca86f0e5c3604f538dba11c2122cf53048950d62d08400a8671974264514d86aa4532a18c55d0aaa16e2a17c6290c4a1bdaa16c597048550ae52889dd00d62ce2a14c47d284f1ecc3cb54258c3e187437b4f3d84161c0c79e83b8a847080c1c780b503554cd63469334a8431a2c1b2541f841650761c283b6a013080c804541584160dac1db507181be41c29fdc3b91eb71e2439b886e81ff082c07f4a0f8ca6133433a48c58a2e14ea306c3ef1f56144e0f9847081ff461407f44b9829e133425c44db87de457a25fc6d10c1912de2f883a90a5a1e243c687850f8e472c3f284db096d01d694388c500ea015425f85130a4e115c01d81350115144e2fb87070c26039c943807500aa23141e285f70ea2)) (q (ReplayFast.packedGroup 6 0x7741f383f50d1a0fdc1da8487084212841ee84f108d3067c62344218a5e14c40fc8cd707ce14b466f81dd07ee260c4c084190842067c0cd803900591086297853103f2335c1f3852d19be121c0658983130207741fa868d1b6213c21fcc03728a5077629881f9191e07e429880cb130626042978cd70a5a337c0ee83dd1a9507760fc85310196260c4c0852f19ae14b466f841103ba02046a541dd83f214c4207841100c614bc66b9145183a168c1da863103ae07743658a6f07f233a48bd881b0e7205ba1fcc31f16a10fa60fc85310a5a337c28683b5094e07e42988cb508ae07e41f48d57089a14bc2988cd70a5a337c1fc869524e10fe62988bb1203a344c13881c51a450fa629881f91969032e6ab83b50b02032c3038d50819710840fc85310a5a337c1da858508d232d4217845707ce260c4c0852f19ae339c23b87af0f3e122406583f924de1244016804307ee0fa469843f98db21b941fc44898a6216042c28cb508ae4a3c20c4469876a07e4298852d19be18c436781d70d9613dc65a85110a1e2bac6758c69070e4d22210c3b50b0a07e4298852d19be18c436781db03ae1b2c65a844d08a2144427b850f015a2bac6758421071e2ec2210d0f90d510f9e0fc8531191d07e60fc8489086610841f38cd5084207e4244843307ce11a4895448987ce07e4244852f084232ea244c509226910861f38bd503f21c24385852f0842122465e8c59198214041da86310d9e075c365852f287242bc52f8adb091b0cd41c382c5858a48849c1448988420f9c5ea852f197d10861f3848d03f10f9e0fc852d09120f9c210852b09ce32e4306c515287114ae36d852b0866294c19a8c4c884314b40fc8c9d0a5a14bc2198cec87cf07e4296852f07ce33b42198c9c87cf14b429783e7192a122429781f90e1614b41f38cef18d60b141da84210b0236d42d48b52884314bc2968985130e07e421086dd19724a2c28a8fab1b4a46521f3c1f9076a14b40ed86cb086631341f3860d19010b161da86310da6075c3658607058918362c2864b0a2a2f948578457159e02b49b643e783f210cc296894d0db64c7c21086dd0c1a14548ca853d085207941f385708c1b07e42968433190114aea1c849920251226244852d0a5e33c2244c1f90a5a10cc65044818a2a44a2210c1f908421c2424483b50c461b6c31886cf0a5a075c365852f090233cc6358cf10a5650e427b86d50c1a0c4418e90d9183d1b56296852f06ce0e1c1b78aed1ebe30fa306c6a921d64e0a295c52f0a5a33c46358cf3076a18c436981d70d9629c4273852b0c1a168c337881d0f1e45a440c8bf9070e0dbc5768f8b187d1836297852d19e60ed40eb81dd0c8632e45fc83d722d210649c487888a5714bc2968c94890307e42108489076a188436e86db09020fbc26381e321bd108624483b50c4207e436e86db0a5a14bc6768421090112261da862103f21b7436c8489084e144c27881e103d614f429792791975144e25283b4891311ac28987508903368423844698a12320a0fcc3b5094a1204295852d03f2108424083b508d2188424444698a5607e42968c9d0a5a14ac0fc899313221204234925d1b5511a61da852d0b0a16042078c9c88430fbc64e41f9890207e42438d8e83f312042958427084207b4234914103f1108621384810a56183437284208c1b109c240852b090e13c40f58d37084310842384481890214ac297852d19da0ed430684271b1e126c226460d8a5614bc65d44818a5614bc296848119d914ae29d852b0a024792295c53b1f12078c0f290990a02436a273c52d0a5e31ac19a8a70864f068434a8360835f0c9c0d744398b2a470a1fcc5810c250b161dc82c50cdd07e60fc81f30a561bdc1fc842187de320a1fcc4cb09ce11aa1f3c5ff07f211c21dac42107ce10e41da83e70842123636d850122a6078c29e44338dba1b6c30643b587ce1084298852f076a336c5ea8cbe883f085c1f8c5010a790ed61f384210f52357436a853103b6075c365852f07e2319428088c5287214ec8578cdd14d61c2c573833519b20e1c88483b487e312341f38421083e14bc5ea850126b614ec29e912b03c207942198f6908e2258c2b883f118fd12361f384210dba10e6280853a87cf0f9c21c8c8d084214bc24687bd07de1e823dec48d084210e41f3852f09121e8624084a8891b0f9c21c8c8d0842107c295852f07921e8420884871312123c246925d08d611c421a84e903ca07e45f847a1879210e46468421083e14bc1f783f113121a34246925d0ae210cc3a881ed09e612062848cba87cf10e46468421083e14bc1e183e709020fbc1f98989091e12341ee802d24ba10d4075875089030f0c29784871312123c24683dd092a49746ce8471086a362a1f3c52f0872323420f87a9084235741f38481080e12241eb8cba89030f0c297841707de0fcc1f889890d1a128c0208d8f09e210d462343e78a6214bc204840d22be36446d184810f7a1e841f38fbf0b1243046b04439991a108420f85310a5e335c4c08983087235cc24383dd1a960fd434684a309d935ce21c8531130626042978cd7191a108420f848707ba352c1fb83f50d1a128c27880a7188f066c01644399ae614bc2988cd7191a108420f8d5d083210442ca83f70a6226044c1868d0a5e335c0eb9069090e12a49388c1d09ee) (q (ReplayFast.packedGroup 6 0x3634499818d127e1bec47f81d111ba0ea449584b30a5a1b5c49b81d50e8e1a04498814f0c1a2182340c147129d13761e383c90d0234da259c1d111ba0f141e385e70be211ac49744af8fce12bc2598fa109b907560e888dd078a0f1c06d80df03aa210a49dc3c5078e344a0ead379125d07467658db5128607447888d73127634c449783c5078e22fc1cf85d91e323c7422d8f2483a33c447658db5128635cc49d86fd1a6224bc2f58531110600ac0108027078600641e383c91b1a24cc33f84f9130a22fc2ec914b1046114405681d103aa1f9447f893e9e2336d4765894311060e3c45f4d73851e35ca6c5cd8b13453b2e4958e3b87860f1c290844c9b6b35cc49583c3078e032496e47318e02037423a85eb0b521cc26d8c6371cf9253e1e283c90989245e1e383c9122e36344a74a9f8bb20e3c54f4d7f87860f1c6bf4dab878a0f240a6814f1b4b24346d1c22f131536862ec919c9b3b267c380899a9ac315ac2ac83c307923584254484f8e0216a44274d91878e0f248dd4d8f932624841bd930c9b17224c27c899291ff0f141e486550ca623fc11789309ae724ac1e383c3089a148c01383c300320f1c06684509ac305043264d5d895219240a24d57878a0f246a8c1590989352e39780fa8a7f1c2429f467787860f1433b840e9a63180c6984d37922619fc6c689329a630f141e380f108e5348e71d8eca88ab11544b84d138bee11aa678c20d22cd33bea13847a99db0ab41a14ce980fa4a72673c0a7088533962fb92ac8e4714243914ce3865e2c42670c6612639311617f92f495e30b941a14ab79f1a1802478c8f115e22adc1c38c4495e30db45784cdf8aaa478266ec1231f4510de075843699b34f5c74685751d15335e76186691d8d33567a78f4c832708340c94cc1875e03a405381fc997317341b04cb38152114264ac1c526653236202855d0885322e1e283f5262615c263bc57f0af23c42635c5790b1a42b2405ce650cce39a21a3c709214909661a3880b04b110de21b87508f8b13340a787c5097131a62fb937c98cf039c6c24c658b62103a626d03908212f4e1908bd2988f055c96c49c995f627240358a22987f19849814c3d87de3602300c601207130ee13e8256983f02a42e78268983b45443c44bf9a11e03ea54fc4f903a10dce54f937506e62aba22fc55f0aae16e207ec78d0f5a11d42f580dd08be037423a878d0e5e03f4056845297d314dc8854be5a20e0b02277c47527cd123e1a18fa68337066c24784ee97070a2412044c1898210125a9c09f15db4ed4237479181ce42641f793a50822111c9bc41d38072511a080c283229e1e4207dc0fb03a6040225fc7010f121e2c40b8803097e19d2575c3a7029a1d1a574c1eb06c12b9e37f818d09f22f1a538c65b061a0c3c158834294db0db484b818b227129ae123824b0ce9292e11f823d0aba4a4a4c4c26501424d924c3c2d7068526164958929005921ae4358867005925fe4bf934514cd25fe1948335146905ce0b9894d84122fa2153c111054d2056375921d06191f3e3e78baf06de2e0a3e7c38506d630ea3dec5d921dd1ea698f84c703fa04648c447a18afa15e42bf8f508dab0ccc52546d394f60cc463b46cf851a0a4a365c55d0aaa16d233bc5610ab216d2325c5630ab616d2310c223277518067d18f668bc745147708ef48a570ebc38585f90ded0abe15783068a27160c2ca84070b71141e381814f1f36283a282d40d1d1913ce1d583ad05ae0aea1adc157075a198477a86f7061e0ce41ad925e89cf170c2f14491879a418c8fd448d843a024c38744898a6e14e4203819e890b059c43a43f19b6612a21f4c72725350f9e22d84ad19150ed67ac8810858b12b41f641f98c2e12120eec447007e033a0edc3af0c021bda0ebc2dd1f4d067e2ca83fc8197032c1da81db03ae144c29e81e10936067a0ebc3b503b612840eb41db819607e4298852d03b6075c28a8cb283af14c40fc852d0196319c1da86310d9e075c3659439215e14ec5368ae90e161c246718ce1091a33920edc0cb03b607740f0821507ce0b140cf43e78a02032a0eec3f10195076e06583f1019607840ed852f019610840fc853115ce12440ee850315b107761da81dd0b0207e429880cb08422b34207841900aa156c2ac853b0db22b6427983f908ad0776065842103f214c429783e907e207740f18215058a2b9c8208acc858b121c06583e703f20ed431886cf0a62075c365852f18ca337453583870a0214ec3e7870b066a0b1466c43e981960ed41f4861f0c42140497e853c8843141c85743e9819607e4298852f03ba0fa4243897e87d314bc29881f9019607741e483f103c21a342b88501090e13cc2168cb087cf1c24282853a83bb0fc40f081db8a02067e27886d90a75032e0fc83b50a6214bc66b80cb07d22bac0ee83e707ee0fd421085a30a6214b466f898313021a342978cd70c62076c0eb86cb090e3e8c60e819f14de139c321864124f22fd46758ce903d60e348bd8f69103613dc896419f890e260c4c08489033e455a273c5311302260c2978cd70a5a337c2438fa3183a168c31886cf0d9633a48bd8813102a1dc44069111053a139c0d084690cee30f2273c98313021a3427a84f1207e13dc285836519d630f41bd86a8891312942784421819607e4298852d19be260c4c0852f19ae) (ReplayFast.packedGroup 6 0x75442b84550ab215ac32686710ed61cd44cf476b805600640d281448e6b22fc44b46718dfe0b4439a876b25ee19c23b5c56b0ab2159c2b083c50792194c32a886d045e216a39ac637257645a22b7c32b066e146a0e8c37503a211560ea8381070a22da0e8c1d506ea15ac2ac864d03a211549ad850912e111561ba8455026a362a22ac2d1133e23e44c98677065218dc49787350ce10746013856707860f2425488bf0a02145422a88f5111209a41c688ff03a10dd609d837489bb08240ea437589ba0dd4449893f0add19de1e283c90ca619546d2456f89ba0dd46b0889289bb0dd426e86770ee5137638584dd15523f7c41c44dd920e03cc16880210032021c2b7437586ea132e4d1876b12f90dd64228873133e25c43f3884d0996239c26e898301be17c41ba44cb9b560b440e883351eb6132a3f3cdab05a20f0c1e2874706ea1b442f6899b1276260c2f888e703a20e1c19a8f5725b6168c031841312a5132e19a8d1086eb1bec1008dab0fd20f141e383c90fce264c284913f09da06240f586e30cf2132c1ba898a8fcf1bec1008dab0fd20f141e4852d0cfe06340ef92c10fce24343298da28e8f037406d8746908b21143b9c2d10ade008400c808a8ed7145498a452f8b52283a258c2d1095f018c2b7445585a222942b78027251e4fc21b8c33503a90b461e283c908aa13140f184af263e1b6c2a081471aae08bc2b5802b0ab2159c1e18561003221cc4cf890d064612a43188f610962268c324814511f2302c490829f05de1dcc3b582d106e22342258c4af07920f0c22a8d57078a13140f1931f0db61504439899f095208bc7b08631078e1b8c27681eb0ad6156434c86fb1ac2362c326889305ce08041b08d8e88ab12c442484af12a614bc01383c3078a0f1c208928f08a9218e18a934a90930f2425783c3027612a42b58559042a43f4326452f826a12c2277c5eb09dd12c6257852f131612c4257852f03aa159c2b085590ad621b401583c300320f2444684a9028a263432482e505ce0cd44c783871ca914be2978849099a21144ad484990c6211648386768963422c6b044af9092254c25884af129e009c00c80d1004e006429180cc89632124258899b109221cc25780ad09ee15ac2ac85670ac225644b882010a4214244d1899311a21bf42ec935e896321244228917096214be43984cd133d12c64a7892b126e07444248845122e14bc27b89710fd2267c473865301b624ec4c185210a4614242f889a31126264c37d867f040612c43f349379092211448b84f7041625c449d89830a42148c28480dd1346224c4a18992925721244264907a62224aa424c519126e211448b84af099a145442448e1870e2b9a424c02b0042009c00c80cf10d6253c4a34845908a14644a983c3078a104442484af004e3eba424c845034a14744b24845878a0f2426281e3263e1b6c257802707863e244a9928f08211f3626a87cd079d1fa61d183a903a2239a2f6c5eb0bda1d1e4c18d3111cd12be4228971108a238428b890712922584422931112fa253c42489750fd21bf428089690cfe1d1c29784f70a322224101818d096212ba3a3c0dd01b61d1a4b0c515128d25264a4893691c30e8c1d481d111c125260158021004e0064266896092570f0c1e2892a926f14544bc492b95522522483c92b120e24dc4ac49658a46224a483c3c5263e0f1c1e484c503d61b8c27a81a512ca35fc6ab802b0042009c00c890712c314544354907920e145410083c5263e1bac1e383c9098a07cc23981eb0dc613d41d381e30db625e44b4896112fa14b40c686fb0cfe150c849897510921fa406e92c092cb145c290897092bb1cfc3ef4959927e224a4a7c0832745252e8e2937692870e8c2588942929340dc20849438f1a42da49fc52312e124de28a85191111241e1e283c9045e243428a890692674e0c1c188d092631bfc1d947df840a1f7a497c67f0dfe1aa2495c3c3078e11444b24917931614544b24913a10e460a481c0b5178d23fe27b888912d225f4102818d238a42da479c1f10ded23760848a428f4f116c94687a720c123260ca835c917f0f0c1e48519095122962b585590ace15841e283c71d4a3a5c758845b119211ac23686dd03ca3e24468484587860f1c228456fa74621142b78dc9114a15649d185610b71229676188a5110b092c7114845908a3722441c2090e062ffa422d3a3078a0f24117894b108a220c442833903aa218c4ad8209029e1c0c9fd4885a7463984441c8a50ab215841e283c7049a3a9474b8ec30b6e3ac449d8948908b4e8c479856b00560f1c1e48ea51d76211448182bd1c9e0a7c48b84d91d82221472782c9094a3b1a422d3a311e621140ea8325114921161e483c3108a18c425481d51106221673a89530392145c1d04845908a0754441c8f3070222144ae908b12a5211647981d505a61db44418789108a485c4a98aa912b1220e1e283c9045e252c79e895a90c307140664673841219ca421c57d10211fa62f685eb0e8f238469889608d03082419893ac8a17009c2b38269204113761e283c726f112ce2858d9083ab0754765894283ab24dc0ea88831256147498a41d589ba074446e83a9125624fc47f86fb096624dc0ea86810fd21df487a88be8d0314b4298893317aa24ba0eac1d503fe24ac945893683ab13741e483c71226))))) (q (q (q (ReplayFast.packedGroup 6 0x9f4149467b8cf610fa422c70b25f520e646a822504460d740ca883910f11d963b287d6907b150c294483990720e1c45e4839842220e440d8229113520e63f488b89037088470c480784e24f0a3f4c2250442088c1af835d0dc64be23f3c25511a51f861118e2e8f7b088ca074747863228ec485467d844a088461f84b106725042258c225044230fc51d9410874b09247144211874a084445443a589620e9414782111096088411184b1074a17e414681ed0422089446789350cfa19dc4d09421123e267438194148cfb12c41d282210bf2088c14680d904221d1c49a820b119e1e34397867d10e201ac07c80ad0e6919f625883a504420a3c2fc8223051a07b41088935119e08940128017026a19f40668891016a503c4ce83331bd61de66ca82e10ee350841cc4747874a12c4147801f002e018c0428135096208841118211126a082c46785f9051a036433e8891062e1cb43c583b70e06267233bc6ff283d188638386128a2304ec19e43a5874a08444b640ff81ba03fa26ec3d7081d0e9614d8211074a19dc4cc84b10422137446782110bb2268226ec0e50c421b9426e8e7b0cfa1444a0b44dd85a213741cf4677874a0b4425880e50c421b9436e80b90a1e19dc3a3476ba756201c90b47478d7e115c06483988cef0e9428784b101ca188405c82d10dca1bc436e83af0d7e0e64064820f032e043c00f80171f4a35da2acc225044649fa1d2c4b10cee1d1c06480250ad20e9422185588e8f12c4108867d0e8e1dac3b889988ee725743c64771840a12c407286210bce08449d485a913391dae10888908e8f084449a4677896219dc064867d015a00942b483a508861d1c22684f70a421daa3a3c0c90cfa04240728621044a156c110856304460f5c2db8e27279e365405c8399067a1c54a104677896200942b483a5088608442ad85630446114c22884f70a42148c25083d70cfa16dc46093f1189e329c3a382731c7a199c72042118962084433b80e50c421b7484f476b8e8e24e445e85d912811d1e3a38895134a2b9c4ca47478e0a1d1c44c8997031a2f1a3a3c5d910f22b9c466474584120cc40ea467d86ce19f439c88bd11020ddc48847398e7221e41b688ba8e730dac1c1887e8e6b088c0e8473384164eb238ac2250442088c0f581ed273d1c4645e894106f2244233bc4b1042219dc14d46a7866616a40ea467d844a088c1ae835f03da1b94310467b8a06110a33bc221044617e4385828d03ca4272338d3d91b6d13be10584ee842312c410880e5276a1882108c847096208841118211271a19c44b985f9051a07942a146718ce21c144944671910e12c41d2895f08ea17ac06e8223118602d4804940521ae24a2108c3a50a3208446018972874b03c430186208423211c0128569087e257c29885eb01ba08441d286210dba41da1d2c225044230fc4b18029003e0094111801703da07cc187864f0db61b8c60890b506ca25dc435896712321c040a78207074a1a0c0c790228423257c2f585310422211c112822104462414338828d03da150484586f90db225ec4bb892906ca1954105831d0772468c48c46718dba3f7a258c4b111bd17b611193f08ad713dc84844b189620d1c47244b1896242c447245598a46114a26ec141250912c647585590962137445988db10f60e7c16888e309f223942b5870b0f7a23a22b5c8b311b6137437f88e3031a13e4481909f1079159e168839e8ac30324148455991b6081447290b110f512c614884b109ba088c459940f0192237a258c4dd044622cca0793b1002e009406680ad10f612c447590e311c912c626e88db0dfe2b9c47182d111b212c447244dd9166236c1b5838506fa236447584dd11ad145e37e85d90d4d05be103806b02dd142e37e8da085a3068416844dd844a088c1c990508967109c89044b1840a0db41db878d0e7e4154257c217215111562fe828c82630064109813121d24624060810e87930adc1b243c786c20d742e6923e878b0a0c14943c399522b4427c8c9c86eb00ec04443718dfe48541d9436987022b92177c20504062762168c22504461a541b2422f8fb20ec20eac70520fd05161d1818d182500ae06d87452845009e33e867b0fc1008610493ac803300640a28e3b12f1006601081450a2e14fc01583c300320f248458d5c804300840a282d1078a0f2433b898b045e355c48688730646009c0ea8d9d133617b41b4889305de1ce440d86750b5222aa177cd5710e608041e283c9045e24340a682d105dd0da648684b3132614b43f486770ad600ac0a088f9057a302c4908683053e1b5c3bc911083ab13741e38c6713060c8c0a684b3132614b43f481d5051e239c06f8717031a063c449850b124107563c2837112421154449814111f207541b4837488ab07541b6938286e315ac2ac85670ac20dc4449893303a90dc6292839508a9009e6ab8873078a0f24117890d06460534259899305a2213410380270e660bbe2578174804f21343a3852d0fd21dc438b84b105de063c14e8c0b124100860a280210a7e38ec4b84021828a0dc40158021004e006471d886a8963224c3f4884d031a1d1c38b437189620dc40ea814f05a2220a265c5770e2a1f7222ac70722190dd6104870305a21c420e8c7ed1b9d0516265856b0ab20dd4326802b0032074422a88f9117e051222ac37503a2) (ReplayFast.packedGroup 6 0x210449a8319121520fe10882211cc2385c33e883e90d70d0c108883904aa21ac420885590aa216419588ec90ab0c7c18a885490d7005c00f82211c4e021408488369073088c4358343107238b2435c1cf044620e41708e2c90bf02e4310485b840a13e4470827321dd215e10490749083084413e82250442158c1118307268207ac371836512460cdc42e48398442088c41c483f8452242a41cce13049238f241bc22327d520ae183934103d61b8c1b248238422088411483191c2d206e108822111fa217c114831f1c2d1f9e3d8847a80eb1f9c0648017003e01d409a87e9a196022a3f3d0a712d91f8661f83408f7b08947428e470222186c15547a79a1a353c1248d1a8a3f37e471e82731d99142e0f788f287530894110833d0a161df203ac135075201d410787a70a3e3fe23d3c2211c4e08941a08c3f003e158c202841687530ea411082230ac24ff406489448f0315f43d3477f8d124e6220ec70308391df694281ce879306641e444c18b3a13023b1c155287d077604f81dc8a5714cc29542af82b60aba2fdc509266910de2fd843689e7045c279475f819635c23acc0cb1a791d1e00c827d0422416239cc5f9115d1c469e48d80883b0cd420e41af841206ba364c3351ead1b1619a92da8d570c6c8d045618ab6158c2dc455985c20cf2285c6e3061d01d688f851f0b460ea41078075039e08441128221134224d428587890f0a1d4c3ae85611302441483882550452247c485855907221b8c47b830f064a4e9403182508ac3156c2b192871ff2102c2dc451f839e072c064919b12d9142e0e783670dfe1d1a1d4d11f119d01d610880751092147c1d48255119d0ea642482251816246429380c92122245213fc57d0bb501d6108827d0522089460581cf072e147c03a88f7039e0d9c108891f126a260419291050ebe1d743be87850e8e0ec436290be839f084428581cf10ae1b220e7c84904fe1584064850b044a088c0e790510751142e13f82250446073c82888490d92142c06486ab06d62462355c84904fe142c06489288a171b2410886ab039e089411190511232095428546c991861aae13f81cf180e2122285c2230a1515861128223039e414448c44df81ce1d4213fc27f1102137c0e785610d92438c35546c984fe1dfc43c46ab84fe009400b8879019a1ef226fc2250446073c828873884ff15840e7827f20f2211a13fc27f044a088c0e79051004a005c41d883f019a137a13fc6ab01e6089411181cf20a2009400b80cd04fe0ea6a0788ba84ff1b2438886ab0ac20ea40c6852d0406089411181cf20a209fc11282210ec622e461f88cb029e1d623b1c14d0eb314fc42846c98ac21b240e78225044641443c0891c8d931c441d48561039e1e0446643a981e6009400b80cd0406084406d8223016a500c3ac427f8422036c1d4871703be1e143b193770d921c0c13f87e712451e0638490fe8e2303cc1128223039e41444888025002e033426f88bc8d571aac1b6837711791aae1128223039e414439c89108ac3233c2b082250446073c828821104aa247a2b0c561044a088c0e790510d5622f22b0c2250446073c828856112221aae39c87e08ac315841bb87e08ac3089411181cf20a2220439c8e2e8a17500c1118e3e89bf088c1bb940e839f084413e82910f0212043558839042224d448f82550ac2206c26f81cf10561e0435587110a1620e23c0c4df0e2220e43bfc2232762503a2b0c711103620e41118ee90bb22662285c2110dfe1d1c3c2875d0ef64414840891b21ea222a26fc4df0d56246441c82110d561c4413e8223281e032414b911d123d073e3558839042209f411181cf09be142ca0185611231142e41c81cf0e22088ca0781c71e61137e41c871110ae08420e7c1cf0e2220e411184df28064ec42848e7689bf1c4473d41cf9072206c38886ab0a160844440888f10fe19fc12a915d031e073c3c0877f0ef622543c187610f0a137c88288370836319c445450b8d561c4441c82110446142c48e82551c5d142e3558711103620e4108867f031a1fa4488825521ea1e043bf877b0e7e1e0c3b088232846137c2858841083624e4633910512591fa60c68711103620e411186ff040a21ac5e346ab8e22206c41c822504460b441ae87e9032a216c355890910fa081427c8ae710d74fd487746ab90e20894111835f0db20d740ca82d110361aac27b8b19105721ac44846ab844a088c1ae81950d5602b4108885b10361bfc0c4871104422f1c43b82291c311aae41c885b10361bfc112822306ba07841af86d90cf206541688711280621b487886ab040a20ac43b878f063224c2436c6ff09ee15043a38787101a21b2438c83910b6206c37f822504460d740f0835f0db219e40ca82d10e22009400b80cd106e500c3c3880d0d5613dc2a0886d91221aac435c4f91321216e3f488fd0e22088470c82110452227a388c81b107208941118385071e1c444648880903720e411282231282206c1b58383124a232444c481b90720844458881b0452243c3f4892510af09543f048378dfe4ddc85b8836909b1c2c84f484b8f564752424c21104fa0a4241cc8cf1072084413e88790522084413e935505251d1e1128221076e0ecc104831111521d1c4384839919e235441c821104fa22f445d90b70f1a1cfc4238291233613dc82a48478422)) (q (ReplayFast.packedGroup 6 0x22de00d8088916b0ccc54148b3894e1aea458c5330a6e4722457c5330a6a22ae6668cc309f22b7a452cb5f0c6e2d7244fc5771abd226e19985a90ed522669bf8abc83af0b8c0eb4897806e274a44acce111273b848a248918a424722447c0eb01de12c2446c1171929222e16082bd05ba203a444c58124ad221e22492a691072a9c27c8bfc83b30764187477d8db21c1c3be48818d124b5243fc2731da121f626690e090b713e442d487b83ca3e2243cc017114d21de00b889a90e701749324871844e40b42cb83d290db03bc01648638a421b0242ec0c1018a054a42dc18d20be1f4c68848599dc23e34a1a4855888e3f4c7f4869124f6143424e926e90a7005c44f435b8ac6165c2ca8061005907c60f8835a90a30d5c1ce484781364d82420c5010a82078c8a94131824a04c241fc0c3021d16662cc93be8033006467441938032064a0e9c01903a50fe600c83f88d1b006434647bf80321efa234c01908d120ee00c8fe49073006488948378032437241ac0191f5120c600c939690570064887482380324cfa40dc01926c51ef600c925c8edf00644184755803249b232bc019179115c600c91988adb00648c3419180320642265c019231112de00c917c896300648ab412d803204b21d4c0191f9d0cae00c901885a700645f842d1803220d213dc0191635062e00c8f9081af006406b416180323daa0a9c01902a5023e00c8160805b00640164075803215c2032cbfb0a35005e108827d0522005c0148065063222f2032c02904f601940478017039e0d9c108827d052622f403a876f10f202e410283b10f121e143ba875d0cae41c446588c7187a2302047c1cf06ce0e441c982d110f2235446688bd040a42dc27c818d2389019600b827b0052073c1b3821104fa22d418a8293052222f403a8879040a0ec43c487850eea1d7443190711196231c94383ef1181005e13d8029044a007c11080171172019445a83a9105628ec428832b108e12c441d8085031501960148221044a22e461f88cb042209f404788d3108e0194148418b80d6374a032c029066e0b4c45d84cd0ca6053c161827b039e0d9c1088225044201d43b78879117a1a64100818b0e061b2436283b300ca1e243c686491c2a38ac3e391cb0c32132c25c42d3899a194c0a781cf06ce084413e856d0ab615a42b1839107260b4443c88d5119a0a4445e8201216e1bec47084b70d8a234405688c700c64fda13dc8470eaa0b4c10882290052073c1b382250442023c42488b904f622f4420830711a6051c9d280630d89023e2b6855b0ad2158c45c808f10a51dbe0e78075073d1da61dd928d006a41f23aac211045200a41128221117230fc46583a914762144469856f099a3982258c075096117b62d48e6489630e640e743a98052084413e834305260a440ab83a920f2233a169c211045200a413e8025002e22e425882d306860a4c148815700ea0ea406a9123119d0b4e0e780290442089461f88cb042209f42b18a3b26822144469864f099a0b4c05f44b1805208841128211045222e461f88cb04fa158c047885104f64d04469864f099a0a44169c1cf0052234c1b382210212389c2d186c9117909ee0148221044a084411488b9187e232c0478851029e073c1b3827d06220a4c14888bd11a6210410486c50ca6092c965408f844a088419c8a3a8053073c01482e10442084404782291c2e0c64190893c811f12c4112822114762124014822304f6384c0478083120109ee0e783670422095447d883f07220b4443e890910b623f2014c21104fa0a442588225044200a451d81cf042209f4111827b05a621b412a85ed11f60a4c03a83a1201e50822f6c211044208a418a8e1685a709ec2588225044200a451d8109106e0c9418a88fc84f712c41128221005228ec476882311dd08ae6f3885d1c5100a6108827d05260a440148aa911ed00a61118225039e084413e8291052601d41cc83a128421a2c38382d1068a12c407986050622059c1b3856d0052007c2ad80250442158c00b85ed0b4616e419e808305d630fc4fb8493015a03541eb852108221aec202863108b20b4c3b787550eb60944127827b04561cd43de8e8310b21da239ac57d10e917b600c81cf042209f4148829300ea0e641d087070ada156c3099343067912c642485ed10720d0c108827d044a158c39a8109021a206c9a084b10db63e2240dc855106d1cd642488390686206c39a486d8442088c0478e128e6b08849fc82230e6a20dc123886b9bce21761398e128bdb17b440dc8390686084413e81cf004a005c149807507320e8406a882b21c6206c411890a90b31edc23d4841955219f241fc1cf11f60e4c4874839839e0b841088221044620e470b8e1304aa210440d88230662216241cc21104fa0a441498075039e08a441c839305a220ac40d885910fa243c484833111c202b441b482b842209f411282210ac6088c4154839842208a441c827d05260a4403a85a3039e0d9c11280250442158c00b839f10d60c1c9a0864f107e4e9406a90e30cfa023c12a885d12221b24491408f844638b4123808e907f084413e829105260424554883e90d70844111881b11f6216412a83311c5920fe11193f10cfa24d44858341104520e6435883905c2073a41cc86b042220e412a8017003e08847138085042209f41498aa9107e) (q (ReplayFast.packedGroup 6 0x346408b86391a5a15fc0f48d53017a34240e393331a8e060c3338d0321a635643cc86a1244507a631c8d2d045a3464163874b0f261e7c0fd8d0f0b2e0bcc906902f002207a23a5c57f045a346416382c3033e35348698d030072060c6cf81c7251a34220fdcd470dce14e43a581e9253e07ea3a5c0110ad607ee4678d3283d31b9c31c8d2d045a34642d782c3033e35346a386f51b3e071c2918d091a0607ec29981e91a7e043c07b89ec8deb340c86987990fa21e7439087930f3e00cc0b3813509a6012446783f100da34cc68480f3244a15aa269c4d309a11b9e6a185af833e12646a642c7858e3472116c22d05920f061e98d5e845b34941638d1d033e353425283c11abe072424c82c31a86351c2d78d090dce128c696857f006a1bc42b5822d1a651bc600891368dcf34240cf8d4d0932350c0b381831a0600c431c8d2d21a61e4c3ce87bb0e4236a46c483f180920fc40364639833e128c6a645af833e35346ac857b0b5e059c0c18d9b1a06067c6a684991a86072401990d30f261e743dd87211b52362469980490ad601b400d80f321c916be0cf8d4d039212646a1933309460074696856b1a6648cc6d4422d845a36a21e0c2c71a3a067c6a684a51aa6227c6c98499043e350c6af83c10c36351c333874b0d3218e46ac880911961d32163c6ed0622067c6a68d4709320b1c196832503ee14dc1898c6f061a089c269cd43095a3622163c3d3033e35346af82c71b1212646a185371a8e12b43358b56858f351c18886ed03ee089c18683d3033e353424c85af1a86357c3358b0509a60f4c1638d191abe0b2c69282c3228e0d3468a888d11763422269c1f703d214e40b38187253e34cc467944d09a516be1e982c70586354c33680bd033e353424c83110dda07dc113830d03d2350c6848d19007a071c08b8d9f057a059c0c384a30abe34b491a85af1a66341c26943d3833e35d2184c2db1119067e0cf83091a5a129c378419f8612354c2bc83cd033e34743ca87130612354c1e985af1a8d0f4e0cf8d1d0f3220041848d5307a6357c33488c911a90fc607b8d3e861322bc29c830907ae1b9c1f886f5253e1e92430c14121c91e966a38d2d1b12340c0b68247231d1bd61f88d328ad714dc29c86de87e30fc4457830907ae4bb21f8c3f11b66159483288af0ad60c22163c2c71abd0fc66a383f1061213dc45783d709521bd40cf8d0f0442165c0fb86ed0f4a0c2c3118075022e0f942088221115e0f5c27b8053007200b4218844c8f4b0c2427b88af07ae12a437a8d0f1ec2419c6a18d2d1a32340c6d480330f8248c237ac8af07ae1bd46a388cf1a851bd627b84a90f3e1e4c37a8d87079a15f46d746f58f3e1e4c3d287c1033e1bb40fb8227061a3d841f286f5116235a46b683cd079e15247b646f58f4a1f046d48d428dcf067c68e46df8b2a101231fc4ad119e47348d54309833e347431f819f0dda07dc18683090a662cfa31fd04d07e316041f844898192432a1f8c4f70aae160c1f8419f8912067c46884f707960fc430a8d5f0afe0f343cc88010c7e1a8c69282e11199067e0cf8227115e1bd437386df10e20f4c2c085b907ae2182469c3d70b71234646884899a5a351c0cf82271b1222bc1eb849d0911234616188cd879613dc46683f11a8e357c2bf83cd0f32200430a88d111a6354c33388d491a7067c1e584f707e2155c82548d1833e0f2c27b88cd07e2351c6af857f079a1e5438985370a7240e430288d111a6354a46acff51ab1234e22f8d2b082123466c991ae919b0f2c430c49f0a6e14e40cf9039044e13dc37a86e70dbe12a443883d30b0216e482584110306412414790c08ad348b4221419f8ad2067c6a385330a6e060c8b944899a8612b42998537192d067e244819f094e34b20cfcd471a06343c2b4848900660f3c3c9879f10c2354c0cf8d33119e46a2430c8c3202a463a0cfc5370a72067a3a5c0bd11a115a645783d709ee11342b488af07ae13dc29b85350a72115c20c840f013e015464645698e9600f42b48489093e0b9445783d709ee1b9c36f8d0f1ab234b46a18d470afa0f343c9879f119e34cc2ca9001119a006c8328cdf10c21afa467c4ad1f7d23066878d591a6634b46848d431a8e0f442568a3c8e9715ac4574569915e0f5c27b8457115e03cc24482e507ae13dc37386df01861134832856919be1afc927810902ce12c40218d2d1ab21cd468143b581ee0ed20fcd43d001a07e2244c6df0dce13dc35d86f10a6e14d46af8d0f1ab215ec464821b0d3e232c2448d39119e0efc3a5879b119a34cc1e68d2d093a350c4608d47095a33ca466c8af09ee2332244cd5f1ab21a7c464857b0dbe1b9c27b86bb115e48a468a88d31a66122422b83f10aca4192469c8cb04360ef42c78fcb1f66349413988d1a47a3422467c8af09ee163c69988cd89121132465c5c10b8634e49148d149193185430b8db31a851bc66af8d5309ee1bc437386df0a6634fc35d86131ab21a7c3038cfa9133226456b48c784be0e62461c24b1a0522c66b684ad1ad522be27b86e70dbe230c35d88b1115d230e24f85330a6a330c5d488c31a1223049148d5904e63452461c5330a6a330c29c8fe9118334e426c8d42916314cc6a388b1026a298a458c167116122fe4bf8c61148e0cbc5ed48bd9f8a12a245dc2731ab122e601b91fd0111) (ReplayFast.packedGroup 6 0x58c46584b6848b089c68681fd02c209124b1c19903f924f649e94350b1639b24b0c243107205840fe495f8afa25766778810927f257449f8abc92bb0e141c18ad692b7070c0dc81fc8a8b00cc0248544929302744a490e492b34a541c18385151115160378ff10e361514903495388b6253e7bf87cb8f9611ea4a4c09d0dee06ec02d83a882cb05940fe47e78f2a116c3f34947822e0dd24a2ca7106812506737845b1cd924fe1c78c54927b15e4856493ba56609044169358927301242c691f4926f20e40fe4935822e00b2499c10b020607f2498c04f25fd24be6fd85751bf124b61e18e989243035c35d49118d1a1f02482c2b704c600b246ec0a703f9220e23484f08d4b1a3427646a38d4a1a8c7a546e9811e1312367c0c30059028e05380a31175158e7b4844289d722bc2dc4019894600621bac871057902f686385930b7100662b1810d06ea00643a586e10dd20eac084840d236e129c22986bb017a13ac8c88ab10dd21b8435d8d7d1af235eca07869f174513ae8d9839a83df15ec44f40198b061034275856306ea07bc08487e300a6013c00f91b70076114c00c86ce89d707bc2b1810906ea006c8db84531106227c27587c09107164c48247e38c1e4d1a3e0c5cb08851eae171833c8b23479c4604563881a0dd42c185b928620a6c3088051009e006c8db91e7115e023446e856308a515ee27584428ac7110c27588ba8aa30ef430c857b0d3e1f8c3ab85db0c0a16ea0fcc57b0b820efc26c86170fc615443d587c103f10dd6251840d126200ec0458905026a129c49085930b2224bc206837512622414496803b011604d44908563093a24442ae83ab051e099c1ce86e903de466c278888316e2348c6bc4563807610341ba808b120a24c40bc8562926310342dd492d807610340458135007610340458183094e248448285930b2e16442af840d0076022c450892d0b7524be44683990d8124b609482bd1ca624ae1cc8929911a0e82492cdf11d3a09cc71949239562503a490c40d007604ec04545638b26158c1098105113e07f43b7900b123f067448ec1990059246e25184529233160c2068d010076242248bc0a70881245629e853b03c6465a18dc31b066a306a488c3ab17ae2f845ba839b06d63482487c3ad02ae07f2486d28106bd242e10980e503f924266c092d08033043408280a9244e0064045874b03424072483d03f08a10fd61fa8c649053063437e838f09f2452c414905e920b160c20685b892031d1c14648ff8506307a47ec05b00ae07f21dac033076923ee2bb8f6e91f3014403c804f0ded23de08681fc91eb06c40fe48f38072237a477c0f1200923b605281fc91d72e5c474d2d71909239e21f843d0b9613c2472c1fd1072237a471c6eb0b3a137c200487386262c3428d831d162101c60388872912f01c444b459980e2166246fc0712549237603888dc91b701c466048d980e233c20c9c0710325235e0388c4491ab01c44c447a980e21ea2468c07117c9076e03881da919b01c44d348cb80e24daa464c071285d230e0389424848b01c412248c180e241ca45dc0711f4922c60389260915f01c493a489f80e24032446c0711f7921c60389106905b01c48b343a980e20ea2090c07102410b4e03882d282ef01c40bb47a580e22fda3a5c071204d1bde0388a428deb01c441646ed80e240b2373c0711f3918e60388fcc8b5f01c47ca454f80e23e4a089c071022515360388f8e8a7301c437b41fd80e207f205dc071285e02ea1e0c0391b2d0b1e01b923a83ef3e345ef419f88b6012ca24847a823b01c44398400817b01c460f80e5203a476c2e780a90446043c0fe82870076409c0a9802d01160474204918b1b02110a038c539033e35340fb82c7079634fc03880ad006a02f494f8d591a6612643c090071a7223043c99229218a3e0461d8d1480e3342416380710afa3562038c2c70782354c1e6879910021b9c038819f1a9a351c2528d5f0c2e46fa1e0c53903ee4a7c1e08d3f058e15340298d331a720f3422d87931f0e47540808d148a9b14e40fb929f1a1e34cc1e08d3f058e34e41e68fb50099002e2a7854d0846002c1f5456b8c0e3eb229bc2e3074114d62568cbe8a671e241e9c75304a107de0cf8d4d094a340c6a381f700e2067c6a68d5f119219ac25183d289a703dc43a43c1833e353429a8539246d07de6a383c1033e3534251807103ee146c3338d530a6e14cc5fd8139033e353424c86e70dea34b20fbc13b03ed08b620885950b6907de68e822d033e353425182d70a6e07dc37685390682313418743f18aae16d21e9cfef1a590b1e31c8d2c858b112c7cf422d80e214cc29b917303f704ec5f341c7a0960c3a038c1fb00e2071c11682c3033e35340e486f11a3234cc446874a83f7067c6a68d9b1a8e07ec68185af1a8608b468c83d31abe01c40e382c70586067c6a690d30f261e7c46782c51a1e354c90681c90de101c66a381fb0b5e0f4c0cf8d4d02ce128c0388d5f1a8634b4681857f00660f543c987990f3e1f4446784d280e307ec0cf8d4d0946059c1e98d5f1a5a34cc6818d890066434c024879d0e4201c403688c301e6354c2b583f10036414c684474b9a1215ac05e41fb838e0b1c11682c3033e35340e480390306367c68c41e98a460e820e3c3d31abe34943738617058e08b4161819f1a9a)))) (q (q (ReplayFast.packedGroup 6 0x225633088950c722cda6c3c56109610f263648115055e4fc455489f71fc64e94308860f051e0bf42d885b31b0e0f24289867da28a34da1e4d3f1068619f42088ee114e201d46c486e30cc20bdc1b291c908ae148429183c89b1318e44e986f50a72503c2e584510f9d361e14786c9022a4e9455493f1055e0bf42f18b5510d63b846bfc4111a6f0f5c8e4486ba7d60744123886b27f10bf69f891731a6e30b433083431dc20b5c18742afa74a35dc1099029021e0cf407080e3024e04dc17081cf0059045615780830ac201dc14790c5020a0434308860f05fa0eb44878115030612c409d8a3b033a23326bdc0190a26246217ec6c9055e020c413818327d50abe3648d77051e4314082810d0c22183c55493f11af616c42d9807900fe102c20691452392504422884570a42148c15783430792266415686e305fa263c1af843115cd0f261cf8ab5281d0abe1d68d7d0862172c0168161055e0f248a4925f03f935f61d68075131e21c49a04d7ba7e215849619173185a3e8c6bcc05503a535de40f834127d528467408d711cfd1b2650886c90426043c07180a1044612c26bacd711c96387c31f8ea29ae3116c23d87af0f723e1c3908f7900d9357e7108e4d1d2618fc7574d258c323ae2364c28f183e319c6928a110d9216cc2d886110c1e2aa46af8d7121920d0c8e48ec51bee09d41708e749ae716cc2d882230c22183c90582fb003626641324d71875a198444a85cd0a71357e554828f183e319c6928a110d9243246af4d6d88b6418427e847a9abf178c8e494069aa74ffc52446c993ee4e9460f82232862099c134930f0036043c9059209042e30b4a1885a31aa60d0c156830f0c9e1b8c4c783610b060d9c2288c8718921b245284d539cc20c34771898f0b061142508cd25051e04340828a110106243ca18929094230a3c60f8c67003211448628105021a3494308860f1dc6354c2d885b300f201fc1318ef51cc22aa48e4426384462fdc1a18a11055a2664371898f06c2098c48e4d53a8624b12692c6111aa6357c69290931ad934964fb8fe30b6616c411186110c1e0a3c1098d25021e266482d86e30aca30c47f0833d05c24e1a6b6cd5f1aa60a3c60f8605103e43241a090251ada144c73093a5239212742624d6d9b7a39740798b491fee4fe46b5c57d1ad350a44084d619bd609d472a4d5f9aa60a3c60f8c6700324a7c041881f0682357672e8deb1cb2396c72b87811ccd354e1478c1f28624c3c6a993a5021e085c109881f0682355c2c185b918ca35668b98e609aaf11446414d53851e50c41338269033a0eac98788bb2585353e052802c9a9b093428f4d47a81237e26a1c08b25861d2c1a982649a7f34fc13a826f1dc934fe77882731db934f61ab86bb074134e62828cd903a24f5449249238732248a69bd3f10bc645ca5fbca11075a2f941a98bf69a6750d41fe926b23012fc661f94352289286e8b98c2d286a30fa508c3ad04ce23542e68bf0941b28345088329143534c6761824d1b9134b611f823d0aa6475a5e9c8730a360ccc5e94d2ba79e4f8413a86709a4b099c2ae85cd0a72099c46a856502b2198a691d33b25910dce1bb83729863164c3314c29846e00b255dc36b070a2aea3e7c7cf18520de4631437787060e3c1bb8c309a3b099c132855d26a5345668a8c5506f2309a68cc7070d7934561c2836b186d0ace975893f0566083c06284cb1059343e1be838907162b22529d1f30001280652d8a4514022384529431ba3a60c6c9d38a4686370c6c8e74d09931e0c2a683c13b0741340e0f281f301da061c01c80889a0302949554cf38ba201d2607c3a1181e0e7a678c20f073d33a6052826a8917122c2624ce1841e06dc06288b112c12b9e85d802d15ce0f22380d04d230119d63808674932f0d94347899699bb1604461864c99ab04dc40d4cc1869a3f0c47385d0908f00f44234cbf81c204b2646ca3d265a4bba414c5d9105131be66e8fa698cb1654a194999875614e431c8998988b1bbc0fa84c8987717443df4c1b825e00b2609d44b01a9302e3718c0a92fb25f446a4c0f85aa0d925f2c5cd17c9302e2e8898e980f1a549694c03919603525fdc19903fa046c1b24bf783fa2fc617e853897d301c42024be586aa099a5ebc365073d2f26215875096af08940164b1b856e132a58cc07108052c460ac88cb09612c3647e823c95cf1b8c1a8830e8d6f1ac435b4a4f931e14e2521c6e306a20c2a486c39b0572243251ec39f01720e624f9c0c512c1274e186830f05aa0d0a4d3c2f90e1a085c0fe49a58c6e39a24d1c33921b126863768242933f0bec29c499d84320d0417c81fc9337397472c845b1cb5266634780748cbb2fa432e807492ef303c4bb8c72932f1a4c03a4995875e16647f64993a2ea3352270c4e1244d1ade35b853886370c6c1918c0c9323457c913498f8cbe196c03a498d84fa08441d7825d06a6054c0fe498b93e626ba4c4c03f249526162e585389307097c03a49818a720d94438866292ff0d4c1cc497d86a607f24bdc62b0d2d25e61d78153121525de1918a4892eb0e3c527497192e225d479b866b1e5525d6334866d1e5d25ce01985790e3d25c67798eef0cce3baa1e3c09d078e099204dc09b019925b60e78707106a1af24b4d44b2071091604f843f01aa15747f3824492cf026c98d49658cc2) (ReplayFast.packedGroup 6 0x1bc34e806308211f2e71a804d1c651a7608a85bd021237022dec2c50c0a03cc2de41f9813e16cc2d8891103f11a6e0b08c308b8b20d42bdc1c5073d11760848db886b3059c6c542a9822a15ec037426392660d94181898081970b1408a91b1051e46b460f8b3718ce0d1491f85cd0aca16fc03785b30b62181407985c504c62aa43e5889f03e20d4c1ac81951cd6391c065854908fa1ebc3b382a906fa0e2456142a9854a0aa41758111186212f474240cb9c36307c74087e7048e032c22e8da9070a0e3c56040cb8c9e349c06585a308fa1ec43fb85db0d3a1a8434d8385071e1f9456388130cdd1f9e4ac86990bb61ede3fe87b708f91f2e30280f31ad5098e1478c1f0c0a03cc08186110216098c73f8e1b009a3a02131d3df051e48fc2e685bf183e4cb48d6860501e615f44af881126de21d43cb81670eae176c3e5824713360d041a18bf7158a4cc44a08263070a0e3c0638abe8f97387422d8e1e8b8b18140798dc10b7b15f4a1483cc809b013422d87ca83e3042c0f845518fce401a162c11501e60b140848dc71d0638dc13885511ce115ee08484108aa33884024857d1b190b16147811501e646c491f91ad265a17340848e831c42371c2be804902061844085889f108621d49b7879302ce4f343b3834106860bdc1758c3f17ee0b0c1e38e4d054e068405d8eae83f3042c44f81f1926601c4260406f822a2b240378f9f0a26160c223904d03e23adc71f8e291d3a08cc75541f18ac201bc2c185b90b26413408a82c52336144c9438f9f088e030c6bd803f15923e0c0f7857b0b7a07c4966802d0b8a08740fc8d0d1a6a368c69741f98216040c0cd93df0b26162430280f3113e24cc0908199023e402c1878341067a059c32481f91d22392c75685511d4d07e66b88e991d3e07e474a45c59c6638d422d8c8e8b7b20dc4138e2d1c2e39646d18e5a8af701bc08a8d7b1f3e160c82685610b72164c01f80c31b0e34ec081810b03e2044c1ad41f18186054c411834083df370c6e38dbb1b72368c6e2406f851e50c408a80ad0c0a03cc6c7826d00de431482690251dc242ec2b992870086006c02d81f11d1a373c74e893312ba13ac22d8e671d560bec0f744eb9fe2121443a41f195920a3c03785972176015c02d801b00223b84943904d0b020454056826d1b1e1584a1881f11c6239fc4998271031239ac9578ce11b363a04226845b09ee312c6498bd1159907c66c78ac9051e01bc8268573204a1584a18860501e607c417d8d69051e42ec02b805b003600447709287218a165c08a80ad04da36ec3078933113e09c42bd8d891b7d07c66c7806f15920a3c7709287209a16042b990c5022a50c430280f31ad207c2242c3370662314a0f8cdc31b7637446de85c31b4a372c5c38dc508b6312c59d8333192501be08a80ad04da363c07981f11d1a38a4084810b1b9e012403785950b7215cc2c084eb0b8a0ff408e85bd1cf612141a08343187e0ab45588d15037250da2e2c1091b9e1814079845912b916f62ca85b90ae603cc2428d9289d738a46e7804927f23fc2037c11503e23a340848dcf006618447148ac91c7e02b41368d8f051e50c407992871d3a163c03782331d563f4c04f8b87088613ac06485bd156239ea119c5c51b4501be7148dcf00924fe47338b41165a01bc18e8cc70e3507c608a80ad04da363c564828f2862181407981090c1e18440858d911c6237042e182711cd608cc2ca85b90ae63dd458481f108b2512c6338b191b53506423d4b198d321a7c74481cb0892368422041f186221654735810b015a09b41fe811d1b2607c47b9833c9613395c7fb882716822c245968ef5066a095458c8a13164e0d3c51d4233822a2b246c78d911c6209c473585c31c3604246e08611015a09b407992871cfe163c11984eb1b463a02275d4311fa6027c22180c91b422204357858109d536861d0839f1b2f0b5460342339c36012472b8ff7104e2d0459682eb066a08cc92080009b2302b4136860501e615f46d48d690b2a16e42c086110c1e0424056826d0c0a36ec6e885c304e236946df8dcb039636846c88d9728ba319a6cbc5950216365c08e4da1880636841fe4da98afa184430781090c0a03cc9438d691b5136be71682711ca936ae70982711c3136a6a188dc31b7636e42e182711b4636fc6e28fd3013e2e1c22180c91b9636946e885810b72164c4578fc70d5e0e7a6d2c57d0d3e506a6d1c09708b647b40264da1a6b211246334d9da58605844e94d89844e34346708d89255d366e5c384430af63eec9914d979b2607c42ac4d9387fa0d0c1a082d517e136466de8ef5104d363e564828f0ac2045405686050212040c085826d1b8e38dc75b8e830b8609c42be8e711b1e165c826902521761604175801b02be23f475c8ce110221e4c3cb87670eae176c34c839f07420d141a782c31c9a18641524d8f8afa04246e380f31c4201246c6c7351fe2059c9e68d8b85c20d0a6c4c357089a1adc1cf4d87906e4f3472e881f027621ca59bc10902292b26a188115051e48fa55dc377281d2abe02a891b8072022a451c029114521e6089802c86f3246c7e2437786ee2aec557837915911b268b98c650b710f26019918d00d904563648115274a184414782af07923fec1099029021e0ce407080e31b0e16c42d98895080a10441eb88790961)) (q (ReplayFast.packedGroup 6 0x29448788270f951fde961916c8aa316f40cb803b051e1b6c38586050aa24fac122932f0fee020c409d145114d1fde082810d0db61fdc48788128aa3041408686e101e625f40f585510106210c0b188a79a6e3b12421c81f0f972c341f54551807615444138e668b7b04140cb870b0e0e4a1c14786050f96210c60f85bd0a1637c443ac2751cd9210e302828f250e1c1c38581970f96041428594028cfb041408686e10fee1d2c0fe817d011516f6302828f250e1c1c38581970f96041408686e101e616f4421887501060d0433e8df690eb21d46fb8c2d06724bac6f6487586820cf4099893f1bd9210e302828f0e164a1c3838197020a142c3e547f78e0e1b6c45187f71aee204e6b18d9c8fef01dc0c887e7923e0e7a2dec2730dce16f44be934d1ada38d22dec03b00a205f41a0808b02c616f23e5c105021a1b6c3b7869d124a39641228df10076043413a8e6d0aa2020c1eb8ee28edf00ec60f93eb048a1dbc04187b98cfa4fc23b7c6db265e1b844508d632182055c487876f0aba339a34ec0f30d3a39746f587819ada396a373c2751ce235b4737469d848a00ec34e88a12182154c1bc469d848a03cc04191450b7a34dc6fb45bd8b7a35b469b8ea48b7b34dc75845518dc21b6c4508d4324a643620cbc00b051e1c1c3028197016d0fae7808efb009a3b6205bc0f319b23a347668dfb1d6e3a7401a928d0b161e743ca87270e261ec42d5847b08b63aac60f8e3f04de024c73d80b7034a0e841f582e11ccd1526126897285fb093438f419780160a3c38581970a92307c20993a501e634e40b382fd1aed15262098d56832f181400580f3032e0b12212c311048a431c77142c599b23a4c6f884231cfd065e0058605051e1c1c3858197084a0b12272ce0104e2380a212c425051e307c0828707280613946f5850b85c213f61cd83a1068605f446c44e5884a002c1478c1f1bf2162c2828cd90c0a0fac22ecc090b551096302800b051e1c1c385819704e6307c0798cd91c62108ea14928c87d719b49f842c585520aae07982ab1bde37cc7bd8550855703cc1558d6d1d010aae07980352852401a154cdf91d521e0474541979d6a065c60f934c848b209c041881e832f15d40798451012b37d47418ea1006a0f542e080950f261e743cb8f870e4e1d5c21280b70bb6135c0d284f90a523aca08ac44309ca115a05dc0a708d2110a037c03d106101b60798dc71b863714026845c801b33bc803400b80da01bc00585131d1a3adc2058dcf006618140799429079d002e036806f0b6616c408a860501e64a1c0848103051e183c308810b1d6e35546e78e9d0096065c110902521760bac008801b003a23f40058eab0c4a09144888e8d0192227c01983010cc2263c728842d034602ec1a28ebf0222186c16283ce8017116c1758d5508f61ebc3cf87671f0e0fac00591d50a9638fc21191ad11ae00341a282ab1ca1065e03681151c523a746aa8eb7250e01bc2d985b10c0a03cc0268eab013e0aa401f84470faa3f4c21e8549113e159406a8073032e24ca0f8c45b08f613f48ea406d80da07c41478ee083e301b41138d0d044201bc08a928703e20a3c81290bb0022006c00e805b00ae16f43078611021624cc312850a8d3738dc1388e708c4b088422382448a1716cc2d881151816142c4cc868d0362068a2dec06d051e01bc86284108af70cdc1988ac6858b2c8c155426d8e6a2842119cdbf1cd625044af41f996460a9a0f8c06d00de045404e82a9007e040c147810b241646b402d81ef905a07e2065c4a31d6501b60368513250e045442a80cb022a01bc2d885b300da00fc206851303e22aa430280f304da0b1411985c503dd08ce7118e9704663a92162c2711b5639bc1198e6c83df045403785b10b6601b401f840d0a2607c47c181ef0c1e032c16283d70216040c5548513007e181495790d52392243c58e857b0b7a156468d45bd8c22183c2d985b11332042c08181fd113e054c41a80c1073d15ee081810b121e059c9ef80f30c4e18946ba85591cb109b63e58e128197045403785b10b6601b401f840d0a2607c47588e371a76183c30882711ce209b42a48075058a172c223809f113e4abc065454980520f5c45342c58b6616c403a85d1106a1a4c2bd426d9a7621c44648d5e83f30f5c06a41f18c22183c14782232362027491f91ad0aca26640398933259a2472065c93300e7023c34d406d8d3a018c08a80ad04da032c162806f0c0a03cc08187e7155216f47188e1b1d0e170c13880491cd617140f881f908b20fcc1f7847b0f721ec439087f700e63fdc2a493bd1d1e176c34f8e89039601b22a4c6e7249d01b62249033239200bc0b3806c80e72d540b3807283f3045406580ad04da1a74079860500de0b143f385bd1d0e38c41388e6b155217140f8809f0836386c02485c307ca1844307828f0b6616c40fc89110a1606dc4098e8908fa1ebc3dc87b10ece1c843fb88431fee21d42ed85491e761874171924f0f560e64970816705d60d14723806d000b001415548758d321a7c1d082e31d1d210e5988a8516a22d745858703040a4ce49314813813e1124272843c8b8b00a445441f198ce01bc55481150c22183c2d985b103e2227c4cc85c483e3018c37181f1181617440f581b70f7e10149ac844d102615647fb481396aa14846ca90288fcf) (q (ReplayFast.packedGroup 6 0x48742fa86eb03de307ca0193eb048a00a4212934108ae07a416e82b10b0e09ea159d07900160a3c08086130c0a02e490e86eb03220aa401d869d183e4fac12290c71dea228469b93f083234874082810d0de61bac1a1833d00fa020c0be890f0ede228c187940303220d3c51e42a983de307c9f59117084907be22884251ab9065e75a8df9055209cc60f8e3c8203002c14786e10e0e1c2c0cb81090202373c159841703de2cfa159cecd1cce0934136c417167d08ce1c2908883df4f842758933247a1d6c73d41018016065c084870b0e0e1b8436c86db250e0a3c302826d0202370c1198e3304e239b491e8e9b0aea00fc08580f31cb200a4126847b119624cc0f7830b103e0d640b3823f0b12294a119c413114638cc1388e6d247a08cc72c426d8c0a002c14792870db61b6437087070e16065c084810101e609b4159923d0d850c7618e8dba8d87215437386c30c4a1a6a373cdbb04e236fa159c60500160a3c94386d90e0e1c2c0cb81090db61b84080826d0566104c0798cd90dce189442986c3013e22743ad88ad809639ac39a8167068230b473a48a996d238f244ec8a301e624cc1b184eb0aa2345470c802f127239e2429c60500160a3c36d86e10e0e1c2c0cb8109250e1b6491e826c903707ac60780c1018a1542373d23d0d3513ae0f582f90dcd0ace6dd8271247a36fa136c10101e609b4275803f0a9211ec49982b30c4a206c1eb92ae90372154361462583e2116c4a78e3c856700fc085810301e6228c1598e651036389c312899b129d0ace01f8827061a0c2c31281ef10a60acc68a48539cf225041268b3a88f7105c0f5803f0216040c451847b1036389c3128b0d1336208c63e481b9676266c2238b388a933ad472e85750b160934529816d1d6113ae080826d0826228c02580f30216336413b8549126613ac3adc93f032a3452275c4eb1ad2395a275c827061613ac0f78e6a8a9303cc13b8413009607ac23d8e571cca257c4b988111336389c3c9805b161a09043cf882323bd11ee0cf882684ef3ad472e85491d0509b613682711b7509b608580f304da00fc6dd8dbd1b8e36fc0148277126606dc93d831d83e23712014c853005222b4997831d113909de0cf81eb161a207c036809f02a509b62098dbf114636f4119c827033e24cc18581ef836e0d3c1cf419f82ae208c77141018216040c0798223013a48fc8d6855d033e040474d8dc30aea07bc4be882d1cda256449f824b082638741eb893a83df4acc2a88e1d005e24e2080d1ad183e0274111810b020603cc080804b03de08cc01f855112fa20b46018277129e09b44a042779cf209b61eb893e84670c448d68c1f04a6088c05680f3082609b40b3834306824cc449f931904ee08cc3ad897d0f16208c1d88c4883df46b404e82230216040c23d8413007e15440f7447ba47e15748d68b3f278224ec95980c912fa24fc738410181e637346e28dc700da162c22d810108f6010c8f887ae8aa305840a98340833f48fc2ae91ad013a088c2a88e27167e104c01f819f06b239648d6923f0aba15447138c1f01e601b472e8e5b115239922a8c23f11ae4d021acc81f10e6206c0a992cc833f088c9a088d7106d065e38386d900160a3c30280f30aa227dc0cb819f06b23b3449281d11bf609bc0188e7b055e2b2438f8ac127c12b262b985771da20b8c92b928286b33a7460f80f31d9a3adc6e789531d55067e0cb855113ee002c14786d90dc21c1c30280f3033e24940e89403159224bc6fc858b16320d6456093c486b3162c1ac8a52963307444fb86e100160a3c30280f31aee1b9c0b393fd14a52b26079940312ba4f143738ac185e60d94170839a833f27dc37080f3033e37c474d8dc310ea15d401889391c3a2b043734939849624e2373c34104262c320cfcc1f13ee4e9437080f3033e1b9c6f98db71bea254c6fc46e7983e1b8436d80f315921b9a453cacd161200c44534b099d6a35b47544acd9b8a35b46e34ac990860c3c560cd8b0426243c7aa80a122dd067e60f89f701e60d0419e816704262c340cf93c70b1e35b40268de68b1f4f8c6e2419f81e6067c4978de71b6e37e42c78a52833f307c07982e10dcd065e2a893a500160a3c36d87070c0a03cc0cb8e67033e3b3449281d11a9a0abc1858dfb04de00c473d871f0ae615dc7688a1185ba495a4c0c12705fb0104265419f81e6399c60f8eb71d3a3aac7668dfb1b9e00c4126819e832f15440cb800b051e1b6c37087070c0a03cc17e892503a24fac6a6895d125e37e42c58a5302da4fc24aec273006238f4453c5750e3d204e16d8bd685fb27dc9d280f30446307c40982fd10860c2c40f8213021e2c3402080a101c6389c40d887285fb229c4978df51be237cc6db8df91ef60bf2454cf7b033d229e373887490870d3467888d4902739746f587818f0239623dcc2e10b7b503c6fd826f84de38fa2a8c5510b7a065c14786e10e161f2c2a8819700761c2c3fb80830f7235da3fbc7070db219f4a078d1522ca24fa3e5c03b020a04343b78341102630b4762476f844601dc0be81fd11aa029448e45518b7a065c082810d051e4a1c385876f1d3a16f4082810d032e0a3c36d86d90dc21c1c38586050aa21fdc3e593eb281e0914975935d1a291fde079808300f2204c40f823d07d51f2e0e7803b01e63b143fb807710f2) (ReplayFast.packedGroup 6 0xbc0f4c67d032d064614780051dc206449f58ef50489064608287070db60a3c0028ee10fee13f403e93ca8223001402a800b021a184c37086d90db60a3c770860501e6307c0368c6701061024228842502020d046c580b703d6058c17a840506c24942080ccd91cba37ac2118e56816f235404bc30d19da0c3a04ac9f7021e04742ae905a80db001402a8105021a0a3c60f8c67252e0ffc2ae8269014a3df49614005800a3a740058095000a0404309828f265a17cc943860501e601b40c88e3f1d6e07c4755406d8016025408480050c0a03cc6e78ecd1d6e08c4746400580160404309828f012a4cb40858103021217d437992870c0a03cc0368dc31d3602dc11082270b364cac175815f0022010c00d88fd03123a4c719821d04e239b467092af147a0d141a781a11c9249a474883bf012e07a422581ef04ee1d9c002834f1c920d143b3870f054a04441618e95093634f20f7c6150c3209ec2c28e9e83d33a4404b83bf0b86087474985751cfe1134019895f24fa13dc3c987971f023e1c387875704b6470408885db20e21d9482f40b780160404309828f012a4cb40368e9b0aea04246e1810b02061bcc30280f31c6638749ef82710b1a092c49c8e6d14a64dbc01781671cfe071418488df147a301c25180b91552105c496406d8016025408481010c260a3c996810b020617d42f986f30dd64a1c30280f300da08842cd932b02be006c00e88fd016e07a410d86c30322338451e834f03424d040f789531c6a392c12a82778f5e11f212ac58b077a1e7c3fd83ed0c2a186c25584931d4507be2c583bd1c6e39340f78f830aea1fd42ed86992479086e07986050016025408481010c260a3c99680b7250e17d408185f300da4cac2cd815f00361bcc08588fd03d20074209821b04aa2e1c7e99269233603240d08a3d156239ac4b9824d115a395212ac9531d0208c6a14927c843703cc2c5857504420ef4379869b1d0638dc13b8ce100660bcc51e83d51c9a301c3c981ef8f3e1fec1f686150c3612ac2498eae83d3088437980f30dce371c6708a3d034249a418e40b78c0a002c14792870202184c2f98095021201b4379810b265623f400d859b02be4cb408185f51b9a3ad411086f301e622a40f48ce124d2068451e406d877a4cb407980b70aea162c0f786c3032201b47c182310436092c8f78a530fd6059c7b8874d1a820bac12a89530612392c25386191d5909562a482e1067508c671089531c3d07be05b858b0aea4cb4085810301e6104c45181ef0552092c4b9823114a62cec7418e3104aa059c22d8271164e3a04735809f24d20c2460342a981e615d47108e1b1b56384c4a989731022170c70f8e270f2e027c7e992690eae03242ed86991b4107be99686e51b821b9c0368dbb013e2e1c7e992690b86372c06480c71b4a323451e802d1ba206841b28ac52022222a05bd32d01e6373475a80b7032207a63128ea88323111c7e940b7a65a37340258eb50216040c0798413114638f40f888a91d163aa49b78735013e3f4c9348e2702ce03240638da1191a00b405c8ac50675025605b8e9d0016025405b89f7274a040430986f30dca0a3c30280f30322166c995801b11624d9c0e88ecd1bf600c4137940f147a0d9417982ad0572399c1d087391a9a15cc38f4191877a4f840c88ecd03d207440258dfb1c5238fc018943b12721c6c2bb8f71091a3b446a0849b05d63afc0888f611ca107a660f81e91d6d06467668dcf12e63a3205bc09500160404309828f0c0a03cc0c8892526ce006c9958e9b1be215d46e180b71c390646005828f0202184c04a89f7274a1bcc37281910b364cac008801b11fa22c49b38213280628f41b282ad1b3d06461de860500160a3c0808613012a27dc37280f30322307c0e8934d1a8e4f142ba858b23f225745298de70fd637a40b382311ee21fec12a8d410c2a0bac20b8b270fe20d947b193ea832306446f38df5009a37ca0c8c8a716122b349e389530b1d02de0188938812b025474e80951bf61814005828f0202184c90e8095016e06449a680f303d209bca07803b020a043437581ef05c21bac1a1833d00ee05f4487830f014e20aa0f7c03b27d6065c1eb842483d338a40268eaa8323002c14781010c26025405b8c1f26a2088c0c8800b051e040430986f3012a02dc55487ca832300ec90e85f50dd6181407983eb084a09149a088a105720f6413d40b7812a3a740c8800b012a0a3c08086130c0a02dc90e8105021a1bac05c82a906860cf403b807d010605f448788a3061e20e4415819d12450646079860500160a3c08086130de6041404a810d26ce004c60f8451243a1bac21283eb0ede0d0c05c80b6812b002c08281010c261bcc086809503d224941479367014a07f49a88e930be600ec2fa86e50dd618140f781910ede0d0405c82f50a160d820f7cdf1183e03cc43a8781260e4d0412241e98016025430280f3058902565548094832f4fac4508244812b0acc005828f0202184c90e85f50be61b943758605012a065ca0181e905c206420f4c03b27d60914014934111420f6c03a82b11219065e01d8105021a1bcc37286eb183e4d9c9a8869d014a06443b781fd06820bd41708360812b1814005828f0202184c1598cd9032e07a40c88095183e0b84a01409581e61144155809483d3002c14781010c26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd72154d44b08090a962c680b684ef0eb40b0802d03fa047c187426f88d2245a132c0c9041e3f8c9d289f7021e22c465f425b836e2174499425593ee3f8c7fc8be88013029c004802c82cb1d2c0b2423187420e7c10dc2ad134507a641193a4833f0904008819711f906461d0839f148606420cbd2af13ed057642389f6816f15e422e400b8ade002c192832d1499002e005851a80db00eca22402f82ba122a005c337066628c2004c83903320e7a002c31317a50006004800b012a0004084828f000a3b8403681cf016e00fc0cb802f27c239ec4ac80c102a606c4499402f80da00240b3800b0002042414780051dc21814079802f1b561b9c4548575033d065e38386130dca4f6a05bc06d039e00240b3800b0002042c0818109051e0014770860501e633640cb80c1018a054c41691ad03d202da0cfc24b033d065e0058cd900da00240b3800102120a3c0028ee10c0a03cc0cb821b27c225646ef8f35033e3b6a10dc00b19b201b400481670002042414780051dc21814079802f03d336ac37381e9100e4f3a0f4c8a9033f16345294197801601b4099c7070c261b9491586be816f4f847668e290b1a294c6e7406d80160254000802f016e24cc036923d00120004084900e80db00040058095126606dc004810900da403a05bc0b7005e002c000800503d6017463486130db21c1c088c1c510260e8205bc02f0012002c04a80010216040c08481591efa06dc807806d2479025637086f30c2501b600580010216040c14780051dc2188442f8a3d1a460cf2017c0090016000408581030212047414780051dc246c404e923f235a2f7c2ae86f50c721c2c014897d1266236401783a921ce4d62017cb3f0eb64f3a014c05d02b21012004c00b00120d04175800102120a3c0028ee10c0a00a49f08dcf1d9a38a42c68d411ee21fac2d6857715e23b42014c00906820bac017828f000a3b84302806d012a15d40148dab049616343a78d408053002c0048343068200bc000811d051e00147708028812b002c0048343005e0b84454406d801600241a18341005e0004084811d051e001477086e700534f2c4e9805d18d2184c36c87070e16171440d400980160004084811d051e00147708e270012399c40f8ef5061a017463486130e162d5476240098016000414780051dc204740048029103e067c186400980160004084828f000a3b84713802f0c0a03cc6de8e651cba15d470b8049127216349b7800923ee395c71687eb04e21fec72a8309094e390c30c8e68805f002c000810b0206042408e828f000a3b848d8923f235a1bd4017805d016e25f44168341103e389c4ac8e54805f00048d8810302160ea2000c13300da084c0b3802f0016047414780051dc218140798ecd012a3f8c4fb93e103a23fec08780710002038439087f30222065c2028c690b12184c2d686d90e0e24bc564826f281d065e005828f000a00bc099806d1dc202549f08ffb042627dc7f18071023a4e940cb8419055e010418782250f51065e93386130e162cfa088d0c727d600a466a8872812b002c099806d023a0a3c0028ee100fa020c0cb800b000a020c672861300fa1fdc036c21300160474002828f0446307c633806d1fc627dc04a93a50222106402087a880db0a3c60f8c67000a020c03683ab1a3904ce017813306861ee40058133068200bc08e828f000a3b8410d93a513a607a210dc28f183e086c0998341075a00bc002806d08122aa422891c91d89086e005813306860d04017811d051e00147708163279616f40f4c00b051e0014770811d012e0eb405b8267041e1bd41bb8e7a826700bc005811d051e001477081331dea0c3402e8c690c261c2c0f48ecd27d64fc41d28b5483d3002c08e828f000a3b84099830d274a0eb40178c1f00da10242288ee31ccd04ce017881f1ccd047636d9202822327dc7f1821b021d040611486aa805f00bc37586f30bea17dc0808111280604744fb93a50bee1bcc375800b051e001477082310426043c03880e126fa106480982af023201045ab8c3e823b27dc9d28005023a084c11841118202002c147802f0be64c3c0878213042e17dc00293670036499c9a88c1f274a1bac7708097068243240f44101805e17dc375800b051e001430280f3021a04146728055010610249be8101280635dc0b1823082031bcc60f936708a202940fe8163163a0d04080402f80160a3c0028ee10c0a03cc30986db0db21b84383802f274a27dc08893c50fda500c6a385750462059c7fd821314a601c42c484051fc2303c099877d026108c614780051dc2274c6bb4111805e27dc9d2800b0c261c2c38386e10db60a3c0028ee10446307c6338111083208c412a830f108634ac12d8213121e01c446a905b0082241212dcee1183e025c1328267003615742028fa3092a407c5a4425586820cf41098981021d08c6005828f000a184c36d86e10e1600bc60f8c6702223b84713821da1ce2d2210dc07120b6157420241e99c4e2d22088d3a51dc2025468e8b3f0426025c9ee402f8016184c36d828f000a3b840889403005e102401d81e8805f0444a01800b0c261c2c38386d90db60a3c0028ee10a0a00bc0418d7727e2274c0f581632392115c29181ef873e0e840c8c2ad06c900be0889403269a002c30986db051e0014770860501e606449088459001a) (ReplayFast.packedGroup 6 0xe841cc9359111a1a2c2c981030426403c7f083a904c5000e02d860f0b460024275800110ee0a3c1fa80290006049409880ad077e03240c483a10732438c44693190c9e198422e8549171a28840b88a8c82630a3c02d84eb001204040148003024a42ec000887703d21d9430789f711620e841cc888d0d160c04290847a800700a4275800902021d94001810301921532001c05b00120404275828f204a4fe4014800107ea183c30280f31bd604c434c85470ffa1c943cd8003034a0e64446859302b6160c469415b9bd64fe41e8873882630024080875b0051049600083f50e3d040602d8009000204040418b970b8a148404183a1223a0252080c05b051e431403186110c1e168c275800107ea04042e28125075a056c77a90e30d62149c22e850a824b04246bd845100020fd40318877056a16cc2d8807900fe102c55483ec82030fd45c58bad144a0404381887d1dea2e9202dc00909d6000443b828f047a084c13487a71c4e065c02d815702621884375932b024a436447e8a3d05724b82098c3a1073604c407188d8832f389c3d38213000221dc1478197033e055c2a9855d0abe17d432f823b026234244948d9884d308f40008083098108f600482fd04d2000443b875b0e0e1884372867c80b70a3c11e859b00b618841d0839b032a22c2134c2fd001213ac14787a71c4e09a438386130bea4cac0cf820f0de109a614784eb00120bf41348e270f4e0e841cd820f032a42540cf86ed0aba0c2c91f84fd05fe0d92185c28f1c4e3b8408e820f000221dc9d2830b077a104c1ee8b9c8827104c5cb42699c4e08f411f8197003600742ae855f03c2083c13482bd07d31dc41d0415b820a04240868009000221dc1d0839b032a20b40ad82d321964b0a17ec2fd021200041fa84eb0ede438c1f483d717390fa63838fb90c4237ac00080f308a2115c72b86b90a1e00d4212926907d21e723b7c00909d6042417e87a7021a0e841cd81950e964c2c01d87e8884b31dc94642fd80c600041fa84eb051e109438381010c260bf440a442580120414086806300020fd414783a1073620b408082fd82c611742124125842603240e4812505f91d966868d1b048e33fa3adc00110ee09941d0400980121b9e0008aa916051a765bb8b9306322df2004c009056913065548b9c8917055c814400980120f5c09d802989d6000414783f50202178c3734009801213ac0008877091600a4260869d0b62000430786110b660fd4147800110ee35f42df86051cce395c2efc57d0ff2177a3a7d3f90e7215f42ef87fd0f3620446de44c1800200243089093175100a624584eb000221dc014869d00520024308800110ee130441a933c898300a4004848b09d61d3c20883f70c1e30f400083f50b6216cc30888771a3609941cf89990dc6130432c82db0eb6031c12289328eb727dc48383648e9f00041fa86e680530a3c004848b0b62183c275800110ee04041098fe108221d8c814802904aa512c66a47399fee3752245c00909d6000414790c501060fd4245871f9dea1b9e22e8e60891700240848aa9081601fc03c808300c616c42d9800110ee0a3c373845107db0fb401790d5005a10c403a43ed800211741f68b8e8013122c42680090129122e245800980021c7c004872187ae2bf2004c00909d61c8471346ed851e085c38586ed033d1c861478ee1082d1c7e20c800980120eb4275800110ee018c0868105010601e403f885f048a07f40a3816308ba1c7c1fa8e608e3f2be458286c514150fd61fa8b93066228b21fac333066e28820cbce270f4e08f45868011032d091641c87e68013002412283d7056909160048aa909d60a3c000824507ea34b47138afa87eb105c7708e271605091615a8083081209147308aa90002191c08e849d0985002655484eb00021c7c00484191739002600482b5955202560008b9c80130a3c0828109021a217c554800110ee020c03c807f048a025484a8451183e00240fe8e610c8e0fd404790cb08620e7c1b292f3056a01d238fc71f0832122a38fc001051e122c373c08315fa04065b28b8b175a2de40808a248d874e94814469d8ec640a49d280c319a918963bb90708c374dc431245ad9a1a1bb2285d3190b5913ae6c58aa90a1613ac188800110ee0a3c1708399067a0eac34581570c361a7444f82f70d86148423d86e1815a24cc0c48b71171e2a5c9c88bbc8d87055c1d58213020a01dc03e876f03fa0674573469d800221dc1cc868b0e0e184c33ec521210a1896867827a85fb043c17e84568c37362c00082e1067a2aa45ce8213000221dc041815d121e185607080e3096117160848d7b08ad16b629c864f171e15269658bbc8a1713ac1cb8343000221dc0c181c5036604c40bd8fe3116113ae2758d9486e318dc33f837089fb06dc49944eb826a362a1f6c3ed145205345bd448d97462e2454788e11735122e0008b9688f727dc23d8452890b224c61f447b983e0d9222ec0011552191a212ca25174a053c512885717150ffe5128b8b174a2eb410487c487db215c51443eb890a29141998a58877f089c686810b1266208c58643bd93ee3f8c0878b1b16190d66120801b12210c7610b810e8627073c0e6803910710c264c78096858b07ac05581608567343c5508385155502de33380b685630d8c1bb42af86d60e0c55942ab855a)) (q (ReplayFast.packedGroup 6 0xb218fd1e9063e2df242fc02d023f046c08f4857999e317c53287a91979215611082f911c90cbe589832f1425214e57d8ba10b522e7a426c5c70875210e5328cbd099a333a2e3c5c7130920fe5a28b4b08ea270241dc2c91c9920de036875a82e7317453181730e0a3322005c00b141a20dc19a9344906f338c59a482b871e0e0c5f0481b9732288c2668ba08ff31fe460f48158d9a43c20cbc1971711204e62284248f970eb452746d58aba15542b289068da71b4c50c87cb16651b4e36a86d2900f15742aa85b68ffb197c330898f085210123fcd15f0bc91fde4f68cb508ea33223f9cbad144a13345d247f189ba2ea23b8c6fb0ee1138622884e108ad0fc62af83f08fdb0e1c61347e98f7a11c23f3cb39190e16a464247cb866a2d821f5c3eb27e51f1657085a915c51f0e15683610f731b8c04b47a98e061dc23d3cb4d142a13345a3456d931e15b23cec9ad13de13344f4479ba0921e0633e8039010a15b44c392be8efb471c4a44777803623e22b5c5750ad51dc619a887c828b08140a241319a1e04c23b7c59d1f090386070883e8a0f0cd428346738b9e19ca3adc91900311c9616c88888873102c21c471f800221222d6c2270b5900ae101802a8e03081c60e46ed8406252a296c4f9128512462bf8490828b14b40a246e78706240a283c4cd0a0d12de99784b68dc33e3477041c3838606e444b458d8b1a4d3c66546c3866e276a33ec0131ffd0fd61fa8c2a89170004424848a8cf7028405288ba8ce702a433d4115822a1142337c4510886197628484568b8b004c45b43199f820c62153cb0f0f860a9a2cdc5c50b35195e38085b88c7b18f432b8329064a2d3232bcb2f065a318231ecb15064a2f6a312c335150117166a98331066e31ca2cdcb3116ba0cd450b458d999632ec62e887d14c515b699788368ac730944bb411f823e07f21acc3590ba10c665238319147d15260e784ca86db1524592838706da2caa2a4ca8914fe2a02293c2050a1f1bfc6d6450da23206b2285c6fb0c6e19ba27ec5650b9a30c429c44eb86da30da260c20f0a1a0732245c27b19e511ee5518bd9070e2faa22eca1f145a4d145c944258cba14e211ecb75047a2daa176cb7f05d9000e1c98002826304c49928b948827311c10988fd12160902185c30b171d0fb601e91ea877b0cb41928b9286b3029c21e42818b6601d212dc56300e907c63508de2812b07c451040038d160a02000c6e7155200045c7825b012a00041de8b9d0c22000c1b3800110ee0d641dfc8350d7e129468c4359800600045b8813502610a063248d1884b70d6414080030002217c12d43bd82760252192c3250666146a1acc00300020a0418542b595360e1c5e2428f86da18f2140c135012908f61c38a8a8477345c3df40959552000404a8b8e81bf1a2c68c4095812a08ec2d1800306ce000443b83f501be20d468c8631047a0ad43248342847b28a43398bbc81bf08f411d85b10b6618443078003000221dc06f8bbf06820dbc3308999170908f600083f5047908ee5548095155208ec15a835881bf00041fa828f177a2d9c514823d0e060824a2d83b917621e142f880df0eba0a0411382291dea2dea1acc00107ea08ec73042b580020a3c32385e328b62ef45b38a2916f62ec4114862522f1096e5b8837f152d08ee000823b04b60ad2185d309177d0bf60a0834284d30dbc5c2425b9552096c134828f00060d048a2834102c619847708097156909a61a08163075a0d0c0018367000221dc10782b904d2195c08180c110760fdc20b42b9841e041403c807f126d096e554825a84d309a49d289f7021e22c4070812b027a00b2134c0c1018a06e42a8893284c71c0c37f8bc484b70c4411ec45d051e00045de8b6714522ecc11e87030412194c1dc87890f0a1f1c40b875d097229ac1f29071250e2ec212acdc9110a3b0a11ecbbd14522ecc3818209029e2ffa11dcaa9171d07c6517838713f9032610780c9021d067e24f8fa2832f2e8c1c38a8e82630e041bf8a9c8013425435e40038dce00040048197000604c4245869c832f0004001808327ca04c2001c009000600041fa8e5482bb36fc1238e18826300240018e5481c7395473c824d1b7d02de72a8e19049239e2004c2b5000221dc14780090c1e18442d985b1026202dc11390252176343417d801b003a038c44f89990d1a0574109890f026a068a0aec00110ee0a3c94385b30b62089c686902505f6227c1ac8d730006000430280f31552056c78f8f171dce07c478d40b7800602dc6908131000221dc55484111cea056c0cb8339158a04d41eb83dd096204a40ae80e10b5d065e0008aa90a22056a0b8c6e31875056e1a091450c8d04c60048aa9051e16c42d98611016e0c4400180011a4239d4098821302b60ce40ab889504aa04d4370415b8a2204c6554828f1dc200041a083430c8e0b5c61f4009816e000c1478008824b00fc2258966816f02dc15a80030106102c09240b780022aa45ce80b70006020c092c341228a117473a40b780022aa405b834301062e7205bc2b501060d04204828f1dc2000c3028e751cd6117424282d91cfa386473c858d016d04060cc856c80b711445cb4009882e3b849e740038dce13ac00088770202000c00486c30053084c061806e8013000c275800900b604043b286110c1e000443b86c304b6) (q (ReplayFast.packedGroup 6 0x399c9f585d70baa09d41e28e550732487c345800f1cd23f6c35a88ae801f390c70b8deb0c6a4e94183890b15be25bc60c80b10542003a496c1030a9924a6496829b02b60394494492f84e64342494c20f18e60df44948e54925b248c3b288fd062a0a6c0ad80e50a9a332c485c3d7222d23f618a890b20de23f2485c923125a202c6de8e69120a192c0358637121627e2496cff319f9248e00589231cc124a60e2810e9247248c492c21d0629248e58b800b16aa0c544918fdb0b261654261849b0821248e18a8923169214841eb86c10952046464a9116924741bc5ad88a516be1764789491d813a0a1c9b349199802176460249179c7209c473a49118752043a486cd4d03a1242e13283a102623952482d1771ccd23f6253841891e703940ad47358932167a2dbc5d927de1b34287432f80921cd472b4315862a0cbc2b78a59065a28ca18ac5b7062a39848b98b3f1c4e23c624f859f9f463d9c26184c50b3e4b6218ac5b70b0216e42ca831511cb002c73043158b762cfc5f3879b185a0c541968c16916309f40ad479b80021dc22dbc5b700161e0659f87719b7a29542dec06b13c116de0058e61001600042dd880b194d0cbe1978b40875f16542db436d8b063f121b0d2cf16950ae61af836104ba247213bc36d11e209dc2d482b8871b4eb41dc913b19f10ae615c8c2f06f631ea149c5bd18aa0e3455e4097812e0a461d7815b91620a4204bc15b25be4b0c1a080970cc2058c8a28d79098d025e1a182e10686056c0468109012e23148b9834b0b1a14845cb409786860d040ad8aaf011a0004149810d0212504c96192df00c61dc401d802d1ac605843a58781028244a484985010db6025c0d14781a2e605043c047718f3605041ac87708f371e6c5ce488ba61623ca3cdd15f05ea320c36a866e8f03222c73a44e388ae114427187c08ee332246438a51189231fc3b88c8918920e1c56545bd87020dfc56b4527870e149a2c6cec50b7a37da0adcaf102b509de1b688f10b522ae20fccf2d1e56181c78f415b868609dc0ad91450681070e01b91d91201056e0ad834111ca1e6c20685b10b66184430781f9058e013c8ec88490522070c48193a083f3056c14888e50f36183c30885b30b6210341a082eb02b621242c68f890a763f7c0f181e5209229c4481828d00ea241c2e6889f05ee2314161839f03f11636472879b0c1e18442d985b1081a0d040ad88490622018c824890305c21e0447e86e30cb6241c68c858d1751240e15689990dc6263c12f935708a91f3e3098fb9124d1e6e472811d0682056c3cd458d8f9e163247ed0350cfa212401c904905ae05843a3939e91f31d1c22a48e582b60a6a453c9f908ea33aa0adc34305c2056a42ac85518b11b1662e8a630d8a332a42aca47099a31820a2c14f0289056e1a1814102b516f613a8e7489833adc6fa82751ce105ce6928e4c82b70434082815b00fe01e40e78113005a02940fe82c306220d0417588a702c622c412e810901524324086800100c6130487e81728983042400080630982128c8948172898300040b9912903f312640fc84c10f9e39d2260d3b71ce907e63f987cf03f1056e0e7807f00f204340828109000209dc149915f02b620e4089802d015616f419d88552196130422a843a8b7b05040ad42f5a80616f20adc001021a0c44031834102b61b0424c90fd0a423e8c0b9415b820a04340898277068201fc03c81cf005a00040848293021a04148a2815b05ea3e2436c86dd051a0bcc1af8abb11bf4edc46cc7f31ce90bd61a091450622018c0b9415b86820f5c2408451014e236c17a835d1576056c95c8e7491af15748178454916f32dc65884cd14b9225644a829a86d30da45ed8aa5070e2fca458c0010525224e17a834f03f9215e2df8074889f3a3c1648e4687a3047c0c5436986d2318c1c68abe86d30dfc1b441f99cf639146f68e731cd607e41e843598a2a115a15ccab9158d09de15c8893068201b402a8293053609f40848105021a01fc84982110db60d64228844f050602a413b444f80da0a6c084805506820a4c082810d21261b74227828c86b301541a0889305260a6c082810d00fe0ae4853912921261b6c36c86dd0e1222c4205827d04220f94188806306b209dc14688a704ba30fc1ff837710ae39c4234d4011cf50d6602a834111260a4c14d8105021a01fc15c90930db21b74384840b04fa08441a182f9078a269c23492f306b240e457688db10f10d661f78359191522c613e821111620e7c60781fd04ba0582439c60326f90ae6449834100da0154149829b04fa0424082810d00fe084415c88b708a2235c14680a9203a058443948d784fa084437588a904ee058c46d48b78572224c149829b00fe04340828109068201b402a844f85f2113a458c6b70489113e13e8211022600b446d844f115b126444242b991260d0c1a0831100c60ae416b8c3f02e747240b948a3a2363e3215ccd8b11260a4c13e8211053601fc08681050682102c02a82f903fa0ae4089802d033a228a454cb1f26f9229e17a811f1a9e07f2451cb49199633242d48ab51cf122861568ae9012d22769a68ba8912f000444ad0bd0521224e02a80010781222e49f8b9c838719f48aa80d103861132068c0370cfa0342444c1c1036e07f2442cab71dc121f63758c0a90eb154c836487392c6) (ReplayFast.packedGroup 6 0x4302800f0d7e18bc59f85bd0a720d545f2914d104a40747c6801b24121a122ded173167e4fac42487bf0cc215cc2c186350e7237ac6de8e170b7a012602484d28c5f3974139860f0c220a4400088490b6616c403a887111920504370862f133220d41cf46e190921efc355898a8d7f01a472e93eb000250c42e790c913da1aae6f580f71b791a166f593cd27f236f472d8e5901ee35b2341c25f11f11926335866d1d9d18d61418a4a8baf482c1419292848f00f43be92b7022105769fc815d04ea36dc1238de68bab056c14d80e5051915be6fe887f1c8113966c08295a2be0a52138ce2701c6399c3d982711c5912ce2bc857d1e1d0f7611685ba872b056c14d810305190cbe69f84e51c190c8e6d78e6684e73584733423b821e0a6a113c11f0581067e04e80d480d3166c034819f044e29d42f68a76844f003c11d8649044d08ee0cf80691cce389c8bb823b08320c54652423b893a0f5c2cf9172844f067c0348e27044e1b0439a8890844f01a40cf8e27044e003c1b382db072e0f149f58273083245cc6538c4f1f4e08ea139c49d24f6167c442841722e508ee3558c1480d301a42c0823b0b7616d42ca832f082108ee0348649001d01a60348a7514ee08ec53c85d904e619ac7684273833e01a453a823b14f217649fc85a3001e29d453c85d9028228141c78ef105b629e453a839f06460f146038a7280cf0a0c03340698476067c034833702da33e41398cfc80d3003c1ee812f028608ec197864b0b76067c6de839500d201ac7339177258e399c20883ef07ee00b424793cd0e72401c3ca87b108fa176445380c305ea489c228448f80ce167c141849927d6117604f844c87bb166c11d832f0b76192c0cf800f07ba0e561ca841087bb10441fb8143028204bc16d802d1f4e3d9c9fc9177073e0a6c0ad825d01864faa1caccf5071617649fc8ee100be40e43d98f8d27d6027c1c6c03d18350e2e67e84cd19ed0cbe2dd819f0b06412c9fc83d722ed08ee32583f10d9616ec007832f0d8212640a1812f0716224411d84c28717003c17486c111220fdc7d186850316056a197c32f0b36003c1c986990b76192c365819f058610442ca85b50ae60e2c1c68739079a1e6416d88011cd24f4c721438d9ece0b6c7d3438b8522003c1c5829b02b6472405c80e5222e496c146438b9dc2017c81c8fed1f1a0a6c3d993eb013e042c089814300590cbe2dd83dd07ae160c2da859320964ca4203864b0536056c07291c9051a4104363809d27490c8e5249319102a4ea218ac5d919510b3e78284ad19750a86370903884e717646e7419f8b36285c5aa8b3f001e2d240cf864916b60f5c0a08521258e2a145ac8201031a399c360836707262ca45988683071a29b43c682732249067e5ad8b5d16be1764733866b064605b4590819f1bc90a7e28484b28163050c60d405987ae2ea2007c059001e28a2033c5e32049003e02c8b0308ba003c000906b13990166472800b01620c5415080590832105c1668e271ece28dc524837d0e060ecc40587890c621db4167829d091e34da02cc0b1001e0c5450b87650b62000430289af1b7a019c3078a631cba26bc6de80f71bd60164203844708d6266c53740599cce39744d78dbd01ee37ac51b84111cae401c3cc87950fa21f6c3d8847708b2016402ec4ab09a10166202805900ba4af444481a50a463954731838b09fd02c60058e61001602c205dc49d0b3d02c614f832f001e000418a80b101750cbe14f8924859b0f5c5a4429f80163984005800f062a000414f82a1059a41ac4e842cd8eca00046de806b0c22183c16689d906fa395405f890b13d90b3666e89a513f10a860078001207636f214fc00f000202ec18a8849162e2d745a483d7053e1c1c2908835222e02fc35f429f914a00042d985a310920f5c208829f075a19846378fa72626322c15f8693113d0a7e5af86fb0002270c590917b103a1e3c33b8b3081772d54835898a80cb439c5d4400f801e28a4007845d1cc2019400783150c8e2c0c058c29f1c4d01960078bbb001e1174730800f16e2003c323831508ba192c3658065016202ec5d440b1977a192c8378bbf0c6e3c4c6ed8ffd02d60f5c9638bb704ca06a454b4065801e2ef432383151606273403582070e620a5426d8bb0801f003c51b800f1802003c28d89230b5215bc18a80b11e12389c032829f8b3e127420c40b1924615bc7308923001e0c5403280b1053e0c5432586cb001e2fbc05dc3d70f2214844858265089a030c06386f101761c8c221429f8a36274403582070e620a5426d8bf48163192c2b78c0512324fe46ec859f00d611fc24389d117fa20a4553826517dd003e491800f016215bc1968a7a8163003c53a800f1246398467a80b1053e389c478880a853f0c54491800f1cc202c46de806b13ea0a840b5876519ea168c638837d071a39543c487530eda093c16682271dea308c14f8c41072a24b44858cc8854333ec482863721ce41bc73440b199f2003e00589231cc2003c18a8dbd016216a414d80f30542399c98c8a4914c60e343c4875307ae0cbc12742a182b603940648a628163398453b800f9252248c47e8dbd00d205ac14d815b01ca003c0648e6723923174846837d071a330c72a8785038a0e543bd8deb125e30e2007c9230536056c07285a91cca1d9418a854d1bd6)))) (q (q (ReplayFast.packedGroup 6 0xe345d4456d8c22165c1108fa70cc221c44cc813b1b310e3630885b30b2e088422887fd113e43644cc85c7106a1a34438869683270a449f582f5032618f409b812720560b6c01680751f4e02ac21b85cb0719064e22884570ffa1adc11840ed8b2e311c37b809f01a622b4226402b801e0a440b3801702b600ac008801b003a05543b180ed06b61bdc030829b080e0fdc2d986110c1e4f349fc828d0326431c51d856d0cb6097c4838d83199631749de83330091064e00793f9279a005c14884fd00ea230c9de81670c860122015c00f002e00ac0ad8157218e28ec81481870dd6196c08b829b03ca16cc146898f076a097c01681371b3100ae007815b052200ac2c1819305364ca4814821301ca4e942dfc3a90ba9064e007802b0082101c0ad801705221814307819303c607cc0a9828d01520ea43424193801e183c30885b100021814015840702b6457c2c180170522064c0c381e5051a40f42df86858d0a190e09d80048b7f1794913901d207e1114464918a8057003c2df815903e6056c00b802a89cf16042d886110c1e139a2dfc00f02b6005c14881672052064c0c3829b03ca16c42d986110c1e4fe414693cd207a139c9de8049000a04dc0938b1d196600b2024c7391bd6385c0248dbc89cf230c03a84b1076b0984146402b896200ac20840658276003a015c595080a21cc7c680a90519003e015800f00ca2e721c6d039132a115218fd15f02b5003e007802b07ea3982160c47101de42ea033c0c70d9d003e0158b9d001e00ac02c400f80560fd4007802b00ce16ec58186470d9610442ca83ef175216d422b866f0ae6024439a93cd0e7237ac1da8dbc801f019c2dd802b1606191c43b8291001e10442ca83f70b6a15cc2c082c1063e3d9c01e814112ca042c10c431f8c8e4fe477a8739079a2ea43c987971cd2385c7168f810eae139c34f8e630892396c402822916f50b0604e838c80cf00ac1fa806700562e74208864707de2c0c30282c117524b1c8648457244e0c7c24c860080cf00ac1fa800f00561844307864716062e742d985b10822019c1fb80010c0a0a4418f868f1ecd0c7e9fc8ef70e9d0b060158b9d0822191c1f785b10b662c0c3028877001e190c03a85bf0e9e127c30040678c0a21dc247809d1dea019c03a85bf0e9e0c7c1608a2c8dc322bc03a46c9838a034a301c58320950ff677a83fd24d6167418644158c0610522f1cd311cc116f648b8ec4882b03c414643559352271419a89be805700ac2cd8e6086430f5c0694069a20601d2015c02b06422d547138069091e1afa034c06900560c848b98b551c4e106400089890036105c634896886430c8405d802b1c4e0c841668b3e864300ac2de8355082a178c14183210d7f24349f54659903e4faa2dec02b00d216f405d8001001e389c3178b3e8b7b16f4148806900022124007803d082a178c11b89650376086220ac5bd005601a40008f67082a2cfc40f87708b7b00ac1aace270643106459f4067800221242b28659133209aa015c02b0b0201a400782910c22183c461806706420d5424782e705e90d568b985b116aa21ac81f8354864300ac2c080690002212430882910c1e230c03391730b6201d419085bd1afe40e4770944b01e23e342e383050ded16f67b3942d0822006c4c4448f8506056a190c59b00ce2d5403493f90056160400086110522183c46191730b62003c2de9173013a40fc4c484112392113429192bd080a075e7c6815a80cf019c0348b3f07d61e6a033c32100d2184401582910c1e230c2c080011092003c2d880750d7e123c03382f503ae207a247c32100561604034800110921844148860f118616c403a848f0d7d0c86034860f0c220a4401585810002212419094310b721b243df84250b2a07cc238916b0986320c24d8497089a027c3e04321805623c40ad802b0b0201a400088490c220a4430788c30b6201d40078ef506420a3404c88608b7b0b9c6d7433780d627b2190c2910002027414285cd1312227c208876f0ded0b0619b8321148100ae01580690002003c14882c10b7a45cc40f8c2d1dea017c34745bd80d200ac16085bd0002003c317841107ee0a44000881f0d1f21240a08143043225922dec5b10c1e0004007862f0e461042160c02b05820faa247cef5103d0b06034860f0c220a4401580011092003c2d985b1058201d443882e90282120e2d98001109216c403a8483106a1a3c1cf44838c1e184400088490f96207a160c02b0582172c8648ee2858301a4148802b113e0b04330881e85830b042e78355a1924722160c1d102da15bc3358a76805701a4000878105820d54034875f0c1e184414880011092003c2d985b100ea21c446482e90282491c069903d0132027c1eb844d082213dc2908509110a1b8477a828d095605c493c84831332051c01542c1a86201a400780010c22183c1aa8565052216f431c85390b9a18bc208855d0e460fdc25586910dea171c3af8849025e05040a1802d01a60264247844d08aa3bd427b84990582131c0a3848300572c8459489c316162d645428b5f074e063c0154483a7f21ce49de83cd1c86120c72f472382824af415490e48dc3050492392bd055118be1eb814101a516f62b285550aba000400786e30b7a122c04e8861001d16f6000809f10c10d560348e5d04e64fac30786110522) (ReplayFast.packedGroup 6 0x44a40e590930db244bc08182170522038c9ac884707520442071c00f0056056c037804909020a6a05ec049053501be00780bd0b76000403740bd801e02f4000909322521b740e580d5082200f424c9033110a12041ca809d07d9035622580d4817b003c14d806f802e1c2c97d92a6805700ac007821500ca01bc11d800f262200aa037c1cf001e00ac10f900f01c6085403281fd02aa243c94480bd00de079c121800110ba00a4897882703e9090e988829a83cf08542a190450dba512c0f38416843f056c80780e3001e085403281fd02aa243ca16939d051a02f42a1823a8323039418e418ba86a0ff2015c02b001e085c29e8519001e00ac897818b0002064477181f583ea087c49f88e91de1087e138841683eb25641b08ef08323003c240802a8317003c853802b001e056c07282170002043c84986dd02b2062c06ac03f0c06035404e83948317003c148802b02b200042dd90930dba1b2c208800f02b6039410b810f26b214f400085011faa11bc36f84990752167c2ea41598902003a015c00f005603b688f829a81c3056c024c70b217900ae00780170a2a034c7718272802f28e414d400f801e04d40768049002e003c14d815b042609f4108802b15fa038457d402b82b609f4108800f01da0a6c814815902ae084c3b18049002e00ac1c6806f013e3e340fa402b82b6003c076829b0426062c032802a81c303840c88418831703b400780650316087c14d8b1f205217540ab8f6708e1087e0c580ed0092005c007829b0ec640a40ac81f584da079e81c88a90ba9062e0e780ed001e019405e818a83230104418418ba7d20a6a05ec065017a0274109806e81db003c09a8017167e056c2fc800f00ca062c14680ed0092005c80781910002425444a84170e0e07bc7b3419185ea2c0a0c5c04900022254383815b0506003c08e90c701da005c5818d070c8609ca0aec5f70002512c872415382b24514a19824281db00040078065017a005c0ad85f9051a2cfc0078065000202f402480e3082e16841ec8f6681c7079c0fa8186817b088c01e809d2362054c37b4049801e019402485bb02b60a6c3b1902902ae0564a1680bd051a4ca44548583082102f600780490536084c3b1829100ca2442024c017167e005c581800f05220124307806502b60a342d980010c2202f407182370b2e311c0c3820d1092403c09d84b101da0bd40c8839928420c044cc40ed81a6512c1eb8c4c81c7183c2b640bd801e165c6238187041a005ca1692bd071a2c0a024c48f009101960f2904e8093012400b8b3e8093005c581800f026a056c2d980011092183c3088291001e01248638a3b131e045c12f80ec8093003c000903d02b616cc2d888490c1e18441488017009202f4032839907421a2c7dd8521169101861fb8060817b09cc0028137024e0ba446888710d0601d2024c2850b6616c400088490c1e184427388c302aa01841fb84fd00e900ae09d83990272263200bc04902b602f41458283002e00ac148800f201e05740208b9d0d7e087c0c5829b1eba047484a862104620ac4071418b801e05740208049017a056c00b802b0522403c10f81350315087e20989790186154c1f1418b8082056c145828305120a6c95e90e50486008c2af90950c42091c09d84a717ce456c0c5835c82bb00ac5ce800f02ba055c814829b02b602f40248283051200ac14886bf0dee027c7ae86050276087c151c32518a60cb45ec421f99b2399c6de8edf1cae00cc1ea87970eae176c34c83a125d6038a0aec02b173a003c015804902b602f409a828302ba1afc01e8017201e25e40618c8282bb056c05e828300921afc7b3802b001e4af487282430122008c2af8589027633640028be7057a399c6de8e571022399472c8e431c5a0eec01987930ff6012c10f82a30e1d02f67138049801e00ac0ad8049050641342c080bd173a4fc49f5856f0cd6314c09d8324817b003c0248597188e061c106802b209a160c14885bb02b6000468186f7013e034c5ce844d027614845f392eb0742329c1968e54809300ac2dd8001001e056c681860f02ce0a349e68561017a3d7451d85730b0640f45ce804902ba171e16d921e8ac300ac2dd860f0002003c148845f0ac2056c681828d0c2250c42e385831f8a01d45ce88af027604d42518005207a114c13980a92299171e0078135005616ec00793f9279a183c000815b1a060a340b3903d00ca001439c857d009100ae2e3802b0522003c80785cb0826168420b45cb8b8e056c141802b001e0a44144829b0b9608e41ec86bf1eba225408e870704620c2c07143d99eba055c37b809f01a6106420b811d212a22141ec90d90c5a122a2e5c02b16e6171e0158e26877b0c941de8b6a81db04ec466402b801e00ac2cb900f0522104c14d80ed001e00ac2cb8c47030e0834807829108264af402f801d02b6410c1418611046e10441c684a70b8e04ec4a383e88b8f04ec1ba8e5307ae2dba1c6c64327d503b6015800f0b2e403c148841301da0a6a0c9c49908ad03b601590bb0b6650b40078597188e061c10681e5201e0a442098221241603b420388ef0642064c09d84b107ae129c2518b7101561f5444f8fbb060207bc7294193a7d60f5c09d863c81db18440158597241642ec2fc85b3285a003c6238187041a079480782910826088420880ed0326)) (q (ReplayFast.packedGroup 6 0xac1a18183082204a409c813526221b0c2d985b109320ea4150815d0a510a8642484990eaa0cf41d68183025204e40c0817b026a059c28483270d1a02f4136889f05f6056c480917117de010c2278ded037e39f42bf84d31b7d098621b84b083ff20d484a419390fa0cf20afcfc705ee0c9a0a1c59d080900ae09d814105c211b41a083ad012e104416b812f028600ac422821902ba058c7d182a3032505762d9884902be4af40ae86de82bf1974864845709321d541f69039244e24040ad402b85ae11b41a083ad012e10442d983111092034c01590690cc23e8c24283f7191611fc05886f504c20bd4274402b81a60b5c23685b30b622124015815f1472150c28081e12236265c17a88de82bf034c387402b81a6025c208834110920a840af870f118a28e42a1870b0a0207fc0f286f71b0a0abc46c858d116e1e7442a80dd0cb200ac57184cd15b51c3e8e4858d175113a65d78a911716216c5d3446d88da106214fc3ad109a10f421d82fb0769096e14f84e9085a096a37bc15b13320bec481465f8af20f32227c44f1cd50ace41582b28a1f0e142874519870a43c21bac51906e9057e3758c3f061e057c63441db8cbe076a377c011003a0e22367c7d913fd15361b9854d10251b0e98086368d7b082c8c280f88a3718b4165851a8cf719ec25846ab8dbe104234ec2491d69093672e8dc7049a3ad234bc6ff28390ed607483b48d1f089449a4685869e33022e4c22112c105c6375817089fb172427e452d840a14b2341cd3722e5196e18889928cb302d46f643ed89d60e261f98530811f07ac0f9808e86ff4934999437d86fa0e241bf8b8e86fb2a5c1be8ac28577045c95483ed05750abe15793b68c87228c20a42c98c8e0b2231ec901052d0dce36d83728597397475c82cb1ce118de207841900aa411a316cefd1dfe19ac3368f48845b08b420c462b9e1a3c1c3338f0a8c53047c15d45ffa6e633322f1cf3f157d176e4f889b909f227aa236c36b0681100e3a8846d0bfe100a1bdcf8d1dc20dea2e6c3ff0f7a1d422e5c5bf092a24522dfc4c3098a1b6c9714589911e1d4208cc1190dd10eee1dd833c8ae706f40d9874a8adb005497445618a362fb42668a348a9b18a4261454785ee0d4429c453187fe11c228cc3ab057513ae01683ff179112fe2ce9114873b0e741d584be89cf0ab43dc835e897f07f44288538892712a49c78492891b1efc8a144838a62037457587d688f70b5c19343bb931e07621bdc46d08d603bc995434591320eec3f6834506f62262237cc51195a0e1c56944259cf2104e73a86671cf90ffe075886c87fb084c30a810e83b3076419e438d82f607f20dfc38d1ce106d60df81b503f9023e055808e87db18ac8b243d982c20c3a1e8c4bf00410ef63e484b8877713ac62a41c7931e071a1d4cfa306790e566e88ecf049638aa1c7c0351be90e3641d8eb8859339d476382c91c9d0dce37186eb0dde10921b7d15f1ece10521b5c339012d0d568338f67081d0ca61998a06858b0ef4162430b855a086c371835e80131c1c00442af855e4ecc55f42ed85da0c2a192c9ed016a2b7a176c2ed18ea0e3c56142ed870a0e0c57742e98e0e225a162caf9160a0ca457a42b181ae1af2154d2b50a8d028605088ec80d31e9403442a391964392149c1171199090e149824313fd0a4e1c1897484e334545c48b8106de2e8a0cbc93f032d01be037835484db0dcc1764247977e31d41b58c4284870e14504423b950602d44e0421f852611ea0fac881244d05560f982c4824b080c4d740d5999a18dc66540cf8c82191403a40bd9196033a037c06f06621b0a037c9ab066626c2015ca6914be280c2968a6080530a8c5968b1306522d02007c02b024a2bec00780bd042e049406a806f1c4e05540c38029188e154c7e2415580de03542f18e27001e02f4092802b1036167c24a9128817b056c03780bd001d0496015887705220354037800f01c2056c14d8417032244a40728217212600fc09286dd03fa01c42df8f670472058c154816080cb1a7457b402980ca00ac43b800f0052055206ac0d503ea0a6c0ad802b001e085c87e8191225202b42808519091907d6037841881ab003c070806f80de00ac00785bb147214545cb406f801e01bc0ad858303ea0a6c99491290322429c06a41f5801e01bc0acc4a3147101be0158877001e104410f815b07ca16541fa806f03220a6c30285b30a86078c42289cb144a2bf40358dd51bb20ffc2ef927910ad01be007802b10ee087c208859502b60a4403781e7053616d410b9093225203942c086dd02b207d41468f6700be08ec06089f28477211c2a6817705d107d6015887700de0a6c0ac86d902b60394007821707e21b2c148809d24b607d406281b91ebe20b40b0807107a107d69ac83a883cf00043858fdf25f6034a071ca65135a11d452e402b801e038c015806502ab4c4418e829a8223173434b402b81c6003c0ad802b00920442015c00f02b6038c015811183220a6a015c1551dc6003c0aa802b0e163f7c00080e3202e37aa015c00f118a16c42d9800f0e163e240f08fdf0c1e056c13e821101c600ac1cf89990dc604442d9800f0e16183c0ad827d042216c47ef802b073e26640aa800101c6097c24187bf1cba3984355879c82ab2114007411183de1962071c02b001e056c03780490536) (q (ReplayFast.packedGroup 6 0x35e0ad823900020f1403c810d2436469411081c902ee4bcc06b87cb0a72174418288db016105de0ad823900020f1403c810d24360884082807f039209140bb92f3132e46ca05ec1fd107202f2297ce671bd6396472d86071ad90d26843834887cf00142cd83e7021a4a2a274c15b09d2097415686eb0dca4cda288c07506560ed2076c00501d90dd636d82f706e913ce6658c5d06662d22274c02300260974480408780aa102404344d38306025a1bfc1c9081645620e2c1c9053504ae095837e817f071409580be8117183c29840898112001404544cb820a23da261c037256e171408388c0897b1b6c0ec44858d661ab446186e088f71a2c973446d86560a5a227ce631c4a3b2221ec649101504060f68195020110c62ab85531a91096ea00860704b50fde1fb8430805700040154439800a0a6a07ec0fd13fa001414d8439152d03f607e8a9682eb08242668653066a469a07ec43d136629f40358a8d0662082407e8a95029e113c0ba87370f120ee437f88c51539113e07e8a95099a2a6a21eca8d01fa2a540008a990e0a29f419880210f12205c2978a9a81fb2a6c07e8a990873211454840fd81fa2a42218c3ef086621ec23840fd951a0cd40108209151e4bec2408515086626cc07e8a9287a30cd41e843f787de1b7437592e486fb1aac20c407789da01da0e4c0050392102c94f843907f6246a0e4c3f7000a072404b8e6083930a44000864b0d960fdc0e481090b46018c002809702b610c413993eb1a020df421bc10d020a429c897839f022609741694431821a00145d487f3214e14f489785bf08fe1404274437d86fa33245a48c5d0a664eb21fbc1c907cf001477141c9852207240ad827d04220434082811300720f9c0028837021211441fb84312586045416944318072056c13e8211000a20dc084845108ae025c086810500f200b405482f5251600141fa849908060fb62cf90f7098507260ad827d042200e40028097021a041408983ed07ce20dc08482db08ae072428a8521093214241cf8451244e0fdc67383650dc6130c2cd8403a7d60ff63238e6087ef0004403843100f200b21f6c005106e043408281090522222a1f3d277071a0414238807f021a01e437980010c9621e21e4c005012d0eb648990b6871b00042dd437d98ba082453143798ace073a1b0c08d001d0d6e28084871082150437192fc869f0b8423d42b3990a277423a8c7c839b005400e8088827b0d8457e412b800a24b2092c20f039a04ac09e812484df21f418742618706317211ecc4f07062b42109cad518a632844708cae836b31445698c9f11c232b20ced1bd172904c60d9838c824b07242a481b4820333a414640a5a61e32e446a407d987e460420240779156415a02dc2751b7d010e145899e800b04d40028109000202943258005014a016c0ab8213075a232c03b8167000203cc081893302b604ec09c81290962211c05e835b008616d42c08863010601f2052c3ab00b6084c09481390996243c0ab8005075a232c2588c0321ce183409c813b02ae056c11b80bd167e4f3c1be8be6810704c411e407d9cd60f246df405b800a0424288800e800b06740e78615033a0494109876304c201f40e78005075a21e448780a505ea029c041807700b5001609d8125033a040403b8005094a44a422b8ba8800b0014139410182760494109876304c201f40ce81cf052221e40ad807702f222ec33d88db02020bd4228915b16dd08f6159823c833b09840ce810503f70a4445d419d827627dc1cc815b020209f410841258306098205ec39906a606640ce834f18524e7a03bc3ed02120fb4082829100ee128ca1c407783f60fb403b807d01060de48da855b0aaa154c0008125094e127445d826f017a404c4718d50817b470c20180bc86f30fb40bc80830c1a0f7c03b8213020a0a441bc81fc817b0fdc05e8e9b1d6a3af41f38ea887ef329c66b8e6086f30de4053895109610fb60fd800e856b0ad41c2838315e50ebe14881fc875722c410843a9852222220fdc13503f50a4e2bb85751da107ee0c18293039e04e40fd83d707fa05ec10982b98522300a0fdc2b9094644a40fd42b983060a4c0e783fd094e128c36080ad027204a426591290276084c00082910a9e062418883a9189e1c1437f8cac8527128c0c18129027204ec25382131b2a0e6414983ab044a0d3c26585ae85270ae408182928753313c9b68ad085730ff44fb822328410a868c5901d04d61a4427642938522056c1cc854f033a0cf438a83a1073244cc4c6819918520a32130c213021f23cc087425b84ea37e20c9c2f50c6a34aa092c583024905760e782b902b504961d7875a8203067408040bd967e32942d48ca680e30804092402b909200ac05e815d030610640c187070efe16c42d988350c1e0cf415884110d760eb43e5852100e2449c13040718252060409a870709321ac435b83a90b32101400d8071087a068c1a9819282bb00ac1a140bd817a00ac7eb40bd8056212436185b10b6602f4279833d05ee184430780d593320a4a05ec6c30b6616c4015831110920d0c19e9311026a05ec0c0813903060eb4208815d095211fc308860f119202f424984bd07ee2c442428c3f1332115c1418abb09d102f642484a9067a0eb430783270d1a09b406a80bd1196096c22640d588ae39f406a8bee82bb) (ReplayFast.packedGroup 6 0x1ae435a86af044a0a2c17f829703b6105410880750ba2126c47342ff8b0a1ad4311822504f6151c31082bfa36e003a012c585004a0a2e179830105fe0a2a012c6230b0a1abc35a815b03b6009205ec29b057e1ad411280bd0c4a18e42fa80ce817b11ec35786b5057e4af4926811d0c460b7415e834d044a160430785530a8e02f443e42bf8c460b7423d924d057d09062d682408517188c1128625061a09ec145447b8a4a0a6c383847b1b0519ee09a917286570004424827a842309f4108832a8cb30a1c9a8464b82f605e400746498eb21d0a31fc7590e91077e3ac81de8c6b1d6438b46298eb21b5a313c7590fc9189635a86af0a71186636c8707250518560028a288bfb16042ad8074890f00dc1bf435b86b61b6c36c848684bb0144027825c8bdb1c2c1ad42999fbe1c2c14c45c9a12a3eea2dac20b2641018611b806085170a2c14b420381fa081410189c6874b397434e8e2086170e94766429185220c2a051c291014515ce1488572817f0a4405f448585221212265c2910995049614881248b5f0a4444940a585220292021c291008516ae14886288a8f0a442a340d5852203522cfc29112b513f614884fc8b3b0a444ce4599852226822bfc2910b9115d614889328ad70a4446645678522232a2adc2911185155e14888ae8aa70a4444f454f852221c2169c29105a5152e148874a82270a440894539852214e22a4c0391ac6013482445338e16140c608452f85221c1c34488ae890f454c243920e86ef0a4400088491f761bd4067428f9fbe03f20cec37701fa0a3c0ce451181d604b2034c5f90f4a16cc2d8898300d104c6523806b165d01fe14882e100fe139c19e8343026225fc48744e783020d0a270c203040a291c00289d681430a440508878841b0a44106893689870a44261431380760c4a160c5f722be0b0219bc3371691111e223945889bb01046cf448b89f21dca21bc041007a115a19dc20d067510b64a6886e8317062c4da86ce8847014c6b2804d078110168cf83d70fed10062a585aa87f3092c63543c587ae00aa1dac2051a890eb6026808487130f2414d4375812e06147c443558a2600aa193d01d183e0c9c4c842599f021d9c30c825886270154204808880b736dc02d8dce861703040d881611265050e01d8142804b009428842398afa3ec200fc01f04710c1602690cc85770a443bb41eb8e1207aa158c6eb06e9021e01d808680af015c5c142a383920232133c5fd0769033601e80cd04bb06ec14888f482570a4409542438d261a1211dc30b09cd01a60e78068847300441c4422785220a8a111c1cf05610256121809483fb282c00289bc83df01d4216848a83d71a249ca41d784762bf20c5c201040608144d54177800a025c0bb804d03ae062c8a241d7809a07240008ca7000a207c65285ed167d065626384c50b3a10020bbc04d189e01340bb800514aa0cc459f4177809a00140008a55189e082464b814f00c630740108ca482cb329c3818c4e828f2e3c5df83ad1709050e0298088824300ec044411f89c2179205ec3f9001d02463128a86811f0a6c0ad85f9051901fe142815a80f3065415d835c80db00141a14059801e01361e483e71cce001405e806d011e01641f38109021a041403c807f039201346f593eb04a6397472c80911c850136721804d1cba03cc72c80911cca181c3db856a812303cc08f8d0d1dae3b4c30382231ada024476a411f81e6399468d8e611c5a14bc11180a9005a048431f8e5e809b03cc7048e051c1615d43038dff1a16013470387b723fe38041118090817b0f9c049c109012637aa055d15f0cdd024e1f381c90126399c73286071cb9024e0e483e71cae12cc07984231cb902460548878811f0f9c0028109021a041403c807f039203cc112816500da023c0bb93eb01560244016811f1a16024c6b340ab99b237ac7e48e56811f05941f3805900f201fc04781d7044a0014082810d0522047c016806d021211440e48063028610140a381eb0aba02ac0f782671cba02f41398367086e472436240bd817a399a047c07f044a01e40028105021a0f9c148816500da042422880591dea0fbc0a1808f03fa089c1a68272844f0a44084810d020a18a416d827283fb072473380bd1cb907be12e815a828708940fe891f03de3bd40a1830c83df089c8dc855f0c4e131c202416582ca0f9c03c807f0392399472e8105021a05dc08480f30a5d05de11291db0152217a0b2c3e71cba0f9c08493eb0392399c26e80bd80022eac3038e6480b300041e280bd000a042403c810d234a0f9c082807f039201640b2832f02ee07bc03687f083df11440f78fa707f907be110811f05fe23740164177821202f41f3832f1752059606b8165021202f41f3832f021a01e40e4800103de0c4c22b817701f907be05e83e70392429c00080fd0a2a05de5d78afd17162eac5d683872701059608690fc80b30d5408480bd07ce0cbc02c80d7894644a205ed1a504420014086810500f201fc05e86351ece035c85388c521260e7c12286d906aa2fec2e5816481af072408480bd1ece18d426e83e703dd02f68d28221021a041403c807f0002056c1e280d7017a07ac17f83e9214e0f9c08493eb21962ea206bc109000201fc03c8221078a035c0bb810d121643f41f3810903df4fac5d441778db2091438690a703dd))))) (q (q (q (ReplayFast.packedGroup 6 0x97628a845281c70a6c5ae8481169902ce5318ee314ce429c1288a51052a29a412e8a6510ce291c85b87890f1a1f1c3c180e3016629741fb8a5f061a14ec29e86d90dba07840f286ef0ea211c420d83e521562984278847f096a0c642d48a1486330a545348a47216e1e343c1841b215629845338a5f0ca61e2440b825d10ce142c23a430da14e094414a8a69148e42dc3c6873f070e13dc28087df14c1038e8538251052a29a45238387216e44a4245850114c102ce22c84e1148e0a54534825d14ca219443489ad01c603742f586fd074642dc07f92190c161a9c2da878d0f0a169c2d285d301661eb423091e30e361c743a680270ca2189a15fd0a704a10a564628a6284f7034c2c6425d94c600044d68a4714ce1c0c13d8a61144a1c2c51c8fdf09ee11ac128415982b20a5412e93110b963b8c3d38e6082b3003c6bd82950e16056430990bd243a0e9214ac2bf02b2129c3168cca82b3056414a8c8285bb02a46c2429584ba000401782818502105a12ec00104b90a066418b4928c600ec4248281023a0a5403d8ccb09e60b7217fc61b0c410b7684a84a7093a128c09a862b110617244554295909219f41d686c700a2014c8e4830d06323982140c7f728c60a5212ed463001d090601d83ac813b1a6c75b4029806e00a492a825d0139084635786b50b32010c12041f98b620a020ddc60f0bf904861c78e82820f05ec0c083ae80630b746e080311bdd021e1ff802d010e1d4205bc04d10921bbc1d680a30b11029e6c08176810f029c1d74011803600440838109256e152a042cb910002271a00cc4d3010e006425384a312e204841eb80851472332a042c0870032129c2518121009a07e44b883d70376102424e803b039e021433e80b70dd210a479041f9827650e410840b7810e006425384a312e204841eb81bb08120134360849d0076073c00d805300f61ba405b842916c63c9c34f8f2483773cb47948f2f03f21a7c17f4121894e021c00c89710242014c05b8b40810f021c204831e836307947a94087894606c41ef803b039e320ca1c853b225215b436e8086836300ec1f181b1084e11140e783130112242402886dd20621ef493c853b1cee0f0c33d8e74836300ec4988088813b073c81e809d036206ec347802d078e0a14089421192e2458428d405580aa08421d6c3ad0111028e05184b0898f0014424888f1b090bc673c8e2f1cda39bc1788dbe897f0bbc561447b8c860a0c1b744758f3a15844218855243202c421a88b688e70a8c007446d8b2e311c2f08549001d06ce0d981bd075d11ae0c686e686b714041ad44478aae16e20a2cc7d14a209446408c4913ba31fc64480dd0289110636c854083bb13b493781dc86a314e41a8856a881b320456584f919110d364ac8b06833f05041a683d7007e110408582b9033e00042068583001e178499485d4888318bc1a64429908622dc23a879c86430d34190842910920d34206803f02b61d1c1d4829b0b62003c9598551013a023a214c34d004626221c6c03f088d0dce34f8f20869b05041c6803f0b064da47cb8099209a023a181c8450b750c06228825085ff334c2e48cce85e3356c22d884b0f4508a611488210da20bc216ec035006636da15ec5a100be15fa15bcf430d423d12145c6111fbe166a060c1b9018a03040b0857484f7140451c425195c60af41458001137209ec501820704a22b6c2668a8300d642e439b87891a8a2afa145c25115b62b8c57082b7099a280c56f853f15ca2afca1c84f70a020a2c33f8adc856f2b8c54187c515c20af41288adb0ca619d440e878f157e0af43998021056e26e215ecabf116a2b8a128cacb15be2314572825101f90ade0028a0285170a2c50180051372082c07e85d90a310a2e104833501fa1764287425185162b8400093110a8628e438589b914062afc0f184f70a0219dc1d186ff070a2b743c4878d0f0a1e1c33f87530f062034354863115c60cd480d8aa5056e189c2f386130b462a0c0358250856f2b8c27b864f0caa131c556847f092a4c5c015930515650a2e1fb8ad9157e09ec50185d904120e1427789b9225213dc28090ef15b909ee13d8ade84ff1c1c01583db124109ee9888438817f00e405f81090493491c95b809903f5090e1248e2a845b0b543f04211809e11ca066c04f0199021e043853083b7128c45941958002212427541238aca153208dc69904fd02f630f861d0aa500a604e9154804b022c3e04015804a00547b040258052003a00ac0290c8a009416e8623044a0bdc1a18625000a09ec00a822c80533d846c182b7069a1914311815b042218941808039120100967b080250c460b74312830305ee4b8401484cb001d00a605e82dd1b060d34012862505ee0d8429f802927d62e72012c15b044a15c200ac2dd002a11ec1cc40158b0a188c1128025056e005413d86210f5600be6bd800e802b076c312862305ba4b8435c802502463e6415b811b003a008c00a834d0b0a02f411288c5032a0f8c145802f06e60fbc121428b897e198c2ae844108d6101444e4195844a114c4858195097e198c2ae84e5088506561b984290329076e3118585044a11b2012c62305ba0af42c286b50d5e089401281db04f6184c2ab88d283b7188c2c2822508da188c16e82bd004a0d34312830107c218f2012c02505ba0d342c2862325c2) (ReplayFast.packedGroup 6 0x5ec0418e830302129c05d83731e4d060679284a7017505ee2518e828197027427584c081771a8c15b40879a024d32041ce8300f2020c02080e30196071c2538129027602ec043817b07b6412c19e860f05f606fa0bdc1c70196129c02080e3025202ec017808784420764316805f207205ec0c0837b08ca021a0ecc417084618b20e3c0cb094650e459f40cb894e362c071802f0c59022645583d70785020e03c8e831d623884041849d0112199c7578eb70c2e23ec3f788011fea032a044c4a71d71020e75a8117005d01e6741808900f2020c0e3811785c2160c020806d068604d40ec81170562171c18393290c7907661708343026a076436d86e303b60e820e3c08905c2127403c80cf0b060884301904d067a0bcc17d8755037f17842cb822105c2015c27386110aa606cc41a839c81073a0c03c80890106071c09d80cf0b06180c8269311249206fc1eb8bee838f01e404481c7033e130412c84070c060d048a286111d62191c251853a84b3160c82641c780f2160c826808900f2033c02085970bc2071c0df83d705262dba0e3c11705e6367c168833b075d020e74180790112033c75b8e71038e3ae43508083047e0a5426e81bf17d60f5c5f9408380f202240678083047f128c3604083838e39c409a8082838f04ec04482d700f2073c2c1823f0682128c29e8a3903c6071a11fc08900f2067c26082d71d620d0461f864680f30224269815b01124f1c13e80791ce2123c14384a70946121203cc089278e01041b38259022e0b5c7f582f3086248e46949147082e157c1f1823f10c60a0c03c821e84b34f1c1b38293094e0962149c48f0139096675a8eb906ce06fc9e382931d6e39340b986a1091e38dc2e182590fea20242ee85a90c750226017824d00820e9402980890a92129c25183d70c5a50e466541f19bc207c46ee4319800211b4144819f07520d5a183c60f0c220d42014c10900510a1e170812a83871b2c22141b189a6371a0b8c53b036214f2068c00501650286002884901e2028420a40bd80d62bf202cc5cf08a9009600d80130759005602c8025019e0004308860f1092156c05e81f902e2003c205801525f603442e781c284bf4fac191801180220b1a0e1d03502b6070c22b84970b3639849f58647098a07cc1f640d1800219f42268451058e0144027859f22a9005606886110c1e156c0008849017a033c007840b004a07e400a825f050e13f418c425f86362ea413982e7096d005606880bd019e003c20580250b02451418c8ee31cc2097c8e482730a86005424781e3060d0c6606880cf004a3b8c9f5825e850f28e424b85be84bf1fcc73040d1819e003c012800101a105c6067802e817b000401280cf06c1016606780bd00b20a6a05ec025019e11ca012c0050536097c01e8171094e001442480cf0b02184430794310b72003c05e84470b2a22e40e685c5063214bc012844c84bf033c00781710b021f8c14380050b8a35ec2dd931104bd0a1e002803925a1097e2c085b90b26154c2718c8282e305c405e80051092129414d81bb906a383a0b8c0bd026a001442480cf0b020b9c35a86af0aae06ec12f900f00f63f6c05185530c8205c212fc005026a0b9c05e86b50d5e155c0dd8581002a0fa20ddc84902b60e64143825f0bf902f62c0813b20de02f432640cf95e210e41728581067a033c311872505ee0cac4468d82819f2bc419e8157000a21242c086570b62033c66f81ba819f0ef42c08af1067a055c32b85b1000a212435c8835026a186c0678377025204e417d815b118e24021dfc20b13990ef65788581067a055c32b800510920ef430883be877b337c43a81cf03750e4e0f681e5088213c20bac5131229037e1c980de80971cdc3e38817004f0ef4958804b0dfe0e8c50784b902ea194c2bb91ef0b1618cc3f587130f3e1d3401387dd0bde18a226cc40926f6136487740ef81de1442095c295044604aa184c309068106ee30881ba822707b40f08112815f02bc3b4432993fe0ca44fd417182e221f461844ed911e1fa2275c295207913967ec878c89970a6c265912916b513861a18e6089972d6c28a8b4a877b08241de8d448987060410c44b780720eb42b986f080ab307c9b38054819b49142e28051019912d615d83ac89130e3c07142ab833a0aac04142619752098456f433599560cd4628442d97562eec5e08b91068e2f0c37d8489176a10e451584cd029e0cd4216448b866a05344374489973e122c14d84891755122e07e848b17862e445dd84b5216e1e343c188e1215602b420d8bbb04ba2eaa25ac35b1771122e4628bba86af492424783e907320a6c1ab861100860cf2242ceb71bea38dc7598eb904ae3ddc4194475821211ae14a800e830f061c03d80a288c340d433e803b00a600b205bc039016d102685b87d321550fe628490c2844700140c0817b044d072e11181cb12410fde19c84b6838f1b2c0e340d585ae045c15880d485930b245b843c7826a0d0a08cc02302310ebe41685aa871f45d432d8e60832b17dc0ca422580660fe200ac0151421080610084e0803f007400f41ef8e3e07ba06ac22501a90c7e2bc8da6814b02941d7429fa8160a7a185c30b1ccd0c662c08484861b042426142439cd2090c767419b884e066c2fd85cd07c2113217ec0050681038e0718b5d108a2d3214ac13505f9)) (q (ReplayFast.packedGroup 6 0x1ec40748e7b01f639e400a8e7d0d820c0c06f40fb819639ac0198607044a11dc23e8e1908b201ac49e40e9819639ac73a8e7100660f3c3cc87d10f9a13442558e7b01d239e42128607044a38648598e6d095a127c73940e99cf639dc00a85bb1cfa1b0451c80df8d3e32a2066c66d0cd602fc73c40cb9cf6129c25180cd1cf2160c73e80cb093a39dc360869f117a0c0c65440cd9cfa032c20984a31cee1b0434f8cae8197128c2538e77019639f421286c10d3e0f5c66940cb8196128c73b40cb9cea39c427b840707ae005473e86c10d3e33340ba8a39225250e40b88428817f005473e40ab8072042406682bb075a04d40bc817f044d01be09a80ab00de050403480010cfa4a645d484b704e502ae0378141117d01be0379163096a432a04ac3fd09b6056a040c29301010216229849508a1020600080cd00de05fc01c81350b2204ec139897f27d501a6032931100d221147714069908a398451c911f04a21c2c03493110002018c44b929f093216fc45b88550f3a1fcc06e8383045e423c18b406f8002023201bc4c9006d01a63858fb90816150c0f2900480cb0004988808c806f39849f5881a80534c4429440118d420aa2004c011001200040658011050e01ba008c00900524d340328001001e00dc12480108053003c014806e80cb003c004809d00521302004c0650012184400a8001109202540348fbb106a0212034c09500c602ac03480790796002400a8081174502560558009002a02fc18880df0d82002403780ad0002273c07d872d0f16056c5ca820b012a0ec206fc06900f20f2c05d806e817f01a403c806f079602ec004806900de02ac00a80010d820b2c5ba8b95027628bc1988dd7058e0aec06640bb8002491c22e86c88023004403740ab8012005403480790796184400080ab00c6020404240ab800228e44e68009002a02ec03780ad01f61cb43c58bbd0df64ddc5c74085939230445ce406980ca28e4581406589ee0192004c0091d69019600080690e0e056c44a8065002a0214845834701a502160568707000221245c78b03139a0efc5ce85b10b6625b45de81cb06ce0ccc9c184e501f901a60ad8069015602145818333177902ae0348b8f010b4c441fa406981be00540328069171e021488f8b950176000428a80d2810b2be430280850c220194056911f01fa02ac07d87290e7a06b2055c06b208a2882034c065015a000403480ab160627345df83bf0dfe0ec405f878d00d63f64514813501f902ae03280ad0002447c07e82030a1a0ec2034c0691606447c1a6406981be01a404ac26306ce005403280ad0002025488f8bbf015607c4243915e812b03f415a83b5070e1e346a589ce80d3037c308800100d227344e78387051d01a606f861100d601a47ef9045012901a61b380df0c220054032800110922efc17681c7173a02ec0dc806881bf01940568009000242547a090bd00921be45de8b8f160627341df83330b6a0ee406e878d17621cbc7c680fb110e11249e08f2301a60a0c8b281c6817f2e3c4e68bf9076502ae5c789cd01fe2ec2043c2e50255020e000884905fd00260378eb70b4618140048e5d015600a471b85c30106027404340838156168c0048e5d017e020c16182e705b63ae40b984908157168c0078009807a4254000829502560a1c81e80d3257a026c1728e7106c60f0400490e70689021e2ef8e8306220f2c2d1817b094e06043168bc480df056c032c08700ca0f5c1e58079000237d40eb90a716910196032934d00de021c48588c517510196032806f0e0e021c2d88001109200542d989211bea02ac06f88c50a4a0c945d440df83ea1142055c707050a0a0c2d985b10bf20004424915f0ea2102c81f901d0b9e003c2a780df0775024600a808080df019400a808700de0206015800e80df01940438001109237d40318091269a13040d882851cba01bc03d8081048a07ea048ceb1010e019400a8f3902423a0c20583d50f2e1d5c3c9879f1f02457c13e8df501220a0c74186051d6e3a4c7108239119e3a8408f8eae81233adc12b8e3680cb0194269809080cb397404885f90c4204740438001109202ac1fa82c500ca01ec040815707ee086c074820d0462067473840ab9d6a0a2c071866d1d610246024808701220a0c9e3821c8123021c9a68419079601e43904087810e0c8c0074087810e00046fa808d012204d40eb4091861a35ec00085c5286202ac000803922b1021e000830d01220234a188115269a1304043828503f504561868091000202340e685c500f20f2ca1885f9109200e40bf82d306fe242408a8b9681230c8c18693cd05064d34048432386520c8c5ce432980021c2c1ba8329262250ac6e34329865201e41e5835886532bec191d34d062b01fc260430d80922cfc145804917390a2e9a6848f074a4f040d840919b8e18445cb800113923c0c5ce406f80020fd4145806f016a0ca42bd8090860f04d492742d1852631e215bc3eb000a0a6c149c3eb05264c4462742b1861a003a149c293194e0ccc59f429387d60a4c199860d16710a4e3068c8684d3381422d8e0684b303bc3a84247936e27544f3840913bd0076002884900460074258423f87963ce42be8579002a3d1a110c005012e4fda0edcb030bb22d7a0ecc3151739071e123838504d106fe1c58a7883033a0c041823e82f7) (q (ReplayFast.packedGroup 6 0x3262013c047194a0d6c64c908b01da32b40138367009732ac37d8a57040e25544ab8c5105a24ddc3d487890f1e01ac0254027a11632b465586fb01da295c5ea8c9101ba44c40568c5105a2009c35e404793c631440238cad225e3292023c9e3000a295c003804708423292016cad309f2063437f8047070e00b437689e2808f3294569804711c21a640da82090dfe11bc1db87850ef61e243e3873706b6140464c8cab083a45fc266847f0916462c15391831869011e10486ff0d3211bc1db878d0f062b4c0568ca5008e327c855841b04ba3212023cca5015a082437f869908de0edc6428047192201544f180f719561a6423787a906b6326202ac50309ae1e143ae878d0f5a1e243e380f300320c740c8847d01b20e4c5e78cab0f5e11fc2f8910520e21e7c7c3917f23823efc2314047808e1a640da8bd51949011e22c82090dfe1a6423783b70f1a1e0c5698ca508ee2f543d78c9f1f0e42ac83084d8804f01ac5cf82090d2e1e2440b87c70e6e1e3c34c895512ae42c40da835b193232ac19a8026808b006c026403387ae19ba00dc2fd008e00649d289f7024a001408787c3042e006c0198055203a011458140338032043c10b800700022ad49e784cb04b639ea00dc019021e085c00293a5008e25144fb87c3000216ec365803305ea196480e826b09be006c03a841105ae01f203ac6cb039e160c03a8c650d061632019c019021e085c00293a5008e27dc3e1812500aa40740198ba880ab03f40008019021e085c0f293a502b617549cf80b9053a051a023c019274a27dc0928007000a00040238f67009a0bcc77087b306ba0bd40c8842d00aa024c30180791cea2ea43238fdd08ad01e600c89f700f1024e23480798556242c15740558b762ac44298e78808f00640ad8191091e0bd45ce83051751011600c89f7000a4e941a087c3024a00049e782af08a2114c022852104ed011600c86711b9a001c00c93e10b1e17047db87270ffe400c25083948067114c2518450800f0134003815b04fa00cc18a80548067011403c80071bea00646e380331d6e03cc9a691dd1c6d001e022800700a901160228b2f165a011c0268055062200640ad827d1b8e03cc2a28e2105060272022c045005a001475b80550126285a023c3d71d050116104804d062200b400c80050042056c3c680e5008a2d2406493ed1b1639c2022ceb7005a01542ec8001008a16ec75a8b4321c61f9a022c15b0032064413e804d000a3adc6e38341074603cc0608e8326de151402280471c42077c17c81890ae90306000912f07ae04f205fc4fb20f5029e20c8b96800f01341888007017d024e2ec80b321c6287202ac87702b6001400c800f0682015430a8005144200640028191225244bc05680c1145e034407e88e10a06289a02ac0050032003c1a082eb00aa024c0ad83f5014e2e3c2408b8a814f01e411f827d000210b43a286810bd21e243a980790032371c12788110e3208d2049c00507ea000421680f301c62c0c57c81fd00aa085c10483d103aa13342f58f8915f62c042198afe80ab000442985a3003210641e5807901ae2c0a028c03d0522058415c404d801e00661e48018806f00e41d64019809a0adc04983e7021200dc0ad8005225e043401d83ad0a96041402692430392000406f8019061623ac850851d0dba114c02c81008033065c00c839f06a64e6c1464037862600dc8af8176806f001401d83ad00a20c4c012804d02ee029c02a86eb006d037e0268b3f09022ce2016c02d000210b400284cb0da602fe04e815b050602fc03c83cb01264f3205fc15b050601e41e5800107120f749e3402d800210b400286d3005a02fc260402d800210b426580050da6001e084815b00f21554002802d002a02742eb925b279a3adc1a182fd05860bac15680df1ce23ae472681730d42001a06fc109279a03360028d8a813b001404e80bf9b163972016c0790796001412693c70b0e0a0c927809c802f005c0168dbf1ce239d40658e6b1cf615f41e687990f2a1f443d880bf02ce037a05fc2a31cf2181c23e80f30119005e06680bf02ce00b46df804d1cee39c473a80cb1cd639ec2be83cd0f321f4426780e908ae476470c801701ea39e400a8e7d0d821a7c67e40f58c0e0a92074c4ab1cf639d473891d11472210c0e29400819b02fc73a8167005a03346df40bf805a36fc73a80cb1cd602fc73d857d079a1e643e884d5019b033404b8e54817f032c0168dbf00f6073c05f80a3089902fe0168dbf1cea073c059943901d239e40e28015037602fc66640e9819639ac0598dbf0cbe1e643e880df89aa03340c18e54817f39dc73e869f1cf500b673b80cb00c6037c20c80e91cf6005473e86c10d3e00b46669439016500b60658e6b00c6037c73b80331cf60f3c3cc84190fb600b426b9451017d00b60658e6b1cea00cc1e787990fa203a426884ab00c6037c2088419039e00542268457013e4e3c2548437005a0fcc2b440e980c6032c06f84191cee39ac73a8e7100660f3c3ca87b10f321f6c68f816b02da05a472a80cf1cf639f4360869f28a213fc26b81a5031a03a422b844d015a027c0d3873b0c6a03d423c802b08b2070a074cccd169e44a403585da81bf39dc73a80df19062314a1c90af0a7a321c059840d03c2078c266910118fd037e73b80cb1cd639c401983cf0f2a) (ReplayFast.packedGroup 6 0x4fc1d04041806e17dc00f82e100820cfc1708707074206f41cd85f701ca03bc0b180a90b5e1862020c2e1006e1c1c7e840378bee184c00f8037017a04d401c80b7001d00e6170807f02b604f420a40378bee184c00a85b30b62007c01c8037001e035404885130082401468983270116079409082f50232150c09782c8812317dc309801f007200dc04840a1802a00aa01cc5f70c26007c3258175001e00e4205817f02b60b0405041758bee184c00a815b06aa23ba05ecd8b006e003a002c0b3017a001200cc20b003105ce0f9828913a505b614a8060800300044e640478002011a0b5c00109d505a6000824681df0eac0774163875609620b0c00104f5055600084c2828f0eac2764119875604620a2c3ab030d04f60008356825b00041d5846082570eac0fc412580020a02091c001097d0486000838c81470eac051411f8002051208ac0010851044e00081dc821f0eac091410d80020cda085c3ab04fd04260008298820b00040c5410380021012080c001056503fe1d5891e811f000404740fb80024da207ac3ab19a903ce1d583d881170eac04540e9875609ba073c00106c101c6000807081cb0eac09640e3800218da06fc3ab091903661d5853081af0eac1ff40b1875602c2069c001202d0346000924c819b000411340c9800250aa063c00113c90316000883e8187000481a40c18756154205fc3ab02a902ee000859c81730eac4c7409f87561a9204dc001013502761d5888e8127000417740878756074a03ec001139101e61d5868c80e70eac363406d875612c2033c0011f2d018600080d280a3000414d404d80020a5a022c0010431009e00089dc803700044f64019800226ea003c00113ad00164e580018002083c00c810f08ea0006000804d000e16ec0028341004e01f40e780450686033c00c81e90aea044c033815b046e040c03080c3018e1b2c1f8819f0b46006c98c82d700da4e7c386891d24b601cc24984f705da01341888005000239d46368647037e16dc67a4045804e01340028343068201f4085800726b2056c0cf80010b76073c00c803d00a20ae404f81631f1a0df2003c07d008a032c0034045804e01142ba815b00fa073c002804d06820d0c00d807904c20ab4417819900ce08dc9788308808b01f40e78005009a0d0402280270036006441182f904c24f3a03ec0cd009901e600d8ab4808b006c5a48045004e01b60268087050e218a022c01b16be011400d869900da01e427b800109960134188834d06f201f45818b3f0bb20f5c5988b510bd61dac2d1800680fb066c1ef83f880db0004265804d0622006c01380ad00da094c00293190d320d3434c8b311606076c13c881880db1a6401380ad00360134188800526322cc4542838710321e3439f90fb03562ca40c4818d16b21a54607880e808b006c5a4400780321064003402780da024c02640218a3e199c2b7401ba25e006a003c001000e009a00dd129009a033428a8001003601b402280ad0a02094462f8cd111c2331200dc07d09ee0134188801b004201b46888387008a1e34056939280fb008400d86fd00da011405685150a0208045c58a9f18b5006e00d80218902094200dc01b0902318a00dc06d0902006c1c18bae8037013402280ad040a13dc188850d2709001e003801b0a2a44a4003401b8036107c003401b98921c141d1801b009a0c44002807d191202740598c8118fa0824010867f0bd61e143c393ef0c4e20345cb83850a2e1994643409d80360004475407d8036000404e88eb00f9027600d8c8880fb001c2578007009a08843888b53015a039c624801b042e0c4403e809d018a0af4321815a813b00149d78acf032e43ba03ec1a5070e23842938213167a1b3444d402d85c6337a00dd12f000f2e74003806d009a320c290807c800f001c64785eb009a0c44627800514aa08249d6878b10061e343c1870503b218242d18c4f19520e140028a5504122544641802d15a2136464e801b015a08ca00dcc830a122544016865d08a610bc00d83a105ea1274150401b809a006400d8da1167e123c9f0400780da0134003809385c2006a046c409173501b6036804c80fb0b841a54007815a01341888019000a320c52a8c4f24b2030c10480210e0a2e74568823d0f1a1e1439f877b000e32740c681a6800f116400380f308f21ed43ed8b9d009a0064641925915a2313c0028a550412039c26b8427214607dc5e6807d09ee426c61990f5017d01f60d7922f17ce365c4074079a5422d62039cfc7034201cc2ba40758a0225ea02ac0190119012e02580012545012e025903100ea1b02025c04b0002034c000804b00f2056c0e081b7072e480419e8343121e04e43a3404b8096172403c831100aa0004424804b1f761b041b3868b0d0e19e4383888102b601f41a3858306320c8464e8165189e0eec619818f07660a741a4407d809602ec360407980aa012c15886c080eb00543104055800221240ff8fbb00970054041404793ce082c14983b90f121cdc6448047195e0a4c5a1820b0096326c654853314b601ac958404b8bda32a2023cca31952011c27b8a38808f322488e8ad7031a1b9c5d1402d80320992013cca5008e31448538027193e00b452b860d1909011e4628cac804f32146528027009632b4237804680970d1c65240478c1a011c652835b0096)))) (q (q (ReplayFast.packedGroup 6 0x8c00685e505ea147c01a8097030a056c0be9311112e236c3838ccb087e00b6016802e806b005c9f5806909e5008e0328c82802f02ac00b8023001e033c0158017001e067c1a1813500c2005c0078023019e0f12011c02303ce003c00b85e1052a05540664023804600d4007804b1fad00d600782e10047008c01a8135007a012c1a2800f002e033c0568ca9189e2b446198e7d1cf61bfc34f93b8807b003c00b8023006a04d401e860f0c220cf40af804b043e003c00b80cf015a00ec109803f9b622f9a01ec13b006900ee0b2804718a900d60078343068200d4274803d02d6030411d4035801e0d0c011804b05ae0d0461f9173052a0d1473a4023801e005c025870b262228e47c48fdf03c2078c0f2943106820d0c3e18023187e0c3c371849928be13d46c28845023d008e17b80750aa5005e007803f091e00ec1798035212a002420c8023009601041af80170e1651040248a390212184c01b83450be62e1c1784017a12a003c01f848f00760bcc0118035083201041af82f9009601140ad828904e2167c00b4045a12a003c01f848f00760bcc0118035083201041af804b068a36fc0ad82f9008a159c84a848f05e60d7c144806101a201f405d85bd03463d9450d4041891e0be484a811d009602b41b3815b02e60ea46d088970092303c1e186f90312313c5e38ad0807f003c01a841900460d0c01f815b045a01248b98255167d00fe0078023068600ec01a9095023a106402588a1112e09c438593cf167d00ee0078023068100de5f88d32806b11ac01f8067001e008c07d809b0132225c047870b0175008e011800e806707440b6800e805f15bc33393f0805301a45d440259cae007600780291cba00d4028801d004a112c6bd8069212a01bc0258e6301121274089402582b2014200ec01d02b200bc00e83d7088a35ec0348143167e113c0418ca90d3e129c121401d805e009400e83131af6040c04e915f08e24874036844507ae0f7c2138135167e051c22790cf078500760128313007650e410a8445009a457c0808673003a0514280874702ae235c21d40258626398401d8055025a090401280c3009e0104026915f00b200cc01b40419af60102017ce611af6014c0178071008301a408e804080e309044988103048224c41898e610942114c48a8114805f014c01783131af61284229806d824a320a029ce611af610f201ac035001d0106189803b004a01cc34140378bca249c480804c806b0144034815907ae329a014c00f1e0235ec1898035005204b4185848909420f5c5a4815902e20312014c00f006a35ec1898ef91cc200a477d807b006e0e3c244830b02a6010422284950a6a3c12020d4391add00de01a807b062635ec2509439006e0c2c0a983d71df2398424d82ce806f50e416640359af601540a1830b09122cfc017c4a1287100a60078f011af6106c1898ef908b600a4185837b0626014c09681531df239846bd84a7071e336c256849d1e0900a66bd84a70911008609d80ed0a7e50e41288c89190e2f8c100850103523202003c02118be31740039311016500863028050800f008462c8007165e31740148c61109e447c62f402982ce3b8c12880070052315c06e8b2f00d600bc18b8b8a805f001c0108c59029e2cbc395873702dd00a6003802118b22cbc624800d18be213c6304021804231747d1847f00520944003835b118a316c2f18c63031a4dec3eb8741006900a68538c5c804331741ad804100421ca439e90a718c6316c01b80068043317415f802901662cbc18d8007181a053462e835b0042081c62d8071179600bc0364071874e036c8538251031a18fc32487610eea08a2036c00701f2037423d8c568083231462e403784a2178c0c68035a8462e2a014cc5d06b6316c076853f04a2318c1008c61027606a4014402f816a2e2a014c05117ba1c2c97d8bda804704d411140218262001a00fcbe7194e313c64e83711951006601093f08027024c00c81228003004c2d985b1001a00bc0078069081618443079145021e04ac2b1800f00de00949478069001200045d48251196a006c9f580b50bca09a2000c06f004a4a3c03484e308a21b540f7841b04be2efc07e800100e228a45db8b7b1762063424190aa802716cc007807b0816054c6a880df02b6099c043400d806e184400983d7001a038a009c013001a00dc38585f7003e02c445f843323921382009c0370e160034014804500821c1c36c85f70026008c07580d91b0a0fbc6828435055e22ac41e91c91e5100a6014800d006a03ac6c280a9028222fc0068343001a010401b870b065e025201ac5f7003e0392014c5f7003e512c0729082801b17dc00f80370e0e0034014813500821b6409d806d098e34141368016801b0f5c09c85f7003e00340948194801b00dc3838139026a17dc00f802918260032014c13500fe00a2006c0370e0e010409c81350db217dc00f800d002e0da415782df02b900362fb801f006e1c2c383813504a2022c0208459006a0032045c5ff00ff01b421a84c6806b04d409d8368801b00243028e111e2a3ccc79886110f4200d41ea800d260239e43ca80b51dda0c7c38986690801010601b87070db217dc00f8041026a0e841cf812701ea04dc16d80ff01ae0b741b240418bee007c03f83ad0082003a03fc0370bee007c00987070162) (ReplayFast.packedGroup 5 0xa400980170032141414193d08053004c00b82f5050619c413a93ce8033005c0188027002633641ea87970eae009400d80190c0a00b47c18135005100b600d815b004a004c00c86050506163c09a85c10053046c29b4027a6222d22012d3110046004c09a80291692004c64184170832425400c849d094618042e480768047060c00d4005800a0094011801b02b6005c0b093f105c20a144bf8106804b00149888ba8804704d400240218e16004c44b40058036005c0028d8b0b19001600d8097000a3722009c013003600840118a388043004c308801b062200640108fdf1f1204141a18341000e079405980c905ae36145f88027190e31fc6a2814f0e01008e25180a08027320c00984a30045004e00d85a3004a0db42038ccb002604ec0598c5d0682141c8a28cba80270064012836d0b62160c24e809f0036033c085802d00360cf42738ccb062231741a18135121e02240098369031235148e28250805b006c012836d067a139c00c85b10b06183c30880d503da07cc02b80e9022e0a1405240258036033c0158c828047028400dc023001a006400b8159000e003c031806900de0c04009802d005e02cc77180250966332c3818d45196a006c4b580dd0e021af40a58149015d00be016811d001e01a40378013002e00640ac8301000e008c006807b09e6332c0128d4509661e243e38775081e0f9473083cd0f261e643dd87d1005e40e400d937d218e188465a8cbb1832308466680dd02a244f42968b0f097500be0b3805c805b003c03484f3000e332c03780131a8a1e242d18b4900c60f4a014c00d28850066014800d00322e5a014c019172e00645d4870b00521794988802d0b6616c43ea854303ca0d04307853905f6023a016c019212a04745d4852b02b500a600780190051008e011800e8033005c01a8039003202a42f2901d11fe1f3c0068b391c4e19c49f08275279e481425e839101a5006601c8035002e0bd40e8851f003200347dc8b390d7e092c0ad822b22be0dbc7f5861905c60ce401780c6803300e401a801700321afc0708b48803300e400b82f5112e1c1c0168da1060e005c0ad80490032332a016c039002e0bd40ad851f0092332c44b8707005a10ea01cc039002e010401e855905e900e601c8017008200f417a815b0c1e1844067829f008a320c2d985b100f2154c02193f10cc20bdc14691c903da04d43bc4045a4e607ac6d04039802e010401e82f502b610541b782f902b603c40d98038808300f42f287f9203a446c23381a1020e0d3c1a1403d801e00d600b8023001a179401a8d7b002a4fc42b7803d27d601a43358cca807b00ac0114035802e)) (q (ReplayFast.packedGroup 4 0x148428481108023000c01b801900220f84289811d061e03cc0f9842b1b090046003800b067200dc00c8c3f22e60dac00b86050062362c172858d1cea3b1c74380111d890066005800310b2017c21580b08027002c1b58dc900160ce40038003002e30b48b98fa3010a004c50d842b07f602c2009c00b06d6000c16c82d5055a218c6df81410689002e005834301cd002e0098135067a002c17d801902b617e44954013800e004c007400b8016001c009800f00170064003833d0036002c09a8fd10732007c3458552803f1c1c00d8003067a50c437190850171006e00c83c705d20e82005c3431dea002c6ac4019803204cc0038003002e329c5f38b3f065a32a462783810196115c32e84f7003d0066001801510c60054003803b16da00fc653401381022e72003c70b25f6000a002ccaf18aa1c0c02340038042320c011801b0032001419c8013002e001c0128027005204d40c980cb04a20abc1c38003175d00a600d82e10031009e01280130831009600d81830009008e0138005800a00845d44005800a008401140058026056c02480190036025c019848f002e016c002822d2391008e08680b2803300641a1801a8033009425380230026029c01380250036004c00b815b003237ec9f0828305ea04d429b80d320ba084200cc02702b6) (q (ReplayFast.packedGroup 3 0x1400b84510002003c005c07b014500060028003001a005c00a83d7108a00ac485865d2192166c00092270805002600280cf078a000a003c00507ae000a002c2b7000e0074001801708ae148c32e91170006005c228841b000e0014007808101fa02345c44007800e0d0409d800a800f002c16b80130012002c19c80070006005c008845708a2445c32e852308362cfc0b4806b01ee2802008c019091e00440058339000e30b4009801727e201f200cc00307c20f7c00c80f30182195c08e401980060f841ef800b0672001c0088c2d06d613a459f825508be184432b844703e60064054808e8033000c00b8453017e) (ReplayFast.packedGroup 1 0xa2000c00b8005000e11440008009000a001c00080e28013002c87340018012001400183d70006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34486 : (runProg 6 (evenMask 217) (s34486,get4 s34486 0) p34486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h48 h74 h82 h84 h86 h88 h96 h104 h106 h108 h118 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34486 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z759 15),(R Z4911 u36 36),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1814,(R Z5581 u48 48),Z1814,Z1814⟩,⟨(R u127 Z2850 127),Z6934,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z182,(R Z4146 u96 96),Z182,Z182⟩,⟨(R Z1154 u24 24),(R (R Z5062 u84 84) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2104 u42 42),(R (R Z5756 u36 36) u38 38),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3128 63),(R (R Z7249 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4430 u36 36),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1382,(R (R Z5202 u84 84) u86 86),Z1382,Z1382⟩,⟨(R u106 Z2375 106),(R (R Z5963 u18 18) u82 82),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3269 63),(R (R Z7671 u104 104) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u74 Z603 74),(R Z4634 u48 48),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1513,(R (R Z5353 u36 36) u86 86),Z1513,Z1513⟩,⟨(R u113 Z2569 113),Z6547,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4941 u86 86) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1893 u38 38),(R Z5639 u48 48),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2946 113),(R (R (R Z7181 u18 18) u82 82) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4212 u84 84) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1238,(R Z5104 u96 96),Z1238,Z1238⟩,⟨(R u106 Z2179 106),(R (R Z5781 u36 36) u124 124),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3195,(R (R (R Z7265 u18 18) u82 82) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z450 65),(R Z4500 u48 48),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1403,(R (R Z5243 u48 48) u84 84),Z1403,Z1403⟩,⟨(R u106 Z2391 106),(R (R Z6190 u18 18) u82 82),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3359,(R Z7714 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z660 79),(R Z4718 u48 48),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R (R Z5380 u36 36) u86 86) u124 124),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2636 113),Z6659,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4006 u96 96),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z966 u84 84),(R Z4987 u48 48),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1922,(R Z5702 u48 48),Z1922,Z1922⟩,⟨(R u106 Z2997 106),(R (R Z7201 u18 18) u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z275,(R (R Z4274 u36 36) u86 86),Z275,Z275⟩,⟨Z1287,(R Z5140 u96 96),Z1287,Z1287⟩,⟨Z2235,(R Z5806 u38 38),Z2235,Z2235⟩,⟨(R Z3228 u118 118),(R (R (R Z7283 u18 18) u82 82) u108 108),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u106 (R u74 Z504 74) 106),(R Z4550 u96 96),(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z5275 u36 36) u84 84) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R Z2504 u104 104),(R (R Z6210 u18 18) u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3458,(R Z7827 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z711,(R (R Z4775 u38 38) u84 84),Z711,Z711⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5415 u86 86) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),(R (R Z6754 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3703⟩⟩,⟨⟨⟨Z139,(R Z4080 u96 96),Z139,Z139⟩,⟨Z1065,(R Z5024 u38 38),Z1065,Z1065⟩,⟨Z2002,(R (R (R Z5723 u38 38) u96 96) u124 124),Z2002,Z2002⟩,⟨(R u127 Z3063 127),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4336 u38 38),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u74 Z1326 74),(R Z5162 u38 38),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2326,Z5829,Z2326,Z2326⟩,⟨(R u127 Z3252 127),(R Z7427 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4592 u38 38),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1496,(R (R Z5310 u84 84) u124 124),Z1496,Z1496⟩,⟨(R u113 Z2532 113),Z6283,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3540⟩,⟨⟨(R u79 Z742 79),(R (R Z4864 u36 36) u48 48),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z1756 106),(R Z5541 u96 96),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2777 u38 38),(R (R Z6867 u104 104) u118 118),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3842,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z764 15),Z4920,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1848,(R Z5586 u124 124),Z1848,Z1848⟩,⟨(R Z2881 u24 24),(R Z6975 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4156 u38 38),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1161 88),(R Z5072 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2112 106),(R (R Z5760 u36 36) u38 38),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3153 127),(R (R Z7253 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4450,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1389,(R (R Z5212 u36 36) u84 84),Z1389,Z1389⟩,⟨(R u106 Z2379 106),(R (R Z6036 u18 18) u82 82),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3293 127),(R Z7679 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z618,(R Z4678 u48 48),Z618,Z618⟩,⟨Z1517,(R (R (R Z5363 u36 36) u86 86) u96 96),Z1517,Z1517⟩,⟨Z2594,Z6556,Z2594,Z2594⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,(R (R Z4948 u48 48) u86 86),Z922,Z922⟩,⟨Z1900,(R (R Z5654 u38 38) u96 96),Z1900,Z1900⟩,⟨(R u113 Z2955 113),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4238 u48 48) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1260,(R Z5113 u124 124),Z1260,Z1260⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z5785 u36 36) u48 48),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3200,(R (R Z7269 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u106 (R u74 Z489 74) 106),(R (R Z4518 u38 38) u96 96),(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,⟨Z1407,(R (R Z5254 u48 48) u84 84),Z1407,Z1407⟩,⟨Z2398,(R (R Z6194 u18 18) u82 82),Z2398,Z2398⟩,⟨Z3393,(R Z7723 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R Z694 u10 10),(R Z4734 u84 84),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5386 u38 38) u48 48) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2665,Z6672,Z2665,Z2665⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4016 u38 38),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,(R (R Z5008 u48 48) u96 96),Z979,Z979⟩,⟨Z1959,(R (R (R Z5708 u36 36) u38 38) u96 96),Z1959,Z1959⟩,⟨(R u106 Z3010 106),(R (R Z7218 u18 18) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z288,(R Z4284 u86 86),Z288,Z288⟩,⟨Z1295,(R Z5147 u96 96),Z1295,Z1295⟩,⟨(R Z2240 u108 108),(R (R Z5811 u38 38) u48 48),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3234 63),(R (R Z7287 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4560 u36 36),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1470,(R (R (R Z5281 u38 38) u48 48) u84 84),Z1470,Z1470⟩,⟨(R u49 Z2511 49),(R (R Z6218 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3464,(R Z7831 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u74 Z716 74),(R (R Z4789 u36 36) u86 86),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5429 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2739 113),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3722⟩⟩,⟨⟨⟨Z155,(R Z4087 u38 38),Z155,Z155⟩,⟨(R Z1072 u86 86),(R Z5028 u38 38),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2019,(R (R Z5728 u48 48) u96 96),Z2019,Z2019⟩,⟨Z3086,(R (R Z7237 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z340 79),Z4358,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1336 u82 82),Z5167,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2339,(R (R Z5833 u48 48) u124 124),Z2339,Z2339⟩,⟨(R u127 Z3256 127),(R Z7442 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z574,(R Z4604 u38 38),Z574,Z574⟩,⟨Z1501,(R Z5328 u86 86),Z1501,Z1501⟩,⟨(R u113 Z2536 113),Z6412,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3560⟩,⟨⟨(R u79 Z746 79),(R Z4870 u38 38),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1787 u36 36),(R (R Z5549 u36 36) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2811 63),(R (R Z6902 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z788 79),(R (R Z4926 u84 84) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5606 u96 96) u124 124),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u88 Z2903 88),Z6988,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z194,(R Z4174 u48 48),Z194,Z194⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5079 u38 38) u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2122,(R Z5765 u36 36),Z2122,Z2122⟩,⟨(R u127 Z3164 127),(R (R Z7257 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4470 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,(R (R Z5224 u84 84) u96 96),Z1394,Z1394⟩,⟨Z2383,(R (R Z6174 u18 18) u82 82),Z2383,Z2383⟩,⟨Z3318,Z7686,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z645 79),(R Z4694 u48 48),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1532,(R (R Z5370 u86 86) u96 96),Z1532,Z1532⟩,⟨(R u113 Z2621 113),Z6591,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z940,(R Z4968 u96 96),Z940,Z940⟩,⟨Z1907,(R Z5662 u96 96),Z1907,Z1907⟩,⟨Z2965,(R (R Z7192 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨Z255,(R Z4250 u84 84),Z255,Z255⟩,⟨Z1265,(R Z5128 u36 36),Z1265,Z1265⟩,⟨Z2193,(R Z5790 u38 38),Z2193,Z2193⟩,⟨Z3213,(R (R (R (R Z7273 u18 18) u82 82) u104 104) u108 108),Z3213,Z3213⟩⟩,⟨⟨(R u74 Z496 74),(R Z4532 u96 96),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1411,(R (R (R Z5264 u48 48) u84 84) u96 96),Z1411,Z1411⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6199 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3399,(R Z7728 u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u74 Z702 74),(R Z4749 u124 124),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1627 u24 24),(R (R Z5393 u48 48) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2679,Z6691,Z2679,Z2679⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4058 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z5012 u36 36) u38 38),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5714 u36 36) u96 96),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u63 Z3019 63),(R (R (R Z7225 u18 18) u82 82) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4300 u48 48) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1311 u10 10),(R (R Z5153 u36 36) u48 48),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R (R (R Z2264 u36 36) u42 42) u48 48),(R Z5815 u38 38),(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z2264 u36 36) u42 42) u48 48)⟩,⟨(R u63 Z3241 63),(R (R (R Z7292 u18 18) u82 82) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4574 u36 36) u48 48),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1480,(R (R Z5288 u48 48) u84 84),Z1480,Z1480⟩,⟨(R u49 Z2524 49),(R (R Z6223 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3506,(R Z7852 u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z727 15),(R Z4822 u48 48),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5509,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2750 u118 118),(R (R Z6763 u18 18) u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3729⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4106 u48 48),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1085,Z5042,Z1085,Z1085⟩,⟨(R Z2028 u104 104),(R (R Z5747 u48 48) u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3094,(R (R (R Z7241 u18 18) u82 82) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z346 79),(R Z4380 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1366,Z5191,Z1366,Z1366⟩,⟨Z2344,(R Z5855 u124 124),Z2344,Z2344⟩,⟨(R u127 Z3260 127),(R Z7641 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z588 u10 10),(R (R Z4608 u38 38) u48 48),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1505,(R (R Z5336 u48 48) u86 86),Z1505,Z1505⟩,⟨(R u113 Z2540 113),(R Z6467 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3572⟩,⟨⟨(R u79 Z750 79),(R Z4875 u38 38),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1797,(R (R Z5557 u38 38) u124 124),Z1797,Z1797⟩,⟨(R u63 Z2826 63),(R (R Z6908 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z810 u96 96),(R Z4934 u84 84),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5621 u38 38) u48 48),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u49 Z2921 49),(R (R Z7177 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4186,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5085 u86 86),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z5776 u36 36),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨Z3177,(R (R Z7261 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4478 u38 38),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1399,(R (R Z5233 u84 84) u124 124),Z1399,Z1399⟩,⟨(R u106 Z2387 106),(R (R Z6184 u18 18) u82 82),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3328,(R Z7703 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z656 79),(R Z4710 u48 48),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5376 u36 36) u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2632 113),(R Z6624 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3980,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z961,(R Z4977 u124 124),Z961,Z961⟩,⟨Z1917,(R (R Z5676 u38 38) u48 48),Z1917,Z1917⟩,⟨(R Z2986 u42 42),(R (R (R Z7197 u18 18) u82 82) u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4262 u86 86),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1274,(R Z5136 u124 124),Z1274,Z1274⟩,⟨Z2214,(R Z5802 u38 38),Z2214,Z2214⟩,⟨Z3222,(R (R (R Z7277 u18 18) u82 82) u104 104),Z3222,Z3222⟩⟩,⟨⟨(R u106 (R u74 Z500 74) 106),(R Z4542 u96 96),(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,⟨Z1423,(R (R (R Z5268 u36 36) u38 38) u84 84),Z1423,Z1423⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6204 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3437,(R (R Z7752 u104 104) u118 118),Z3437,Z3437⟩⟩,⟨⟨Z706,(R Z4759 u38 38),Z706,Z706⟩,⟨(R Z1631 u24 24),(R Z5409 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2697 u84 84) u124 124),(R (R Z6748 u18 18) u82 82),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4070,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1048,(R (R Z5019 u36 36) u124 124),Z1048,Z1048⟩,⟨Z1977,(R (R Z5719 u38 38) u96 96),Z1977,Z1977⟩,⟨(R u127 Z3056 127),(R (R Z7229 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z300,Z4322,Z300,Z300⟩,⟨Z1318,(R Z5157 u38 38),Z1318,Z1318⟩,⟨Z2300,Z5825,Z2300,Z2300⟩,⟨(R u127 Z3248 127),(R Z7341 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4580 u36 36),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1490,(R (R Z5303 u48 48) u84 84),Z1490,Z1490⟩,⟨(R u113 Z2528 113),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3527⟩,⟨⟨(R u15 Z732 15),(R (R Z4855 u48 48) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1750,(R (R Z5532 u36 36) u96 96),Z1750,Z1750⟩,⟨Z2768,(R Z6827 u118 118),Z2768,Z2768⟩,Z3745⟩⟩,⟨⟨⟨Z174,(R Z4126 u86 86),Z174,Z174⟩,⟨(R Z1100 u24 24),(R Z5053 u48 48),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R Z5751 u96 96),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨Z3124,(R (R Z7245 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R Z374 u24 24),(R Z4408 u48 48),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1375,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1375,Z1375⟩,⟨Z2358,(R (R Z5869 u48 48) u124 124),Z2358,Z2358⟩,⟨Z3264,(R Z7658 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4616 u38 38) u124 124),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1509,(R (R Z5343 u38 38) u86 86),Z1509,Z1509⟩,⟨(R u49 Z2544 49),Z6518,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3579⟩,⟨⟨(R u79 Z754 79),(R Z4900 u48 48),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1808,Z5572,Z1808,Z1808⟩,⟨(R u127 Z2841 127),(R (R Z6914 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z760 15),(R Z4912 u38 38),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1815,(R (R Z5582 u48 48) u124 124),Z1815,Z1815⟩,⟨(R u127 Z2852 127),Z6971,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z185,(R Z4148 u96 96),Z185,Z185⟩,⟨(R u88 Z1156 88),(R (R Z5064 u38 38) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2107 u42 42),(R (R (R Z5757 u36 36) u38 38) u48 48),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3140 63),(R (R (R Z7250 u18 18) u82 82) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4432 u36 36),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1383,(R (R (R Z5204 u48 48) u84 84) u86 86),Z1383,Z1383⟩,⟨Z2376,(R (R Z5964 u18 18) u82 82),Z2376,Z2376⟩,⟨(R u63 Z3271 63),(R Z7672 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4636 u48 48),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1514,(R (R Z5354 u38 38) u86 86),Z1514,Z1514⟩,⟨(R u113 Z2570 113),Z6548,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4942 u36 36) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1894 u38 38),(R Z5647 u48 48),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2947 113),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4214 u36 36) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1245,(R Z5105 u36 36),Z1245,Z1245⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z5782 u36 36),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨Z3196,(R (R Z7266 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z452 65),(R Z4506 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,(R (R Z5245 u84 84) u124 124),Z1404,Z1404⟩,⟨(R u106 Z2392 106),(R (R Z6191 u18 18) u82 82),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3372,(R Z7715 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z669,(R Z4720 u48 48),Z669,Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5381 u36 36) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2647,Z6663,Z2647,Z2647⟩,Z3645⟩⟩,⟨⟨⟨Z88,(R Z4008 u96 96),Z88,Z88⟩,⟨(R Z967 u84 84),(R Z4989 u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1923,(R Z5704 u48 48),Z1923,Z1923⟩,⟨(R u106 Z3001 106),(R (R Z7215 u18 18) u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z277,(R (R Z4278 u38 38) u86 86),Z277,Z277⟩,⟨Z1288,(R (R Z5144 u48 48) u96 96),Z1288,Z1288⟩,⟨(R Z2236 u108 108),(R (R Z5807 u38 38) u48 48),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3229 u118 118),(R (R (R Z7284 u18 18) u82 82) u108 108),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u106 (R u74 Z505 74) 106),(R Z4552 u96 96),(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,⟨(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R Z5276 u36 36) u84 84),(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6212 u18 18) u82 82),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3460,(R (R Z7828 u104 104) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z712,(R (R Z4780 u48 48) u84 84),Z712,Z712⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5416 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),(R (R Z6755 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3704⟩⟩,⟨⟨⟨Z141,(R Z4084 u36 36),Z141,Z141⟩,⟨Z1069,(R (R Z5025 u38 38) u48 48),Z1069,Z1069⟩,⟨Z2003,(R (R Z5724 u38 38) u96 96),Z2003,Z2003⟩,⟨(R Z3068 u124 124),(R (R Z7234 u18 18) u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z331 79),Z4350,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1327,(R (R Z5163 u38 38) u124 124),Z1327,Z1327⟩,⟨Z2329,(R Z5830 u124 124),Z2329,Z2329⟩,⟨(R u127 Z3253 127),Z7431,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4598 u38 38),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1497,(R (R Z5312 u84 84) u124 124),Z1497,Z1497⟩,⟨(R u113 Z2533 113),(R Z6288 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3542⟩,⟨⟨(R u79 Z743 79),(R Z4865 u36 36),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1761,(R (R Z5542 u36 36) u38 38),Z1761,Z1761⟩,⟨(R Z2778 u38 38),(R Z6868 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3845,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z766 15),(R (R Z4921 u84 84) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1854,(R (R Z5598 u36 36) u96 96),Z1854,Z1854⟩,⟨(R Z2883 u24 24),Z6979,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z191 u84 84),Z4158,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 Z1162 88),(R Z5074 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2113 106),(R Z5762 u36 36),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3154 127),(R (R Z7254 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4454 u48 48),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1390,(R (R Z5218 u48 48) u84 84),Z1390,Z1390⟩,⟨(R u106 Z2380 106),Z6054,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3298 127),Z7682,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4680 u48 48),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1518,(R (R (R Z5364 u38 38) u86 86) u96 96),Z1518,Z1518⟩,⟨(R u49 Z2597 49),(R Z6563 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z923,(R Z4949 u86 86),Z923,Z923⟩,⟨Z1901,(R (R Z5659 u48 48) u96 96),Z1901,Z1901⟩,⟨(R u113 Z2956 113),(R (R Z7187 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z244,(R (R Z4240 u48 48) u84 84),Z244,Z244⟩,⟨Z1261,Z5114,Z1261,Z1261⟩,⟨Z2189,(R (R Z5786 u36 36) u124 124),Z2189,Z2189⟩,⟨Z3201,(R (R (R Z7270 u18 18) u82 82) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z4520 u38 38) u96 96),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1408,(R Z5257 u84 84),Z1408,Z1408⟩,⟨Z2401,(R (R Z6195 u18 18) u82 82),Z2401,Z2401⟩,⟨Z3394,(R Z7724 u108 108),Z3394,Z3394⟩⟩,⟨⟨Z695,(R Z4740 u96 96),Z695,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5387 u38 38) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2668 u36 36),(R Z6675 u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4034 u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z980,(R Z5009 u96 96),Z980,Z980⟩,⟨Z1968,(R (R Z5709 u36 36) u96 96),Z1968,Z1968⟩,⟨(R u106 Z3011 106),(R (R Z7219 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z291,(R Z4290 u86 86),Z291,Z291⟩,⟨Z1301,(R (R Z5148 u36 36) u38 38),Z1301,Z1301⟩,⟨Z2241,(R (R (R Z5812 u38 38) u48 48) u124 124),Z2241,Z2241⟩,⟨(R u63 Z3235 63),(R (R (R Z7288 u18 18) u82 82) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4568 u36 36),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1471,(R (R Z5282 u38 38) u84 84),Z1471,Z1471⟩,⟨(R u49 Z2514 49),(R (R Z6219 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3465,(R (R Z7832 u104 104) u118 118),Z3465,Z3465⟩⟩,⟨⟨Z717,(R (R Z4790 u38 38) u86 86),Z717,Z717⟩,⟨Z1712,(R (R Z5455 u38 38) u96 96),Z1712,Z1712⟩,⟨(R u113 Z2743 113),(R (R Z6760 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3725⟩⟩,⟨⟨⟨Z158,(R Z4088 u38 38),Z158,Z158⟩,⟨(R Z1074 u86 86),Z5030,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2024 u104 104),(R Z5738 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3087,(R (R Z7238 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z341 79),Z4366,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,(R Z5168 u48 48),Z1341,Z1341⟩,⟨Z2341,(R Z5834 u48 48),Z2341,Z2341⟩,⟨(R u127 Z3257 127),(R Z7638 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z583,(R (R Z4605 u38 38) u48 48),Z583,Z583⟩,⟨Z1502,(R (R Z5329 u86 86) u96 96),Z1502,Z1502⟩,⟨(R u113 Z2537 113),Z6416,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3564⟩,⟨⟨(R u79 Z747 79),(R Z4871 u38 38),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1788 u36 36),(R Z5550 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2814 63),(R (R Z6905 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z789 79),(R (R Z4927 u36 36) u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1867 u104 104),(R Z5607 u96 96),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z7173 u18 18) u82 82),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4176 u48 48),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5080 u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2135,(R (R Z5766 u36 36) u124 124),Z2135,Z2135⟩,⟨(R u127 Z3165 127),(R (R (R Z7258 u18 18) u82 82) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4472 u96 96),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1395,(R (R Z5225 u36 36) u84 84),Z1395,Z1395⟩,⟨Z2384,(R (R Z6175 u18 18) u82 82),Z2384,Z2384⟩,⟨Z3320,(R Z7687 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z646 79),(R Z4696 u48 48),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1533,(R (R (R Z5371 u86 86) u96 96) u124 124),Z1533,Z1533⟩,⟨(R u113 Z2622 113),(R Z6596 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,(R Z4969 u36 36),Z941,Z941⟩,⟨Z1911,(R (R Z5668 u36 36) u48 48),Z1911,Z1911⟩,⟨Z2966,(R (R Z7193 u18 18) u82 82),Z2966,Z2966⟩⟩,⟨⟨Z258,(R Z4254 u86 86),Z258,Z258⟩,⟨Z1267,(R Z5129 u38 38),Z1267,Z1267⟩,⟨Z2199,(R Z5791 u38 38),Z2199,Z2199⟩,⟨Z3215,(R (R (R Z7274 u18 18) u82 82) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u74 Z497 74),(R Z4536 u96 96),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1412,(R (R Z5265 u84 84) u96 96),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6200 u18 18) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3432,Z7729,Z3432,Z3432⟩⟩,⟨⟨(R u74 Z703 74),(R Z4752 u86 86),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1628 u24 24),(R (R Z5404 u48 48) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2685,(R Z6696 u118 118),Z2685,Z2685⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4060 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,(R Z5016 u36 36),Z1023,Z1023⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R (R Z5715 u36 36) u96 96) u124 124),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u63 Z3024 63),(R (R Z7226 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4306 u86 86) u124 124),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R (R Z1314 u10 10) u18 18),(R Z5154 u36 36),(R (R Z1314 u10 10) u18 18),(R (R Z1314 u10 10) u18 18)⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R Z5816 u38 38) u124 124),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3242 63),Z7295,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4576 u36 36) u48 48),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1481,(R Z5298 u84 84),Z1481,Z1481⟩,⟨(R u113 Z2525 113),(R (R Z6224 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3510⟩,⟨⟨(R u15 Z728 15),(R Z4824 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5510 u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2755,Z6767,Z2755,Z2755⟩,Z3735⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4108 u48 48),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1086,(R Z5047 u48 48),Z1086,Z1086⟩,⟨Z2029,(R (R (R Z5748 u48 48) u96 96) u124 124),Z2029,Z2029⟩,⟨Z3095,(R (R Z7242 u18 18) u82 82),Z3095,Z3095⟩⟩,⟨⟨Z353,(R Z4384 u36 36),Z353,Z353⟩,⟨Z1369,(R Z5192 u124 124),Z1369,Z1369⟩,⟨Z2345,Z5856,Z2345,Z2345⟩,⟨(R u127 Z3261 127),Z7642,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z589 u10 10),(R Z4610 u38 38),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1506,(R (R Z5338 u86 86) u124 124),Z1506,Z1506⟩,⟨Z2541,(R Z6468 u104 104),Z2541,Z2541⟩,Z3574⟩,⟨⟨(R u79 Z751 79),(R Z4890 u48 48),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1798,(R Z5558 u38 38),Z1798,Z1798⟩,⟨(R u127 Z2834 127),(R (R Z6909 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4935 u84 84) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,(R (R Z5623 u38 38) u124 124),Z1871,Z1871⟩,⟨(R u49 Z2932 49),(R (R Z7178 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4190 u84 84) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5086 u86 86) u124 124),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2170 106),(R Z5778 u36 36),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3186,(R (R Z7262 u18 18) u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z446 65),Z4482,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,(R (R Z5236 u84 84) u96 96),Z1400,Z1400⟩,⟨Z2388,(R (R Z6186 u18 18) u82 82),Z2388,Z2388⟩,⟨Z3351,(R Z7707 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z657 79),(R Z4712 u48 48),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5377 u36 36) u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2633 113),Z6628,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3986 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z963,(R Z4980 u96 96),Z963,Z963⟩,⟨Z1918,(R Z5679 u38 38),Z1918,Z1918⟩,⟨Z2987,(R (R Z7198 u18 18) u82 82),Z2987,Z2987⟩⟩,⟨⟨(R Z271 u38 38),(R Z4266 u86 86),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1282,Z5137,Z1282,Z1282⟩,⟨Z2215,(R (R Z5803 u38 38) u48 48),Z2215,Z2215⟩,⟨(R Z3224 u118 118),(R (R (R Z7278 u18 18) u82 82) u108 108),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u106 (R u74 Z501 74) 106),(R Z4544 u96 96),(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R Z5269 u36 36) u84 84),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R (R Z6206 u18 18) u82 82) u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3451,(R Z7753 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u74 Z708 74),(R Z4764 u48 48),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5412 u48 48) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2698 u84 84) u124 124),(R (R Z6749 u18 18) u82 82),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4072,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1049,(R Z5020 u36 36),Z1049,Z1049⟩,⟨Z1978,(R (R Z5720 u38 38) u96 96),Z1978,Z1978⟩,⟨(R u127 Z3057 127),(R (R Z7230 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4326 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u74 Z1320 74),(R Z5159 u38 38),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2314,(R Z5826 u124 124),Z2314,Z2314⟩,⟨(R u127 Z3249 127),(R Z7351 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4584 u36 36) u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1492,(R (R Z5307 u48 48) u84 84),Z1492,Z1492⟩,⟨(R u113 Z2529 113),(R (R Z6230 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3531⟩,⟨⟨(R u15 Z734 15),(R (R Z4857 u96 96) u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u106 Z1752 106),(R (R Z5533 u38 38) u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2774 u38 38),Z6828,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3746⟩⟩,⟨⟨⟨Z176,Z4130,Z176,Z176⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5054 u124 124),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5752 u96 96) u124 124),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z3125 63),(R (R (R Z7246 u18 18) u82 82) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z376 u24 24),Z4422,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1376,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1376,Z1376⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),(R Z5870 u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,⟨(R u63 Z3265 63),(R Z7665 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u74 Z594 74),(R Z4618 u38 38),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1510,(R (R Z5348 u48 48) u86 86),Z1510,Z1510⟩,⟨(R u49 Z2546 49),(R Z6526 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3589⟩,⟨⟨(R u79 Z755 79),(R Z4904 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1809,(R Z5573 u48 48),Z1809,Z1809⟩,⟨(R u127 Z2846 127),(R (R (R Z6915 u18 18) u82 82) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z761 15),(R Z4917 u48 48),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,(R Z5583 u48 48),Z1817,Z1817⟩,⟨Z2859,Z6973,Z2859,Z2859⟩⟩,⟨⟨(R Z188 u84 84),(R Z4152 u36 36),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 Z1158 88),(R (R Z5069 u48 48) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2108 u42 42),(R (R Z5758 u36 36) u38 38),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3151 127),(R (R Z7251 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4434 u38 38),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1387,(R (R (R Z5206 u84 84) u86 86) u124 124),Z1387,Z1387⟩,⟨Z2377,(R (R Z6034 u18 18) u82 82),Z2377,Z2377⟩,⟨(R u63 Z3273 63),(R Z7676 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z608,Z4674,Z608,Z608⟩,⟨Z1515,(R (R Z5359 u48 48) u86 86),Z1515,Z1515⟩,⟨(R u113 Z2575 113),(R Z6551 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4943 u38 38) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1896 u38 38),(R (R Z5648 u48 48) u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2952 113),(R (R Z7184 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4216 u36 36) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1257,(R Z5106 u38 38),Z1257,Z1257⟩,⟨(R u106 (R u74 Z2181 74) 106),(R (R Z5783 u36 36) u48 48),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨Z3197,(R (R (R Z7267 u18 18) u82 82) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u74 Z486 74),Z4510,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1405,(R (R Z5247 u84 84) u96 96),Z1405,Z1405⟩,⟨(R u106 Z2393 106),(R (R Z6192 u18 18) u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3378,(R (R Z7716 u104 104) u118 118),Z3378,Z3378⟩⟩,⟨⟨Z671,Z4726,Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5384 u38 38) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2652,(R Z6667 u118 118),Z2652,Z2652⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4012 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z969,(R (R Z5002 u36 36) u96 96),Z969,Z969⟩,⟨Z1955,Z5706,Z1955,Z1955⟩,⟨(R u106 Z3008 106),(R (R Z7216 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z284,(R (R Z4280 u38 38) u86 86),Z284,Z284⟩,⟨Z1289,(R Z5145 u96 96),Z1289,Z1289⟩,⟨(R Z2237 u108 108),(R Z5808 u38 38),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3232 63),(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z4554 u36 36) u38 38),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1447,(R (R Z5277 u38 38) u84 84),Z1447,Z1447⟩,⟨(R u49 Z2509 49),(R (R (R Z6214 u18 18) u82 82) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3462,(R Z7829 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u74 Z714 74),(R (R Z4782 u84 84) u124 124),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5417 u86 86) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z6756 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3716⟩⟩,⟨⟨⟨Z149,(R Z4085 u38 38),Z149,Z149⟩,⟨(R Z1070 u86 86),(R Z5026 u38 38),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2015,(R Z5726 u96 96),Z2015,Z2015⟩,⟨Z3073,(R (R Z7235 u18 18) u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z334 79),(R Z4354 u48 48),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u74 Z1330 74),(R Z5164 u38 38),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2330,Z5831,Z2330,Z2330⟩,⟨(R u127 Z3254 127),(R Z7432 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z562,(R Z4600 u38 38),Z562,Z562⟩,⟨Z1499,(R (R Z5318 u38 38) u86 86),Z1499,Z1499⟩,⟨(R u113 Z2534 113),Z6292,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3543⟩,⟨⟨(R u79 Z744 79),(R (R Z4866 u36 36) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,(R Z5546 u36 36),Z1765,Z1765⟩,⟨(R Z2779 u38 38),(R Z6883 u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3847,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z785 79),(R Z4923 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1860,(R (R Z5599 u38 38) u96 96),Z1860,Z1860⟩,⟨(R Z2884 u24 24),(R Z6980 u118 118),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z192 u84 84),Z4168,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1181,(R (R Z5077 u86 86) u96 96),Z1181,Z1181⟩,⟨(R u106 Z2115 106),(R Z5763 u36 36),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3162 127),(R (R (R Z7255 u18 18) u82 82) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4456 u48 48),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1392,(R Z5222 u84 84),Z1392,Z1392⟩,⟨(R u106 Z2381 106),(R (R Z6170 u18 18) u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R (R Z3316 u96 96) u124 124),Z7684,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4688 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1519,(R (R Z5367 u86 86) u96 96),Z1519,Z1519⟩,⟨(R u49 Z2598 49),Z6579,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z925,(R (R Z4950 u86 86) u124 124),Z925,Z925⟩,⟨Z1905,(R Z5660 u96 96),Z1905,Z1905⟩,⟨(R u113 Z2958 113),(R (R Z7190 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z247,(R (R Z4246 u84 84) u124 124),Z247,Z247⟩,⟨Z1262,(R Z5118 u38 38),Z1262,Z1262⟩,⟨Z2191,(R Z5787 u36 36),Z2191,Z2191⟩,⟨Z3209,(R (R Z7271 u18 18) u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u106 (R u74 Z492 74) 106),(R Z4522 u96 96),(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨Z1409,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1409,Z1409⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6196 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3395,(R (R Z7725 u108 108) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R Z696 u10 10),(R Z4742 u38 38),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5388 u38 38) u86 86) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2670 u36 36),(R (R Z6683 u108 108) u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4036 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z990,(R (R Z5010 u96 96) u124 124),Z990,Z990⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5712 u36 36) u96 96),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R Z3013 u124 124),(R (R (R Z7220 u18 18) u82 82) u104 104),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4294 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1309 u10 10) u18 18),(R Z5149 u36 36),(R (R Z1309 u10 10) u18 18),(R (R Z1309 u10 10) u18 18)⟩,⟨Z2252,(R (R Z5813 u38 38) u48 48),Z2252,Z2252⟩,⟨(R u63 Z3238 63),(R (R (R Z7290 u18 18) u82 82) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4570 u36 36),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1478,(R (R (R Z5283 u38 38) u84 84) u124 124),Z1478,Z1478⟩,⟨(R u49 Z2515 49),(R (R Z6220 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3467,(R (R Z7846 u108 108) u118 118),Z3467,Z3467⟩⟩,⟨⟨Z721,(R (R Z4795 u48 48) u86 86),Z721,Z721⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5469 u36 36) u48 48),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2744 113),(R (R Z6761 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3726⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4098,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1075,Z5031,Z1075,Z1075⟩,⟨(R Z2025 u104 104),(R (R Z5739 u48 48) u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3091,(R (R Z7239 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z343 79),Z4370,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1343,Z5178,Z1343,Z1343⟩,⟨Z2342,(R Z5853 u48 48),Z2342,Z2342⟩,⟨(R u127 Z3258 127),Z7639,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z585,(R (R Z4606 u38 38) u48 48),Z585,Z585⟩,⟨Z1503,(R (R Z5330 u36 36) u86 86),Z1503,Z1503⟩,⟨(R u113 Z2538 113),Z6428,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3566⟩,⟨⟨(R u79 Z748 79),(R (R Z4872 u38 38) u48 48),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1789 u36 36),(R Z5553 u38 38),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2815 63),(R (R Z6906 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z791 79),(R (R Z4928 u38 38) u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1868 u108 108),(R (R Z5613 u36 36) u48 48),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2912,(R (R Z7175 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z201 1),Z4178,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5082 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2167 106),(R Z5774 u36 36),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3166 127),(R (R Z7259 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4474 u36 36),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1396,(R (R Z5226 u38 38) u84 84),Z1396,Z1396⟩,⟨(R u106 Z2385 106),(R (R Z6176 u18 18) u82 82),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3324,Z7693,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z647 79),Z4698,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1536,(R (R Z5372 u86 86) u96 96),Z1536,Z1536⟩,⟨(R u113 Z2623 113),Z6600,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,(R Z4970 u38 38),Z943,Z943⟩,⟨Z1912,(R Z5669 u36 36),Z1912,Z1912⟩,⟨Z2969,(R (R Z7194 u18 18) u82 82),Z2969,Z2969⟩⟩,⟨⟨Z261,(R Z4258 u86 86),Z261,Z261⟩,⟨Z1268,(R Z5134 u48 48),Z1268,Z1268⟩,⟨Z2210,(R (R Z5792 u38 38) u48 48),Z2210,Z2210⟩,⟨Z3216,(R (R (R Z7275 u18 18) u82 82) u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u106 (R u74 Z498 74) 106),(R (R Z4538 u48 48) u96 96),(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,⟨Z1413,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6202 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3433,(R Z7730 u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u74 Z704 74),(R Z4757 u96 96),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1629,(R Z5405 u86 86),Z1629,Z1629⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6703 u118 118),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4066,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,(R (R Z5017 u36 36) u48 48),Z1025,Z1025⟩,⟨(R Z1975 u118 118),(R (R Z5716 u36 36) u96 96),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u63 Z3025 63),(R (R Z7227 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4310 u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1315,(R (R Z5155 u36 36) u124 124),Z1315,Z1315⟩,⟨(R (R (R Z2268 u36 36) u42 42) u48 48),Z5823,(R (R (R Z2268 u36 36) u42 42) u48 48),(R (R (R Z2268 u36 36) u42 42) u48 48)⟩,⟨(R u63 Z3244 63),Z7335,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4577 u36 36),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1482,(R (R Z5299 u48 48) u84 84),Z1482,Z1482⟩,⟨(R u113 Z2526 113),(R (R (R Z6226 u18 18) u82 82) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3512⟩,⟨⟨(R u15 Z729 15),(R (R Z4849 u36 36) u96 96),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5530 u124 124),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2757,Z6819,Z2757,Z2757⟩,Z3739⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4116 u124 124),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1096,(R Z5051 u48 48),Z1096,Z1096⟩,⟨Z2040,(R (R Z5749 u48 48) u96 96),Z2040,Z2040⟩,⟨Z3096,(R (R (R Z7243 u18 18) u82 82) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z360,(R Z4388 u38 38),Z360,Z360⟩,⟨Z1370,(R (R Z5194 u84 84) u86 86),Z1370,Z1370⟩,⟨Z2347,(R Z5857 u48 48),Z2347,Z2347⟩,⟨(R u127 Z3262 127),(R Z7645 u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z590,(R Z4612 u38 38),Z590,Z590⟩,⟨Z1507,(R Z5339 u86 86),Z1507,Z1507⟩,⟨(R u49 Z2542 49),Z6472,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3575⟩,⟨⟨(R u79 Z752 79),(R Z4898 u48 48),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1799,(R Z5562 u48 48),Z1799,Z1799⟩,⟨(R u127 Z2837 127),(R (R (R Z6910 u18 18) u82 82) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4936 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1885,(R Z5628 u48 48),Z1885,Z1885⟩,⟨(R u113 Z2940 113),(R (R Z7179 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4202 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1235,(R Z5087 u86 86),Z1235,Z1235⟩,⟨(R u106 (R u74 Z2171 74) 106),(R (R Z5779 u36 36) u48 48),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z3192,(R (R (R Z7263 u18 18) u82 82) u118 118),Z3192,Z3192⟩⟩,⟨⟨(R u65 Z447 65),Z4494,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,(R (R Z5237 u36 36) u84 84),Z1401,Z1401⟩,⟨Z2389,(R (R Z6188 u18 18) u82 82),Z2389,Z2389⟩,⟨Z3352,(R Z7710 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4714 u48 48) u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1549 u96 96),(R (R (R Z5378 u36 36) u48 48) u86 86),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2634 113),(R Z6655 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3990,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z964 u84 84),(R Z4981 u36 36),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1919,(R Z5683 u48 48),Z1919,Z1919⟩,⟨(R Z2989 u42 42),(R (R Z7199 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4270 u86 86) u96 96),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1285,(R (R Z5138 u36 36) u96 96),Z1285,Z1285⟩,⟨Z2229,(R Z5804 u38 38),Z2229,Z2229⟩,⟨(R Z3225 u118 118),(R (R Z7280 u18 18) u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u74 Z502 74),(R (R Z4546 u96 96) u124 124),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z5272 u36 36) u84 84),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R (R Z6207 u18 18) u82 82) u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3452,(R (R Z7824 u104 104) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u74 Z709 74),(R (R Z4768 u84 84) u86 86),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5413 u48 48) u86 86) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R Z6752 u18 18) u82 82),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4074,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1063,(R Z5021 u38 38),Z1063,Z1063⟩,⟨Z1980,(R (R (R Z5721 u38 38) u48 48) u96 96),Z1980,Z1980⟩,⟨(R u127 Z3061 127),(R (R (R Z7231 u18 18) u82 82) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4328 u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1321,(R Z5160 u38 38),Z1321,Z1321⟩,⟨Z2318,Z5827,Z2318,Z2318⟩,⟨(R u127 Z3250 127),Z7423,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4588 u36 36),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1494,(R (R (R Z5308 u48 48) u84 84) u124 124),Z1494,Z1494⟩,⟨(R u113 Z2530 113),(R (R Z6231 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3536⟩,⟨⟨(R u15 Z737 15),(R (R Z4859 u36 36) u38 38),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u106 Z1753 106),(R (R Z5538 u48 48) u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2775,(R Z6832 u104 104),Z2775,Z2775⟩,Z3756⟩⟩,⟨⟨⟨Z178,Z4138,Z178,Z178⟩,⟨Z1129,(R (R Z5057 u84 84) u86 86),Z1129,Z1129⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R Z5753 u36 36) u38 38),(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨(R u63 Z3126 63),(R (R Z7247 u18 18) u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4426 u96 96),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1377,(R (R (R Z5199 u38 38) u84 84) u86 86),Z1377,Z1377⟩,⟨(R (R Z2372 u38 38) u48 48),(R (R Z5871 u48 48) u124 124),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u63 Z3266 63),(R (R Z7668 u104 104) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z599,(R Z4620 u38 38),Z599,Z599⟩,⟨Z1511,(R (R Z5350 u86 86) u124 124),Z1511,Z1511⟩,⟨(R u49 Z2547 49),Z6530,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3591⟩,⟨⟨(R u79 Z757 79),(R Z4905 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1812,(R Z5577 u48 48),Z1812,Z1812⟩,⟨(R u127 Z2847 127),(R (R Z6916 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3832,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z763 15),(R Z4919 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1847,(R Z5584 u124 124),Z1847,Z1847⟩,⟨Z2871,Z6974,Z2871,Z2871⟩⟩,⟨⟨Z189,(R Z4154 u38 38),Z189,Z189⟩,⟨(R u88 Z1159 88),(R (R Z5071 u84 84) u124 124),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2110 106),(R (R (R Z5759 u36 36) u38 38) u124 124),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3152 127),(R (R (R Z7252 u18 18) u82 82) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z390,(R Z4436 u38 38),Z390,Z390⟩,⟨Z1388,(R (R Z5207 u84 84) u86 86),Z1388,Z1388⟩,⟨Z2378,(R (R Z6035 u18 18) u82 82),Z2378,Z2378⟩,⟨(R u127 Z3292 127),(R Z7678 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4676,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1516,(R Z5362 u86 86),Z1516,Z1516⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6552 u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R Z4947 u86 86),Z917,Z917⟩,⟨Z1899,(R (R Z5653 u36 36) u96 96),Z1899,Z1899⟩,⟨(R u113 Z2953 113),(R (R Z7185 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4218 u38 38) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1259,(R Z5111 u48 48),Z1259,Z1259⟩,⟨(R u106 (R u74 Z2182 74) 106),(R (R (R Z5784 u36 36) u48 48) u124 124),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨Z3199,(R (R Z7268 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4516 u36 36) u96 96),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1406,(R (R Z5248 u36 36) u84 84),Z1406,Z1406⟩,⟨Z2394,(R (R Z6193 u18 18) u82 82),Z2394,Z2394⟩,⟨Z3380,(R Z7717 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R Z692 u10 10),Z4733,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5385 u38 38) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2658,(R Z6668 u118 118),Z2658,Z2658⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4014 u38 38),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z978,(R (R Z5003 u38 38) u96 96),Z978,Z978⟩,⟨Z1957,(R Z5707 u124 124),Z1957,Z1957⟩,⟨Z3009,(R (R Z7217 u18 18) u82 82),Z3009,Z3009⟩⟩,⟨⟨Z286,(R Z4282 u86 86),Z286,Z286⟩,⟨Z1292,(R (R Z5146 u96 96) u124 124),Z1292,Z1292⟩,⟨(R Z2238 u108 108),(R (R Z5809 u38 38) u124 124),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3233 63),(R (R (R Z7286 u18 18) u82 82) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z512,(R (R Z4556 u36 36) u38 38),Z512,Z512⟩,⟨Z1452,(R (R Z5279 u38 38) u84 84),Z1452,Z1452⟩,⟨(R u49 Z2510 49),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3463,(R (R Z7830 u104 104) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u74 Z715 74),(R (R Z4788 u86 86) u96 96),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5419,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2738 113),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3719⟩⟩,⟨⟨⟨Z153,(R Z4086 u38 38),Z153,Z153⟩,⟨(R Z1071 u86 86),(R (R Z5027 u38 38) u124 124),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2016,(R Z5727 u96 96),Z2016,Z2016⟩,⟨Z3085,(R (R (R Z7236 u18 18) u82 82) u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z335 79),(R Z4356 u48 48),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u74 Z1333 74),Z5166,(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨Z2338,(R Z5832 u48 48),Z2338,Z2338⟩,⟨(R u127 Z3255 127),(R Z7439 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z565,(R Z4602 u38 38),Z565,Z565⟩,⟨Z1500,(R (R Z5323 u48 48) u86 86),Z1500,Z1500⟩,⟨(R u113 Z2535 113),Z6302,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3553⟩,⟨⟨(R u79 Z745 79),(R Z4867 u36 36),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1786 u36 36),(R (R Z5547 u36 36) u48 48),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2806,(R (R Z6901 u18 18) u82 82),Z2806,Z2806⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3848,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),(R Z4924 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5604 u48 48) u96 96),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u88 Z2892 88),(R Z6985 u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z193 u84 84),Z4170,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u88 Z1218 88),(R (R Z5078 u36 36) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2116 106),(R (R Z5764 u36 36) u48 48),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3163 127),(R (R Z7256 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4466,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1393,(R Z5223 u84 84),Z1393,Z1393⟩,⟨Z2382,(R (R Z6172 u18 18) u82 82),Z2382,Z2382⟩,⟨Z3317,(R Z7685 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z634 15),Z4692,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1520,(R (R (R Z5369 u48 48) u86 86) u96 96),Z1520,Z1520⟩,⟨(R u49 Z2610 49),Z6587,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3619⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨Z926,(R Z4951 u86 86),Z926,Z926⟩,⟨Z1906,(R (R Z5661 u96 96) u124 124),Z1906,Z1906⟩,⟨Z2961,(R (R Z7191 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨Z249,(R (R Z4248 u84 84) u124 124),Z249,Z249⟩,⟨Z1264,(R Z5127 u96 96),Z1264,Z1264⟩,⟨Z2192,(R (R Z5788 u36 36) u124 124),Z2192,Z2192⟩,⟨Z3210,(R (R (R Z7272 u18 18) u82 82) u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u106 (R u74 Z495 74) 106),(R Z4524 u96 96),(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,⟨Z1410,(R (R (R Z5259 u38 38) u84 84) u96 96),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6198 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3397,(R Z7726 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R Z697 u10 10),(R Z4747 u48 48),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5389 u38 38) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2671 u36 36),(R (R Z6684 u108 108) u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4056 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z5011 u96 96),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R Z1972 u104 104),(R (R (R Z5713 u36 36) u48 48) u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3018,(R (R (R Z7222 u18 18) u82 82) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z295,(R (R Z4298 u48 48) u86 86),Z295,Z295⟩,⟨(R Z1310 u18 18),(R Z5152 u36 36),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R Z5814 u38 38) u124 124),(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩,⟨(R u63 Z3239 63),(R (R Z7291 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4572 u36 36),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1479,(R (R Z5284 u38 38) u84 84),Z1479,Z1479⟩,⟨(R u49 Z2518 49),(R (R Z6222 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3498,(R (R Z7848 u108 108) u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z726 15),(R Z4798 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5470 u36 36),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2745 113),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3727⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4100,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1084,(R Z5032 u48 48),Z1084,Z1084⟩,⟨(R Z2027 u104 104),(R (R Z5741 u96 96) u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3093,(R (R Z7240 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z344 79),(R Z4378 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1364,(R Z5189 u48 48),Z1364,Z1364⟩,⟨Z2343,Z5854,Z2343,Z2343⟩,⟨(R u127 Z3259 127),Z7640,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z586 u10 10),(R (R Z4607 u38 38) u48 48),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1504,(R (R Z5331 u38 38) u86 86),Z1504,Z1504⟩,⟨(R u113 Z2539 113),Z6448,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3568⟩,⟨⟨(R u79 Z749 79),(R (R Z4874 u38 38) u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1796,(R (R Z5555 u38 38) u48 48),Z1796,Z1796⟩,⟨(R u63 Z2820 63),(R (R Z6907 u18 18) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z793 79),(R (R Z4933 u48 48) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5615 u36 36) u124 124),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u49 Z2920 49),(R (R Z7176 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4184 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5084 u48 48) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 Z2168 106),(R (R Z5775 u36 36) u48 48),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3175,(R (R (R Z7260 u18 18) u82 82) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4476 u36 36),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1398,(R (R Z5231 u48 48) u84 84),Z1398,Z1398⟩,⟨(R u106 Z2386 106),(R (R Z6182 u18 18) u82 82),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3325,(R Z7700 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z648 79),Z4706,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1545,(R (R (R Z5373 u36 36) u38 38) u86 86),Z1545,Z1545⟩,⟨(R u113 Z2624 113),(R Z6612 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3978,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z960,(R Z4975 u48 48),Z960,Z960⟩,⟨Z1913,(R Z5671 u36 36),Z1913,Z1913⟩,⟨Z2978,(R (R (R Z7195 u18 18) u82 82) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R Z269 u38 38),(R Z4260 u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1273,Z5135,Z1273,Z1273⟩,⟨Z2212,(R (R Z5794 u38 38) u124 124),Z2212,Z2212⟩,⟨Z3219,(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),Z3219,Z3219⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4540 u48 48) u96 96),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1414,(R (R Z5267 u84 84) u96 96),Z1414,Z1414⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6203 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3434,Z7731,Z3434,Z3434⟩⟩,⟨⟨Z705,(R Z4758 u36 36),Z705,Z705⟩,⟨(R Z1630 u24 24),(R (R Z5408 u48 48) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2696 u84 84),(R (R Z6714 u18 18) u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4068,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1046,(R Z5018 u36 36),Z1046,Z1046⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5717 u38 38) u96 96),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u63 Z3037 63),(R (R Z7228 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z299 u86 86),Z4314,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u74 Z1317 74),(R Z5156 u36 36),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2295,(R Z5824 u48 48),Z2295,Z2295⟩,⟨(R u63 Z3247 63),Z7340,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4579 u36 36),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1483,(R (R Z5301 u84 84) u124 124),Z1483,Z1483⟩,⟨(R u113 Z2527 113),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3517⟩,⟨⟨(R u15 Z730 15),(R (R Z4850 u38 38) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u106 Z1749 106),Z5531,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2766,(R Z6822 u104 104),Z2766,Z2766⟩,Z3741⟩⟩,⟨⟨⟨Z172,(R Z4122 u84 84),Z172,Z172⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z5052 u48 48) u124 124),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R Z5750 u96 96) u124 124),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨Z3097,(R (R Z7244 u18 18) u82 82),Z3097,Z3097⟩⟩,⟨⟨Z366,(R Z4406 u48 48),Z366,Z366⟩,⟨Z1371,(R (R Z5195 u84 84) u86 86),Z1371,Z1371⟩,⟨Z2348,(R Z5859 u48 48),Z2348,Z2348⟩,⟨(R u127 Z3263 127),Z7649,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z591 u10 10),(R (R Z4614 u38 38) u124 124),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1508,(R (R Z5341 u86 86) u96 96),Z1508,Z1508⟩,⟨(R u49 Z2543 49),(R Z6488 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3577⟩,⟨⟨(R u79 Z753 79),(R (R Z4899 u48 48) u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1800,(R Z5564 u124 124),Z1800,Z1800⟩,⟨(R u127 Z2840 127),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4938 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1892 u38 38),Z5638,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2943 113),(R (R Z7180 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4210 u84 84) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1236,Z5103,Z1236,Z1236⟩,⟨(R u106 (R u74 Z2172 74) 106),(R Z5780 u36 36),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨Z3194,(R (R Z7264 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z449 65),(R Z4498 u48 48),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1402,(R (R Z5238 u38 38) u84 84),Z1402,Z1402⟩,⟨Z2390,(R (R Z6189 u18 18) u82 82),Z2390,Z2390⟩,⟨Z3357,(R (R Z7713 u104 104) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4716 u48 48) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5379 u36 36) u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2635 113),(R Z6656 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4002,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z965 u84 84),(R Z4982 u38 38),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1920,Z5693,Z1920,Z1920⟩,⟨(R Z2990 u42 42),(R (R (R Z7200 u18 18) u82 82) u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4272 u86 86) u96 96),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1286,(R (R Z5139 u38 38) u96 96),Z1286,Z1286⟩,⟨Z2230,(R (R Z5805 u38 38) u124 124),Z2230,Z2230⟩,⟨(R Z3227 u118 118),(R (R (R Z7281 u18 18) u82 82) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u106 (R u74 Z503 74) 106),(R (R Z4548 u96 96) u124 124),(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R (R Z5273 u36 36) u48 48) u84 84),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R Z2503 u108 108),(R (R (R Z6208 u18 18) u82 82) u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3456,(R (R Z7826 u104 104) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u74 Z710 74),(R (R Z4773 u84 84) u96 96),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5414 u48 48) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,(R (R Z6753 u18 18) u82 82),Z2700,Z2700⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4078 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1064,(R Z5023 u38 38),Z1064,Z1064⟩,⟨Z2001,(R (R Z5722 u38 38) u96 96),Z2001,Z2001⟩,⟨(R u127 Z3062 127),(R (R Z7232 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4334 u38 38),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u74 Z1324 74),(R (R Z5161 u38 38) u48 48),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2319,(R Z5828 u48 48),Z2319,Z2319⟩,⟨(R u127 Z3251 127),Z7426,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4590 u38 38),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1495,(R (R Z5309 u48 48) u84 84),Z1495,Z1495⟩,⟨(R u113 Z2531 113),(R (R Z6232 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3538⟩,⟨⟨(R u15 Z741 15),(R Z4863 u36 36),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 Z1755 106),(R (R Z5540 u96 96) u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2776 u38 38),(R Z6837 u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3763⟩⟩,⟨⟨⟨Z180,Z4142,Z180,Z180⟩,⟨(R Z1153 u24 24),(R Z5061 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2083,(R (R Z5755 u36 36) u38 38),Z2083,Z2083⟩,⟨(R u63 Z3127 63),(R (R Z7248 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4428 u96 96),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1381,(R (R Z5200 u84 84) u86 86),Z1381,Z1381⟩,⟨(R (R (R Z2374 u38 38) u42 42) u48 48),(R (R Z5962 u18 18) u82 82),(R (R (R Z2374 u38 38) u42 42) u48 48),(R (R (R Z2374 u38 38) u42 42) u48 48)⟩,⟨(R u63 Z3268 63),(R Z7670 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u74 Z602 74),Z4626,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1512,(R (R Z5352 u86 86) u96 96),Z1512,Z1512⟩,⟨(R u49 Z2549 49),Z6540,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3594⟩,⟨⟨Z758,(R Z4910 u96 96),Z758,Z758⟩,⟨Z1813,(R Z5579 u124 124),Z1813,Z1813⟩,⟨(R u127 Z2849 127),Z6920,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34486 ok34486)
