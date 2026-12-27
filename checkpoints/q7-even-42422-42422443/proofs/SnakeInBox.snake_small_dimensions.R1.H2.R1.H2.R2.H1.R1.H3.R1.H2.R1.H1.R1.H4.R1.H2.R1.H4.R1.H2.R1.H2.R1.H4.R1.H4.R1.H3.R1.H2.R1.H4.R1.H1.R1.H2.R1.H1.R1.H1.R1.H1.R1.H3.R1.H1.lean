import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s34481 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277149) (lf 1098955282677628940) (lf 57349)) (node (lf 1826959) (lf 819738698689380376) (lf 1826959) (lf 1826959)) (node (lf 1459208065340948484) (lf 1008919578308886580) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 7584211051) (lf 122606955561002) (lf 7584211051) (lf 7584211051))) (node (node (lf 7379382255801213173892) (lf 1116999920173121560) (lf 765703203097755686) (lf 7379382255801213173892)) (node (lf 102816082649227) (lf 918820090991181852) (lf 102816082649227) (lf 102816082649227)) (node (lf 13758980237) (lf 15033401408) (lf 13758980237) (lf 13758980237)) (node (lf 16577650871) (lf 108858027065412) (lf 16577650871) (lf 16577650871))) (node (node (lf 44532435656717) (lf 981891933230809140) (lf 828760193340211250) (lf 44532435656717)) (node (lf 134702859460787) (lf 819754091852234792) (lf 134702859460787) (lf 134702859460787)) (node (lf 189121973370904) (lf 105012487421960) (lf 189121973370904) (lf 189121973370904)) (node (lf 8658067521) (lf 6980100184) (lf 8658067521) (lf 8658067521))) (node (node (lf 101165338640520) (lf 123159933640794) (lf 990895278289092668) (lf 101165338640520)) (node (lf 103916399648939) (lf 112155286831148) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 1099000914021089292) (lf 1990885) (lf 1990885)) (node (lf 3408175) (lf 1098955282677137420) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335435) (lf 3539313) (lf 909820588183601172) (lf 1335435)) (node (lf 1368227) (lf 900819991233216536) (lf 1368227) (lf 1368227)) (node (lf 118211393151111) (lf 100063880151094) (lf 118211393151111) (lf 118211393151111)) (node (lf 1657395039200723048) (lf 105015306387506) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13624270987) (lf 1080953531236483100) (lf 7748479278952925855782) (lf 13624270987)) (node (lf 11745452175) (lf 1008908581581832220) (lf 11745452175) (lf 11745452175)) (node (lf 8781650092016033906830) (lf 123159933681754) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153058410315284664) (lf 122610311200836) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570207763) (lf 102265520652346) (lf 7453376416366379712562) (lf 5570207763)) (node (lf 135802102669479) (lf 15032909864) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855771) (lf 909832137216704520) (lf 138003407855771) (lf 138003407855771)) (node (lf 3211529) (lf 6936606350433440595976) (lf 3211529) (lf 3211529))) (node (node (lf 14698373275) (lf 702640715028725776) (lf 945859281747066940) (lf 14698373275)) (node (lf 35738222026805) (lf 123158993141804) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047258181) (lf 111057050353684) (lf 7047258181) (lf 7047258181)) (node (lf 3506491) (lf 7748398199865981878284) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9396355205) (lf 3441021) (lf 990893079265738772) (lf 9396355205)) (node (lf 30239321546759) (lf 918844285347528728) (lf 30239321546759) (lf 30239321546759)) (node (lf 99739700883462732043010058) (lf 102262903406650) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846315731) (lf 105015709040696) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321394720907) (lf 136350381572136) (lf 801734196724121642) (lf 86321394720907)) (node (lf 11289668611578937106450) (lf 109961632776220) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 14698602707) (lf 123158993535052) (lf 14698602707) (lf 14698602707)) (node (lf 1130536563082215610) (lf 111063492853834) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 10182836929063844724740) (lf 131952334995520) (lf 846777891995222072) (lf 10182836929063844724740)) (node (lf 35737953558553) (lf 123159127375912) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709890977949) (lf 747674510333100044) (lf 123709890977949) (lf 123709890977949)) (node (lf 3293461) (lf 7453250292487068925960) (lf 3293461) (lf 3293461))) (node (node (lf 121508719763613) (lf 123154966511632) (lf 134148203872324) (lf 121508719763613)) (node (lf 33538661785629) (lf 1008905284254859310) (lf 33538661785629) (lf 33538661785629)) (node (lf 1108016365720617126) (lf 860280998456541222) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162439) (lf 828739302619283468) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7305658333200028598407) (lf 89619862355984) (lf 108857557303316) (lf 7305658333200028598407)) (node (lf 7046766631) (lf 123155503874072) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 136352864600128) (lf 1679437) (lf 1679437)) (node (lf 16712114357) (lf 103360468910140) (lf 16712114357) (lf 16712114357))) (node (node (lf 3154239499) (lf 15033720876) (lf 8117414162626811232298) (lf 3154239499)) (node (lf 3825639475) (lf 1117015863360159772) (lf 3825639475) (lf 3825639475)) (node (lf 47834326425623) (lf 981902374833176662) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105591) (lf 122610311200848) (lf 2105591) (lf 2105591))) (node (node (lf 7896026202252887867526) (lf 123158993854540) (lf 9002920936257845018680) (lf 7896026202252887867526)) (node (lf 94300641405253634983526424) (lf 819754091852234796) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1827023) (lf 909804096918732812) (lf 1827023) (lf 1827023)) (node (lf 3195173) (lf 846751503716155400) (lf 3195173) (lf 3195173))) (node (node (lf 516111) (lf 702645107706527768) (lf 516111) (lf 516111)) (node (lf 1564855) (lf 918833285130879028) (lf 1564855) (lf 1564855)) (node (lf 1925323) (lf 1004418176765280294) (lf 1925323) (lf 1925323)) (node (lf 3277139) (lf 945832893065232396) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 155659) (lf 3260771) (lf 990868890815528972) (lf 155659)) (node (lf 2214830097) (lf 918817891967926296) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 1008926175378751540) (lf 1630279) (lf 1630279)) (node (lf 7449731119) (lf 105014769614890) (lf 7449731119) (lf 7449731119))) (node (node (lf 900803498022609028) (lf 783715955829489692) (lf 7305712385186817523750) (lf 900803498022609028)) (node (lf 1053944578863022218) (lf 123155771654172) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535523139655) (lf 927853686846767180) (lf 44535523139655) (lf 44535523139655)) (node (lf 70926621122649) (lf 122609103093828) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10035389081661512712200) (lf 107214464319540) (lf 9002839868166017318962) (lf 10035389081661512712200)) (node (lf 134152768102578) (lf 123157382332456) (lf 134152768102578) (lf 134152768102578)) (node (lf 51133398278219) (lf 1004393985495842824) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018097) (lf 134155384815704) (lf 17249018097) (lf 17249018097))) (node (node (lf 1946378251) (lf 15033720956) (lf 891816086218522684) (lf 1946378251)) (node (lf 138001394393259) (lf 136347495432236) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990887) (lf 122606955347988) (lf 1990887) (lf 1990887)) (node (lf 3195187) (lf 6936723446222775697420) (lf 3195187) (lf 3195187)))) (node (node (node (lf 7158066364012550996100) (lf 3309941) (lf 97861098684436) (lf 7158066364012550996100)) (node (lf 3020234757) (lf 9150404799263056248856) (lf 3020234757) (lf 3020234757)) (node (lf 8486466154191170060422) (lf 123158725574710) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990771) (lf 1004413779524010034) (lf 1990771) (lf 1990771))) (node (node (lf 7453250302387237781643) (lf 4496654376) (lf 9002857875967457067046) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 109961632284700) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418129) (lf 131956429357168) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056315) (lf 134153237332036) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 981886984287633466) (lf 1098976173398556722) (lf 14161207443)) (node (lf 135801968418967) (lf 112163608428584) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956933029675162) (lf 1004418174752014344) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178765) (lf 630578721601978376) (lf 3178765) (lf 3178765))) (node (node (lf 51129237020685) (lf 123154966315024) (lf 990895279094595644) (lf 51129237020685)) (node (lf 33539064504365) (lf 113258019799084) (lf 33539064504365) (lf 33539064504365)) (node (lf 827461) (lf 14965932052) (lf 827461) (lf 827461)) (node (lf 3408193) (lf 6789203536828359393292) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 891816085010481172) (lf 4764803079)) (node (lf 10847144907794660253702) (lf 1117002668952191000) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 120410416455883) (lf 1008919578711539770) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727597867109) (lf 1004413779926663224) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 112709673787525) (lf 95662008287276) (lf 6936804527508742930474) (lf 112709673787525)) (node (lf 11289920815357227327506) (lf 1008918477186629660) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 14698569875) (lf 9150548944137946316878) (lf 14698569875) (lf 14698569875)) (node (lf 114852675792889672658288700) (lf 122609103208522) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691192343) (lf 8322048064) (lf 101160439021624) (lf 3691192343)) (node (lf 66524279136281) (lf 1117012562409111592) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101305037) (lf 1004396184787566604) (lf 15101305037) (lf 15101305037)) (node (lf 3490073) (lf 7748434226463977652232) (lf 3490073) (lf 3490073))) (node (node (lf 990895282853224602) (lf 963880281084444688) (lf 134148204068932) (lf 990895282853224602)) (node (lf 103916399665309) (lf 109962840735790) (lf 103916399665309) (lf 103916399665309)) (node (lf 13282196226605860044900) (lf 860288695038050342) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293515) (lf 9002839847275296391180) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740061023700435124228) (lf 107212584583192) (lf 6979977236) (lf 9740061023700435124228)) (node (lf 3825541129) (lf 810733698323644444) (lf 3825541129) (lf 3825541129)) (node (lf 51132458688581) (lf 1117004865827602496) (lf 51132458688581) (lf 51132458688581)) (node (lf 8121147507) (lf 1004413780195098684) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731956871) (lf 95668450885678) (lf 93464394498090) (lf 9731956871)) (node (lf 33538661834773) (lf 98959536521256) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038939215052822) (lf 1117010363654537302) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056439) (lf 134148203995216) (lf 2056439) (lf 2056439))) (node (node (lf 31337759285257) (lf 963883580894396494) (lf 1098979471933440056) (lf 31337759285257)) (node (lf 136901614297241) (lf 123157382332460) (lf 136901614297241) (lf 136901614297241)) (node (lf 1153045214564941984) (lf 945860934504169484) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326245) (lf 74772696924168) (lf 3326245) (lf 3326245))) (node (node (lf 1319063) (lf 1008892088638734360) (lf 1319063) (lf 1319063)) (node (lf 96718788228421268288241696) (lf 123157382430772) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250187) (lf 1004423674323501094) (lf 16846250187) (lf 16846250187)) (node (lf 3539287) (lf 1098955282677530636) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 846767993437601812) (lf 1204357)) (node (lf 4362346513) (lf 83571205570584) (lf 4362346513) (lf 4362346513)) (node (lf 12027736546106338197510) (lf 123157382922292) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194287) (lf 105014769811498) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885804043) (lf 89620667170844) (lf 828753595465138214) (lf 2885804043)) (node (lf 33538124898317) (lf 6715425576528734748700) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929465358) (lf 1117004871196672076) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66527500640313) (lf 14965932100) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731940489) (lf 963877534855512118) (lf 846774593460338738) (lf 9731940489)) (node (lf 31339772796967) (lf 109963377033256) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439179) (lf 1004403881100640264) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162371) (lf 1099000919389798492) (lf 3162371) (lf 3162371))) (node (node (lf 10537361555) (lf 684626312492679184) (lf 909830484728037436) (lf 10537361555)) (node (lf 138001260109979) (lf 117661166649388) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925315) (lf 122607894986772) (lf 1925315) (lf 1925315)) (node (lf 3473719) (lf 7748380185467472363532) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 97863514603540) (lf 4630585349)) (node (lf 1315079681447624708) (lf 837753101896597528) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 13490503816) (lf 1008919578443104310) (lf 13490503816) (lf 13490503816)) (node (lf 8255332403) (lf 122607492595762) (lf 8255332403) (lf 8255332403))) (node (node (lf 42333143932939) (lf 107214597963816) (lf 91266444984358) (lf 42333143932939)) (node (lf 16107552912) (lf 1080949679992602652) (lf 16107552912) (lf 16107552912)) (node (lf 1513271052884099088) (lf 8043708269816829296716) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8389615675) (lf 108858027147334) (lf 8389615675) (lf 8389615675))) (node (node (lf 945853788618670227) (lf 13423370304) (lf 1098976173398753330) (lf 945853788618670227)) (node (lf 9076653869361651826838) (lf 15034023976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605901) (lf 74773770788872) (lf 68725718605901) (lf 68725718605901)) (node (lf 3375377) (lf 6272640657369000624136) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663781805736280076) (lf 123154966347792) (lf 111056043720772) (lf 85837127663781805736280076)) (node (lf 68723570860077) (lf 131956428636204) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047274535) (lf 14965997588) (lf 7047274535) (lf 7047274535)) (node (lf 3522881) (lf 801717704855011340) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134560903) (lf 878287698908119056) (lf 103359999082516) (lf 10134560903)) (node (lf 127005338427527) (lf 7896134288639582126104) (lf 127005338427527) (lf 127005338427527)) (node (lf 129207314800843) (lf 1117015865373425722) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724918087124272316468) (lf 105015709204536) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 7526974222789667537028) (lf 102265520603180) (lf 828755795830571050) (lf 7526974222789667537028)) (node (lf 102816619585683) (lf 7896134290838605381660) (lf 102816619585683) (lf 102816619585683)) (node (lf 1802450) (lf 9150566958536455831630) (lf 1802450) (lf 1802450)) (node (lf 1056891) (lf 122609103339594) (lf 1056891) (lf 1056891))) (node (node (lf 10268893319) (lf 117661167542358) (lf 101162049634360) (lf 10268893319)) (node (lf 31339638497305) (lf 1117024657037197352) (lf 31339638497305) (lf 31339638497305)) (node (lf 1008927827197264028) (lf 1004403881369075724) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3490077) (lf 828737104132898824) (lf 3490077) (lf 3490077))) (node (node (lf 270363) (lf 109960827469840) (lf 111057654382666) (lf 270363)) (node (lf 103916332548252) (lf 900819993112264756) (lf 103916332548252) (lf 103916332548252)) (node (lf 13282196226605860044840) (lf 105014501081126) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3457359) (lf 846753701128798220) (lf 3457359) (lf 3457359)))) (node (node (node (lf 84122371432583) (lf 109964250251288) (lf 1098999263142838292) (lf 84122371432583)) (node (lf 10920940896786378440712) (lf 918820090991149084) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 44535388872717) (lf 123159127375936) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130803) (lf 990895278490615868) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706443) (lf 123156980588590) (lf 909820590197129258) (lf 13892706443)) (node (lf 4094107701) (lf 112155286667304) (lf 4094107701) (lf 4094107701)) (node (lf 135804116066455) (lf 105012756471820) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023663) (lf 115455701016658) (lf 2023663) (lf 2023663))) (node (node (lf 84626873552489231146975240) (lf 981902377450422358) (lf 1098979471933505592) (lf 84626873552489231146975240)) (node (lf 1116994424628740248) (lf 100059853537324) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 942181) (lf 122604942458892) (lf 942181) (lf 942181)) (node (lf 3457321) (lf 990866691792273416) (lf 3457321) (lf 3457321))) (node (node (lf 1269911) (lf 83567179005976) (lf 1269911) (lf 1269911)) (node (lf 565315) (lf 927851486481334324) (lf 565315) (lf 565315)) (node (lf 16175112397) (lf 1098983323579875366) (lf 16175112397) (lf 16175112397)) (node (lf 3277145) (lf 7748542315054057996300) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1098969576328445972) (lf 1204359)) (node (lf 10805780625) (lf 7527082313574408159256) (lf 10805780625) (lf 10805780625)) (node (lf 127007486189767) (lf 109963377115190) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911023) (lf 860288695843356722) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 963877533110681628) (lf 828753597881057318) (lf 10403029131)) (node (lf 11142112669538808283150) (lf 1008905283046899740) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1071978770998051014) (lf 123159128375374) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136905775554745) (lf 12818513988) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1204243) (lf 1080971125167358006) (lf 945853783786160178) (lf 1204243)) (node (lf 101717107957927) (lf 963872580610506792) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 74773166587912) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293443) (lf 630578715964833800) (lf 3293443) (lf 3293443))) (node (node (lf 12550627475) (lf 702640709660016656) (lf 103359999246396) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 136352864600108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1597603) (lf 6375899156) (lf 1597603) (lf 1597603)) (node (lf 3359035) (lf 6936741460621285212172) (lf 3359035) (lf 3359035)))) (node (node (node (lf 172037) (lf 3219847) (lf 891813885987192852) (lf 172037)) (node (lf 1315106070263595012) (lf 123155503382552) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1663051) (lf 109963645550650) (lf 1663051) (lf 1663051)) (node (lf 16443662547) (lf 122607492726834) (lf 16443662547) (lf 16443662547))) (node (node (lf 42334217805837) (lf 13423370280) (lf 91266445148198) (lf 42334217805837)) (node (lf 1466419) (lf 927851484870721564) (lf 1466419) (lf 1466419)) (node (lf 12470512453668972421186) (lf 963882478765523020) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315707) (lf 1004423676470984774) (lf 16846315707) (lf 16846315707))) (node (node (lf 29139004497941) (lf 119857706909760) (lf 846777890384609336) (lf 29139004497941)) (node (lf 31339772813353) (lf 927853678659469352) (lf 31339772813353) (lf 31339772813353)) (node (lf 1567320846287716428) (lf 105012755857420) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3522833) (lf 747672310840082440) (lf 3522833) (lf 3522833))) (node (node (lf 121506572230797) (lf 9150395787665754980368) (lf 115454224498756) (lf 121506572230797)) (node (lf 68723839311925) (lf 131949717749804) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040911015) (lf 14966128660) (lf 16040911015) (lf 16040911015)) (node (lf 3227973) (lf 9002812825677532119052) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355835527) (lf 109964250185744) (lf 5369266196) (lf 13355835527)) (node (lf 1035927981061849222) (lf 1008923974476415000) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8043708269824413548682) (lf 113263120072768) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905641320629) (lf 1098983324787834936) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 918820095555379332) (lf 13423370284) (lf 7305757423382114566186) (lf 918820095555379332)) (node (lf 8929043885775664726162) (lf 8043744272225569259548) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1999068) (lf 123159127752782) (lf 1999068) (lf 1999068)) (node (lf 1007711) (lf 122609640030288) (lf 1007711) (lf 1007711))) (node (node (lf 14429642899) (lf 15034024131) (lf 909828285167910968) (lf 14429642899)) (node (lf 66524816023593) (lf 837765192095219756) (lf 66524816023593) (lf 66524816023593)) (node (lf 778319) (lf 76972189843468) (lf 778319) (lf 778319)) (node (lf 3440927) (lf 7305757404690416893960) (lf 3440927) (lf 3440927))) (node (node (lf 221199) (lf 1008923973939544080) (lf 134148203937872) (lf 221199)) (node (lf 516155) (lf 1008908583192444980) (lf 516155) (lf 516155)) (node (lf 8255266859) (lf 1004413778718703654) (lf 8255266859) (lf 8255266859)) (node (lf 3244369) (lf 846753702739410956) (lf 3244369) (lf 3244369)))) (node (node (node (lf 110510650499205) (lf 963859940656201752) (lf 6936741474914936373286) (lf 110510650499205)) (node (lf 10994736881380318609451) (lf 783712100156801052) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 12249052440094493458444) (lf 123159664312384) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16577880279) (lf 122608163815484) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187857) (lf 109964250480692) (lf 1098971775352111146) (lf 1187857)) (node (lf 7852236853) (lf 8321859624) (lf 7852236853) (lf 7852236853)) (node (lf 1108007568553853078) (lf 105015977697340) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445859000902036996286) (lf 1099000918718709842) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 101715631349897) (lf 1080981571400237142) (lf 909830483788464188) (lf 101715631349897)) (node (lf 1531963) (lf 1080966172666970156) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 76972794044428) (lf 942187) (lf 942187)) (node (lf 3375405) (lf 846753699786293260) (lf 3375405) (lf 3375405))) (node (node (lf 1237135) (lf 123155503185944) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 109963243388980) (lf 1630403) (lf 1630403)) (node (lf 16108044492) (lf 860288695306485802) (lf 16108044492) (lf 16108044492)) (node (lf 3440987) (lf 9002920912068589207564) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 945832894541742092) (lf 155653)) (node (lf 8191210140627507527822) (lf 837753097467297816) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11953940561512599404548) (lf 9150512901047276126260) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584211047) (lf 1004411579963850794) (lf 7584211047) (lf 7584211047))) (node (node (lf 900799099506311300) (lf 107212585271320) (lf 9002776811174164250662) (lf 900799099506311300)) (node (lf 837765199679471754) (lf 927827290380140572) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14832738445) (lf 1117024657037197376) (lf 14832738445) (lf 14832738445)) (node (lf 9150697582724241866934) (lf 122608834625604) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035172900632860393480) (lf 123157383241780) (lf 7748461271151486107698) (lf 10035172900632860393480)) (node (lf 134702859493557) (lf 837768490630152232) (lf 134702859493557) (lf 134702859493557)) (node (lf 1549304248486510616) (lf 74773166194696) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8658034801) (lf 14966128728) (lf 8658034801) (lf 8658034801))) (node (node (lf 828750302635278472) (lf 131956429316208) (lf 103361072889916) (lf 828750302635278472)) (node (lf 103916399648923) (lf 113254932676652) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876163) (lf 105014500835348) (lf 1876163) (lf 1876163)) (node (lf 3440943) (lf 6272640659568023879692) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597579) (lf 3178869) (lf 1098971775351734292) (lf 1597579)) (node (lf 1400995) (lf 7527091320773662916632) (lf 1400995) (lf 1400995)) (node (lf 8486466157489772093634) (lf 918844287360794678) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1657395039200723024) (lf 97862910771250) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 11476885643) (lf 1116999920441557020) (lf 846767995316830246) (lf 11476885643)) (node (lf 16040452267) (lf 8855274910680699322396) (lf 16040452267) (lf 16040452267)) (node (lf 62127843434573) (lf 1080983770759037018) (lf 62127843434573) (lf 62127843434573)) (node (lf 136905708437688) (lf 12818645060) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3422773267) (lf 107214866481210) (lf 891810589734125618) (lf 3422773267)) (node (lf 135802102669463) (lf 131948912050216) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407790235) (lf 105012487913480) (lf 138003407790235) (lf 138003407790235)) (node (lf 3260681) (lf 630578719991365640) (lf 3260681) (lf 3260681))) (node (node (lf 8043618171440365453450) (lf 79167790317584) (lf 945859282820808764) (lf 8043618171440365453450)) (node (lf 35738222026797) (lf 1080976068271767596) (lf 35738222026797) (lf 35738222026797)) (node (lf 860261) (lf 122609103093780) (lf 860261) (lf 860261)) (node (lf 3522875) (lf 765688908372852748) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3473789) (lf 101162049536020) (lf 1105927)) (node (lf 30239724199943) (lf 963880281621315608) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291179273090748661770) (lf 123158725607482) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846315699) (lf 101161445654584) (lf 16846315699) (lf 16846315699))) (node (node (lf 112709673787531) (lf 136352529055784) (lf 801734197529428010) (lf 112709673787531)) (node (lf 11289920815357227335731) (lf 7600977378459460927516) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 16309215443) (lf 8043744299713359953998) (lf 16309215443) (lf 16309215443)) (node (lf 68727329235005) (lf 111057050402890) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10182836931262867980292) (lf 131954482479168) (lf 9002857885863061717048) (lf 10182836931262867980292)) (node (lf 66524816023607) (lf 1117005965339246632) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832853197) (lf 1004393985764278284) (lf 14832853197) (lf 14832853197)) (node (lf 3326229) (lf 765686708812726280) (lf 3326229) (lf 3326229))) (node (node (lf 121508719730829) (lf 1116971880478670864) (lf 115454627168324) (lf 121508719730829)) (node (lf 68723570810925) (lf 9150395804158429397038) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129454243881) (lf 1004396186532397094) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260743) (lf 828739303156154380) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 107212048400400) (lf 1098987168514752532) (lf 1122313)) (node (lf 31338833174537) (lf 9150666008041444212760) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388921925) (lf 13422788672) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443547829) (lf 122608163520572) (lf 16443547829) (lf 16443547829))) (node (node (lf 3154239495) (lf 15033983020) (lf 846770195413827626) (lf 3154239495)) (node (lf 31339638579221) (lf 123155772309532) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215151174) (lf 1080987070233444438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105583) (lf 12818645072) (lf 2105583) (lf 2105583))) (node (node (lf 1253401) (lf 123158994116684) (lf 101160975990840) (lf 1253401)) (node (lf 94300641436780481642561560) (lf 837768490630152236) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 140752589668572) (lf 1004413776973873164) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227941) (lf 909801896486141960) (lf 3227941) (lf 3227941))) (node (node (lf 778255) (lf 702645109048705048) (lf 778255) (lf 778255)) (node (lf 1564847) (lf 927840484519837748) (lf 1564847) (lf 1564847)) (node (lf 1925291) (lf 105014501244966) (lf 1925291) (lf 1925291)) (node (lf 3359063) (lf 76971720081420) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 9518817189505810874372) (lf 3309923) (lf 765703198936973332) (lf 9518817189505810874372)) (node (lf 4362346525) (lf 123155503218712) (lf 4362346525) (lf 4362346525)) (node (lf 56630687948871) (lf 9150566944242804670516) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194347) (lf 93464864358442) (lf 16175194347) (lf 16175194347))) (node (node (lf 1138699) (lf 819744752848519196) (lf 7748434242956652068902) (lf 1138699)) (node (lf 8633913991695749628042) (lf 1080949679992438812) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 61028331806795) (lf 963882483865796684) (lf 61028331806795) (lf 61028331806795)) (node (lf 66528306077785) (lf 5369266239) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9731956877) (lf 107214598045750) (lf 846774591849726002) (lf 9731956877)) (node (lf 134153036538034) (lf 1116991671687872552) (lf 134153036538034) (lf 134153036538034)) (node (lf 104576584825608357357961242) (lf 860280996443275272) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018081) (lf 120953259155548) (lf 17249018081) (lf 17249018081))) (node (node (lf 3959660571) (lf 15033983100) (lf 891816087292264508) (lf 3959660571)) (node (lf 138001394393243) (lf 8322023468) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892547) (lf 105015306240020) (lf 1892547) (lf 1892547)) (node (lf 3227955) (lf 747674508521160716) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1089541) (lf 3342709) (lf 891810587452260372) (lf 1089541)) (node (lf 6778363945) (lf 837753097870065688) (lf 6778363945) (lf 6778363945)) (node (lf 8486466157489704943750) (lf 1117002670965456950) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255348851) (lf 105015306485810) (lf 8255348851) (lf 8255348851))) (node (node (lf 1155085) (lf 95668450738216) (lf 909818389160558630) (lf 1155085)) (node (lf 16174669969) (lf 918820090991345692) (lf 16174669969) (lf 16174669969)) (node (lf 1513271052884099148) (lf 136354475868280) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 8389615731) (lf 134148203995204) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013756563) (lf 123157785894970) (lf 945853785262669874) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 113263120072744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 122604674023432) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244301) (lf 846751500763037704) (lf 3244301) (lf 3244301))) (node (node (lf 51131384569877) (lf 1116971880478474256) (lf 9003002003250161090620) (lf 51131384569877)) (node (lf 33539064504349) (lf 123159664312364) (lf 33539064504349) (lf 33539064504349)) (node (lf 2007269) (lf 115455096930324) (lf 2007269) (lf 2007269)) (node (lf 3440961) (lf 6936777489418304241676) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 909830483788398612) (lf 2617368583)) (node (lf 10847144912192706764806) (lf 109961364340760) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 129206509478091) (lf 8043744288718243676218) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727597867061) (lf 101161445752888) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112710479126669) (lf 98966985670700) (lf 828755794488393770) (lf 112710479126669)) (node (lf 102816619602099) (lf 8855355975473992138780) (lf 102816619602099) (lf 102816619602099)) (node (lf 8929206034056095482002) (lf 963883578277150798) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 14020102025499227422780) (lf 1004423676739420234) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 5838675991) (lf 13087244352) (lf 945857082321043512) (lf 5838675991)) (node (lf 35737953542185) (lf 131956428636200) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101304989) (lf 860285394758287372) (lf 15101304989) (lf 15101304989)) (node (lf 3375389) (lf 9002812823478508863496) (lf 3375389) (lf 3375389))) (node (node (lf 8117414157133615939724) (lf 981894679593959440) (lf 1098987168514900038) (lf 8117414157133615939724)) (node (lf 12685099188) (lf 1008919577906233390) (lf 12685099188) (lf 12685099188)) (node (lf 108807751488355205487820840) (lf 1004403883113906214) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3342667) (lf 846753700323491852) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740061028098481635332) (lf 878300893584719896) (lf 134148203872276) (lf 9740061028098481635332)) (node (lf 7046897705) (lf 837755296490520604) (lf 7046897705) (lf 7046897705)) (node (lf 42336231399437) (lf 112158508154944) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 103360469008444) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745239183) (lf 107214061174830) (lf 7453376411968333201450) (lf 11745239183)) (node (lf 3557187605) (lf 100059182366760) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038389123694614) (lf 1117015867520909402) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056431) (lf 134155384815696) (lf 2056431) (lf 2056431))) (node (node (lf 48929945329673) (lf 963883583041880142) (lf 945857082723811384) (lf 48929945329673)) (node (lf 136901614280857) (lf 1116991671687872556) (lf 136901614280857) (lf 136901614280857)) (node (lf 140752589668512) (lf 1004418175020449804) (lf 140752589668512) (lf 140752589668512)) (node (lf 3162407) (lf 74773770665992) (lf 3162407) (lf 3162407))) (node (node (lf 1319055) (lf 83565836828696) (lf 1319055) (lf 1319055)) (node (lf 11806492703664705601568) (lf 1080962874132135988) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846250155) (lf 105014501376038) (lf 16846250155) (lf 16846250155)) (node (lf 3178841) (lf 7453376395475658784780) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 91264028819476) (lf 1335429)) (node (lf 10805813401) (lf 6715425574329711493144) (lf 10805813401) (lf 10805813401)) (node (lf 12027736550504384708614) (lf 9150666023434607001652) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943823) (lf 93465468461098) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033287691) (lf 107212853215260) (lf 828753596270444582) (lf 5033287691)) (node (lf 4094009357) (lf 6862999529118679597084) (lf 4094009357) (lf 4094009357)) (node (lf 131405532717255) (lf 112163608821836) (lf 131405532717255) (lf 131405532717255)) (node (lf 113643749955258445950943288) (lf 115461539381316) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805715085) (lf 981884785264377910) (lf 9002857882564526833714) (lf 10805715085)) (node (lf 65424767508519) (lf 1116992771199516712) (lf 65424767508519) (lf 65424767508519)) (node (lf 138003542139091) (lf 860290892048072712) (lf 138003542139091) (lf 138003542139091)) (node (lf 3187075) (lf 134153237332072) (lf 3187075) (lf 3187075))) (node (node (lf 10537361547) (lf 900803498021683216) (lf 8117477222917199183932) (lf 10537361547)) (node (lf 138001260044443) (lf 119860189937708) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925283) (lf 105015977410580) (lf 1925283) (lf 1925283)) (node (lf 3506487) (lf 747674509863337996) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1098976173398310932) (lf 1409392645)) (node (lf 1315106070263595048) (lf 109961363849240) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 13490503816) (lf 8043744286519220420662) (lf 13490503816) (lf 13490503816)) (node (lf 7718199347) (lf 1004423675128807474) (lf 7718199347) (lf 7718199347))) (node (node (lf 24740957921293) (lf 10939269160) (lf 1098969576328691750) (lf 24740957921293)) (node (lf 16107552912) (lf 1116978477548437532) (lf 16107552912) (lf 16107552912)) (node (lf 1513271052884082704) (lf 1008919579919499340) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 8255332443) (lf 122608834707526) (lf 8255332443) (lf 8255332443))) (node (node (lf 15944596496403) (lf 112163272884288) (lf 846777889579302968) (lf 15944596496403)) (node (lf 9076653868811560468630) (lf 131954818023464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398229021) (lf 122604674154504) (lf 51133398229021) (lf 51133398229021)) (node (lf 3440913) (lf 6789149491433807593480) (lf 3440913) (lf 3440913))) (node (node (lf 85837127663780156267462668) (lf 1080943082922672144) (lf 111056580591684) (lf 85837127663780156267462668)) (node (lf 68723570860061) (lf 136354475212844) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449927719) (lf 122610311200788) (lf 7449927719) (lf 7449927719)) (node (lf 3547567) (lf 7748434228663000907788) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 878301992559493136) (lf 990895278289027092) (lf 11208302727)) (node (lf 819750800901554310) (lf 8043708241229526974488) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410416439435) (lf 123157785575482) (lf 120410416439435) (lf 120410416439435)) (node (lf 13724936101522781798452) (lf 122607895248952) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 918813498284261508) (lf 102259078152236) (lf 828755796904312874) (lf 918813498284261508)) (node (lf 133603213631667) (lf 8043708243428550230044) (lf 133603213631667) (lf 133603213631667)) (node (lf 16376365266) (lf 981897976786665550) (lf 16376365266) (lf 16376365266)) (node (lf 1056879) (lf 1098989367538212938) (lf 1056879) (lf 1056879))) (node (node (lf 12282175639) (lf 119860190535770) (lf 1098979471933341752) (lf 12282175639)) (node (lf 66524279119913) (lf 136347764326440) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826911) (lf 860290892316508172) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 8117396129536604045320) (lf 3522845) (lf 3522845))) (node (node (lf 270351) (lf 8043708236831480463376) (lf 1098989367538090058) (lf 270351)) (node (lf 12685050012) (lf 9150404814656219037748) (lf 12685050012) (lf 12685050012)) (node (lf 13282196226605860028456) (lf 91265841004582) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3490127) (lf 7748479264659274694668) (lf 3490127) (lf 3490127)))) (node (node (node (lf 110510650499207) (lf 918823944382414872) (lf 134148204068884) (lf 110510650499207)) (node (lf 1400875) (lf 123155771621404) (lf 1400875) (lf 1400875)) (node (lf 51132727140365) (lf 1117005965339246656) (lf 51132727140365) (lf 51132727140365)) (node (lf 16712130791) (lf 1004423675799896124) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222791) (lf 123158389964846) (lf 9002920928561263624234) (lf 11745222791)) (node (lf 3825639445) (lf 113254932512808) (lf 3825639445) (lf 3825639445)) (node (lf 1108007568553951430) (lf 14965792788) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023647) (lf 122609640210514) (lf 2023647) (lf 2023647))) (node (node (lf 84628054252200188107210772) (lf 981902379597906006) (lf 990893080071340088) (lf 84628054252200188107210772)) (node (lf 1116994424628740248) (lf 918834384642424876) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 876647) (lf 990896930777956364) (lf 876647) (lf 876647)) (node (lf 3162411) (lf 747674506507747340) (lf 3162411) (lf 3162411))) (node (node (lf 1269903) (lf 109961363652632) (lf 1269903) (lf 1269903)) (node (lf 581699) (lf 963880283500363828) (lf 581699) (lf 581699)) (node (lf 131957100675276) (lf 1099000915765919782) (lf 131957100675276) (lf 131957100675276)) (node (lf 3293529) (lf 909804096448970764) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 801734195516096532) (lf 1335431)) (node (lf 15100813465) (lf 1008905282778464280) (lf 15100813465) (lf 15100813465)) (node (lf 127008023060679) (lf 981884780365217846) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040714415) (lf 1004403883919212594) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476770955) (lf 981874339434151964) (lf 9002839861568947552294) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 9150395794262824747036) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 999912930287337614) (lf 981902379933450326) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 141303956283577) (lf 6376063044) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1543675923) (lf 1116999922186387510) (lf 97862441009202) (lf 1543675923)) (node (lf 101717107957911) (lf 102262903357480) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139035) (lf 122604673859592) (lf 138003542139035) (lf 138003542139035)) (node (lf 3318163) (lf 6124949611188743929864) (lf 3318163) (lf 3318163))) (node (node (lf 14698111123) (lf 702640711002193936) (lf 990895278289190972) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 13422788652) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8929278100447367282850) (lf 14965833748) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 7305676342096147333132) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3375485) (lf 909828284765110292) (lf 4630683653)) (node (lf 1368103) (lf 1080947480969347096) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 123157785083962) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443662515) (lf 1098983324385181746) (lf 16443662515) (lf 16443662515))) (node (node (lf 81000833945388945089052676) (lf 113262784528424) (lf 1098969576328855590) (lf 81000833945388945089052676)) (node (lf 32439284441139) (lf 981894680399265820) (lf 32439284441139) (lf 32439284441139)) (node (lf 12470404365078690807826) (lf 1008926176989364300) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846250203) (lf 108864469794886) (lf 16846250203) (lf 16846250203))) (node (node (lf 83417800140907063963435012) (lf 119859854393408) (lf 7748479288848530505784) (lf 83417800140907063963435012)) (node (lf 31339772813337) (lf 963882476215304232) (lf 31339772813337) (lf 31339772813337)) (node (lf 1567303803656044572) (lf 76972189450252) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3178773) (lf 8117315064743311228936) (lf 3178773) (lf 3178773))) (node (node (lf 121508719730843) (lf 109960826978320) (lf 5906235460) (lf 121508719730843)) (node (lf 35738221912093) (lf 6715425586424339398702) (lf 35738221912093) (lf 35738221912093)) (node (lf 16577781959) (lf 134153237331988) (lf 16577781959) (lf 16577781959)) (node (lf 3260741) (lf 6936804511016068513804) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208417415) (lf 963877532305375248) (lf 5906137108) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 9150548914451132366872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634004080183119200394) (lf 117661166649408) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443662517) (lf 1098979471933562936) (lf 16443662517) (lf 16443662517))) (node (node (lf 1171471) (lf 112163272884268) (lf 7453331375972059414570) (lf 1171471)) (node (lf 8929061900174174208146) (lf 1008923974744850460) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1761367) (lf 1008926177660452950) (lf 1761367) (lf 1761367)) (node (lf 909407) (lf 6376063056) (lf 909407) (lf 909407))) (node (node (lf 12282159239) (lf 136352865214584) (lf 909828285704781880) (lf 12282159239)) (node (lf 66524816023577) (lf 109962840096812) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843423) (lf 122604942295052) (lf 1843423) (lf 1843423)) (node (lf 3490079) (lf 7453331357280361742344) (lf 3490079) (lf 3490079))) (node (node (lf 778267) (lf 1008926172962832400) (lf 134148204068944) (lf 778267)) (node (lf 516151) (lf 9150422829054728552500) (lf 516151) (lf 516151)) (node (lf 7181262891) (lf 91265841102886) (lf 7181262891) (lf 7181262891)) (node (lf 3293521) (lf 891789696731480076) (lf 3293521) (lf 3293521)))) (node (node (node (lf 110511187370117) (lf 963877532842246168) (lf 7453250308979743342630) (lf 110511187370117)) (node (lf 10994736874783114616842) (lf 810733698323677212) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12249052438445024641036) (lf 123159932780608) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577880247) (lf 1098983325056270396) (lf 16577880247) (lf 16577880247))) (node (node (lf 9346855575561) (lf 918841538447507508) (lf 6936804531906789441586) (lf 9346855575561)) (node (lf 7852171285) (lf 95661806960680) (lf 7852171285) (lf 7852171285)) (node (lf 9076798001593970114710) (lf 12818571332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105473) (lf 120952655151192) (lf 2105473) (lf 2105473))) (node (node (lf 828750302635278472) (lf 1117010368419266646) (lf 103359462277180) (lf 828750302635278472)) (node (lf 33539064487979) (lf 1116994970222805036) (lf 33539064487979) (lf 33539064487979)) (node (lf 13060808272824844976194) (lf 122604942589964) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3391789) (lf 76970377510924) (lf 3391789) (lf 3391789))) (node (node (lf 1564823) (lf 1080947480969150488) (lf 1564823) (lf 1564823)) (node (lf 1663171) (lf 1008918478797242420) (lf 1663171) (lf 1663171)) (node (lf 15705342156) (lf 860290894329774122) (lf 15705342156) (lf 15705342156)) (node (lf 3473755) (lf 76971720179724) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 990868890010189836) (lf 90119)) (node (lf 1318945) (lf 83567179038744) (lf 1318945) (lf 1318945)) (node (lf 1459221259480481796) (lf 8043744285419708792884) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211023) (lf 909832139498405930) (lf 7584211023) (lf 7584211023))) (node (node (lf 900803497552822404) (lf 89620666974236) (lf 6789203551122010554406) (lf 900803497552822404)) (node (lf 1053944579064422562) (lf 963856087935975452) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120960038027404) (lf 131949717749824) (lf 120960038027404) (lf 120960038027404)) (node (lf 2039929) (lf 111063492804676) (lf 2039929) (lf 2039929))) (node (node (lf 10035389081661512728588) (lf 123158390014004) (lf 828760193877082162) (lf 10035389081661512728588)) (node (lf 103366442524850) (lf 98960341893160) (lf 103366442524850) (lf 103366442524850)) (node (lf 189124053770264) (lf 122604673466376) (lf 189124053770264) (lf 189124053770264)) (node (lf 8658034753) (lf 134153237332056) (lf 8658034753) (lf 8658034753))) (node (node (lf 101165808427144) (lf 136354475212867) (lf 7453376421863937851452) (lf 101165808427144)) (node (lf 138001394393267) (lf 15032909868) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876131) (lf 122606686879764) (lf 1876131) (lf 1876131)) (node (lf 3457327) (lf 6567788564747913576460) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335443) (lf 3195253) (lf 828760191729549332) (lf 1335443)) (node (lf 1466531) (lf 8043600154838469885976) (lf 1466531) (lf 1466531)) (node (lf 7896134315035445444742) (lf 963880283634581558) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1974511) (lf 122607492431922) (lf 1974511) (lf 1974511))) (node (node (lf 13624369291) (lf 89620667662364) (lf 8117414160427787976742) (lf 13624369291)) (node (lf 11745419407) (lf 9150422815860589019164) (lf 11745419407) (lf 11745419407)) (node (lf 44535523155985) (lf 1117012567778066522) (lf 44535523155985) (lf 44535523155985)) (node (lf 140754200477880) (lf 6980100164) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5570453523) (lf 927843788759089210) (lf 9002902918560800620594) (lf 5570453523)) (node (lf 100617327796375) (lf 136347495432232) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 74773166686216) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293449) (lf 630578720528236552) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 109960826781712) (lf 103361073053756) (lf 1286173)) (node (lf 35738222026781) (lf 1117004865827602476) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564549) (lf 12818448404) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 8117333081340843999244) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3506557) (lf 1098979471933243412) (lf 1006706695)) (node (lf 56628540203047) (lf 981894680130830360) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233316286277107722) (lf 109963646042170) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16309182643) (lf 122607895085112) (lf 16309182643) (lf 16309182643))) (node (node (lf 112710479093899) (lf 10939760680) (lf 7748434245155675324458) (lf 112710479093899)) (node (lf 11289920813158069854226) (lf 7896125283639350624284) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 14430134419) (lf 1008923978100293710) (lf 14430134419) (lf 14430134419)) (node (lf 14020102025499227619420) (lf 122609103142986) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10182836931263069331460) (lf 136352529055808) (lf 891813885987291192) (lf 10182836931263069331460)) (node (lf 31339772715033) (lf 123159664312360) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832853149) (lf 860280996711710732) (lf 14832853149) (lf 14832853149)) (node (lf 3375385) (lf 765686710423339016) (lf 3375385) (lf 3375385))) (node (node (lf 846764701413228684) (lf 79173159223312) (lf 6980042820) (lf 846764701413228684)) (node (lf 68723570810909) (lf 95665833639982) (lf 68723570810909) (lf 68723570810909)) (node (lf 66527500754985) (lf 860285396503117862) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162443) (lf 8117396131735627300876) (lf 3162443) (lf 3162443)))) (node (node (node (lf 22541666230281) (lf 878287699444989976) (lf 1098989367538040852) (lf 22541666230281)) (node (lf 57728185999399) (lf 1116976278794076184) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132727140427) (lf 981896874993221696) (lf 51132727140427) (lf 51132727140427)) (node (lf 1117027414004498612) (lf 891817742196850748) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5301985295) (lf 10939760684) (lf 909820588183814186) (lf 5301985295)) (node (lf 64325255864371) (lf 1116978477817331740) (lf 64325255864371) (lf 64325255864371)) (node (lf 103366625961301253300994070) (lf 1117015867252473942) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2105567) (lf 6980100176) (lf 2105567) (lf 2105567))) (node (node (lf 48929945346069) (lf 1117004870861127756) (lf 990893079265935416) (lf 48929945346069)) (node (lf 101717107974297) (lf 98960341893164) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709958095008) (lf 105012756348940) (lf 123709958095008) (lf 123709958095008)) (node (lf 3260709) (lf 74772159954952) (lf 3260709) (lf 3260709))) (node (node (lf 86441664369572614215221262) (lf 900805697581842456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806208975238779568160) (lf 963869282075672628) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040943819) (lf 122606687289382) (lf 16040943819) (lf 16040943819)) (node (lf 3408215) (lf 990868890010025996) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 801731996492808212) (lf 1106053)) (node (lf 2214797329) (lf 1080947480969183256) (lf 2214797329) (lf 2214797329)) (node (lf 12027736550504854511682) (lf 1080987067951743028) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194343) (lf 122606955724842) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885787659) (lf 878301993364799516) (lf 9002812839971183280166) (lf 2885787659)) (node (lf 4094009387) (lf 1116978477548273692) (lf 4094009387) (lf 4094009387)) (node (lf 61028197556295) (lf 981896882375311436) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528306077753) (lf 12818448452) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956873) (lf 109963377926198) (lf 7748479285549995622450) (lf 9731956873)) (node (lf 134153036562613) (lf 98964368425000) (lf 134153036562613) (lf 134153036562613)) (node (lf 104576584825608357357895706) (lf 860285394489851912) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17248952545) (lf 122610311299164) (lf 17248952545) (lf 17248952545))) (node (node (lf 6107144219) (lf 136352529088632) (lf 909830484191166524) (lf 6107144219)) (node (lf 102816351084699) (lf 112163608428588) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892515) (lf 122607492284436) (lf 1892515) (lf 1892515)) (node (lf 3359031) (lf 7453232280287582666764) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 97861903990804) (lf 1409359877)) (node (lf 3557138437) (lf 1008908581313396760) (lf 3557138437) (lf 3557138437)) (node (lf 1646790) (lf 109963377606710) (lf 1646790) (lf 1646790)) (node (lf 7852679251) (lf 122607492530226) (lf 7852679251) (lf 7852679251))) (node (node (lf 24740152582155) (lf 107214463729704) (lf 91264834371622) (lf 24740152582155)) (node (lf 1425552) (lf 927827290380304412) (lf 1425552) (lf 1425552)) (node (lf 1513254010252525584) (lf 15034024060) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 8389615723) (lf 134155384815684) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161240211) (lf 123158390063162) (lf 1098976173398622258) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 117661166649384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 1004423672310235144) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293453) (lf 74773770174472) (lf 3293453) (lf 3293453))) (node (node (lf 51131384569869) (lf 79169132527632) (lf 1098981670956892220) (lf 51131384569869)) (node (lf 68723570860085) (lf 1080981565829988396) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892455) (lf 122609640030228) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 801717704049704972) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4765048839) (lf 3506559) (lf 103359462211604) (lf 4765048839)) (node (lf 100617059360903) (lf 1008918476918194200) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813212455051) (lf 1008923976758116410) (lf 113813212455051) (lf 113813212455051)) (node (lf 112434676557187077582389300) (lf 945860937456959544) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 112710479093893) (lf 98960543219756) (lf 7453313361573549899818) (lf 112710479093893)) (node (lf 133602945179827) (lf 9150503880653881835548) (lf 133602945179827) (lf 133602945179827)) (node (lf 16443482323) (lf 1008926177123582030) (lf 16443482323) (lf 16443482323)) (node (lf 14020088513050675216444) (lf 111063493050442) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5838921751) (lf 112163609403468) (lf 101160975892536) (lf 5838921751)) (node (lf 35737953542169) (lf 136354475212840) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709890863261) (lf 1004400582834143244) (lf 123709890863261) (lf 123709890863261)) (node (lf 3391773) (lf 6936804508817045258248) (lf 3391773) (lf 3391773))) (node (node (lf 990895282651873420) (lf 123158725263376) (lf 111056580640842) (lf 990895282651873420)) (node (lf 103916332548252) (lf 6863008549512073887796) (lf 103916332548252) (lf 103916332548252)) (node (lf 13282160193960349040680) (lf 860290894061338662) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490125) (lf 7305757406889440149516) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9740061028098951421958) (lf 878301993096364056) (lf 6980042772) (lf 9740061028098951421958)) (node (lf 7046766601) (lf 85766202261532) (lf 7046766601) (lf 7046766601)) (node (lf 51132458688525) (lf 963883575726948416) (lf 51132458688525) (lf 51132458688525)) (node (lf 8121147447) (lf 1004418178241675324) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892722831) (lf 963877534318641198) (lf 909820588586516522) (lf 13892722831)) (node (lf 7852171315) (lf 4295327784) (lf 7852171315) (lf 7852171315)) (node (lf 135804116164807) (lf 136354475245688) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056415) (lf 122609640079442) (lf 2056415) (lf 2056415))) (node (node (lf 48932092846101) (lf 123159128072270) (lf 945857083797553208) (lf 48932092846101)) (node (lf 101717040857240) (lf 98964368425004) (lf 101717040857240) (lf 101717040857240)) (node (lf 843877) (lf 105012756414476) (lf 843877) (lf 843877)) (node (lf 3211559) (lf 945830694444744712) (lf 3211559) (lf 3211559))) (node (node (lf 1564833) (lf 810731499300388888) (lf 1564833) (lf 1564833)) (node (lf 11806492703664705568800) (lf 1116991671687970868) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15772246187) (lf 91266445205542) (lf 15772246187) (lf 15772246187)) (node (lf 3211609) (lf 891789697939456012) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 91264834125844) (lf 1597573)) (node (lf 10805813393) (lf 810731500105793560) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821735768159698950) (lf 1116991671956865076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943791) (lf 122606955855914) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033517067) (lf 109964250284060) (lf 828753596807315494) (lf 5033517067)) (node (lf 1351112876580225036) (lf 810733699129049116) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 113813078204559) (lf 963883583377424462) (lf 113813078204559) (lf 113813078204559)) (node (lf 113643749955258445950812216) (lf 115455096930372) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10805715081) (lf 123157517459510) (lf 891810587452407858) (lf 10805715081)) (node (lf 93696104730989123407855638) (lf 102258876825640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439131) (lf 1004406080123928584) (lf 121510733439131) (lf 121510733439131)) (node (lf 3219847) (lf 134148204068959) (lf 3219847) (lf 3219847))) (node (node (lf 12550643867) (lf 1008889889078575120) (lf 909830485801779260) (lf 12550643867)) (node (lf 7010609527555859234970) (lf 15034023980) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 122608163454996) (lf 1990851) (lf 1990851)) (node (lf 3211577) (lf 747674510937079820) (lf 3211577) (lf 3211577)))) (node (node (node (lf 106501) (lf 3539321) (lf 846777889042399252) (lf 106501)) (node (lf 1315106069726691332) (lf 918817891968090136) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 13490503816) (lf 1008923976489680950) (lf 13490503816) (lf 13490503816)) (node (lf 16577896691) (lf 105015306682418) (lf 16577896691) (lf 16577896691))) (node (node (lf 42333143965709) (lf 13086752808) (lf 91266445082662) (lf 42333143965709)) (node (lf 16107552912) (lf 85770228989980) (lf 16107552912) (lf 16107552912)) (node (lf 1728595) (lf 8043744298613848326220) (lf 1728595) (lf 1728595)) (node (lf 8255135803) (lf 1004418178912763974) (lf 8255135803) (lf 8255135803))) (node (node (lf 29138736029715) (lf 113260637044800) (lf 7305757431078695960632) (lf 29138736029715)) (node (lf 1515577) (lf 136352864600104) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 1098983321566609416) (lf 68725718605853) (lf 68725718605853)) (node (lf 3457297) (lf 6936723444023752441864) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736230924) (lf 79173159059472) (lf 990902974870536260) (lf 85837127663781805736230924)) (node (lf 35738221977645) (lf 15033401388) (lf 35738221977645) (lf 35738221977645)) (node (lf 6912794663) (lf 12818645012) (lf 6912794663) (lf 6912794663)) (node (lf 3178821) (lf 801717705391882252) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355786375) (lf 89619861864464) (lf 103361072824340) (lf 13355786375)) (node (lf 1035927981531652258) (lf 1008919576429838360) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129206509461643) (lf 1116994970491748410) (lf 129206509461643) (lf 129206509461643)) (node (lf 13724936103172250566708) (lf 105015709335608) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 918820095555379338) (lf 10939269164) (lf 9002839863767970807850) (lf 918820095555379338)) (node (lf 6863008549520194945170) (lf 1008919576698273820) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1999058) (lf 1080987069696573518) (lf 1999058) (lf 1999058)) (node (lf 1056863) (lf 1099000918181838922) (lf 1056863) (lf 1056863))) (node (node (lf 14429659287) (lf 119860190797914) (lf 891813887195267128) (lf 14429659287)) (node (lf 66524279119897) (lf 810743593928343596) (lf 66524279119897) (lf 66524279119897)) (node (lf 778331) (lf 1004406080392364044) (lf 778331) (lf 778331)) (node (lf 3359007) (lf 828737105206640648) (lf 3359007) (lf 3359007))) (node (node (lf 778273) (lf 1008919575892967440) (lf 1098989367538155594) (lf 778273)) (node (lf 1564735) (lf 819754096549871668) (lf 1564735) (lf 1564735)) (node (lf 1925227) (lf 122606687125542) (lf 1925227) (lf 1925227)) (node (lf 3178833) (lf 846753701665669132) (lf 3178833) (lf 3178833)))) (node (node (node (lf 110511187370119) (lf 918841536568459288) (lf 6567806593440074252326) (lf 110511187370119)) (node (lf 32438747504683) (lf 1116978477548240924) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132458639373) (lf 113258019799104) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712130775) (lf 105015977771068) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706439) (lf 95668451377198) (lf 93465468338218) (lf 13892706439)) (node (lf 7852204085) (lf 15032746024) (lf 7852204085) (lf 7852204085)) (node (lf 999917328870719638) (lf 105014501302310) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023615) (lf 1098993770618060882) (lf 2023615) (lf 2023615))) (node (node (lf 84628054252200188107210760) (lf 123159664943190) (lf 1098979471933636664) (lf 84628054252200188107210760)) (node (lf 136351858475160) (lf 123157516566572) (lf 136351858475160) (lf 136351858475160)) (node (lf 942183) (lf 1004423672578670604) (lf 942183) (lf 942183)) (node (lf 3244331) (lf 801717702841499660) (lf 3244331) (lf 3244331))) (node (node (lf 1564827) (lf 918817891967893528) (lf 1564827) (lf 1564827)) (node (lf 614467) (lf 123158725558324) (lf 614467) (lf 614467)) (node (lf 16108044516) (lf 860285396771553322) (lf 16108044516) (lf 16108044516)) (node (lf 3342681) (lf 8117477196528920117260) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 828755793682972692) (lf 1597575)) (node (lf 15100813457) (lf 9150395792063801491480) (lf 15100813457) (lf 15100813457)) (node (lf 118210990497927) (lf 123157516648502) (lf 118210990497927) (lf 118210990497927)) (node (lf 1974385) (lf 860290894866645042) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 123156242333724) (lf 846767993974652966) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 810733703155580956) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998050958) (lf 123159665246294) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140754200477940) (lf 14965997636) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1812111379) (lf 100066497888310) (lf 97863514751026) (lf 1812111379)) (node (lf 135802102669491) (lf 13422297128) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 891817738707189768) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326211) (lf 6272523563778688778248) (lf 3326211) (lf 3326211))) (node (node (lf 12550627467) (lf 900805697044971536) (lf 103361072988220) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 927853678659469356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 122608834625556) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 7453250294686092181516) (lf 3440955) (lf 3440955)))) (node (node (node (lf 565253) (lf 3391869) (lf 101160438923284) (lf 565253)) (node (lf 30239724216359) (lf 1116976278525181976) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 1080966172667019322) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577880275) (lf 1099000916571226162) (lf 16577880275) (lf 16577880275))) (node (node (lf 81000834017446539126980612) (lf 117658683621416) (lf 990883184466690086) (lf 81000834017446539126980612)) (node (lf 32439284424723) (lf 123158725361692) (lf 32439284424723) (lf 32439284424723)) (node (lf 12470512451469747699730) (lf 981896877275037772) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846250171) (lf 122608834904134) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182728842672787832836) (lf 15033720896) (lf 846777890921480248) (lf 10182728842672787832836)) (node (lf 66524279136309) (lf 123158993141800) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305051) (lf 122604941901836) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 747672311913824264) (lf 3195157) (lf 3195157))) (node (node (lf 103914654638221) (lf 918813493921579024) (lf 120952453726276) (lf 103914654638221)) (node (lf 68723839311917) (lf 6862999539014284247086) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577781927) (lf 134148203995156) (lf 16577781927) (lf 16577781927)) (node (lf 3293509) (lf 828739301813977100) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355901063) (lf 123156242235408) (lf 6979878932) (lf 13355901063)) (node (lf 3825541159) (lf 1008926173499703320) (lf 3825541159) (lf 3825541159)) (node (lf 8634058123378647646346) (lf 119860189937728) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712114405) (lf 1099000916973879352) (lf 16712114405) (lf 16712114405))) (node (node (lf 3154255887) (lf 117660831105068) (lf 846770193803214890) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 1008926173768138780) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106587207) (lf 8855419057754612645974) (lf 48934106587207) (lf 48934106587207)) (node (lf 115457138689183988937637950) (lf 14965997648) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642887) (lf 963882483530252364) (lf 8117477220718175928376) (lf 14429642887)) (node (lf 66524279021593) (lf 918829986595848236) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827035) (lf 1004411577950584844) (lf 1827035) (lf 1827035)) (node (lf 3522847) (lf 846751502105542664) (lf 3522847) (lf 3522847))) (node (node (lf 188431) (lf 981863891926204432) (lf 115455700959314) (lf 188431)) (node (lf 516143) (lf 837768495059386420) (lf 516143) (lf 516143)) (node (lf 1958123) (lf 122606687223846) (lf 1958123) (lf 1958123)) (node (lf 3342673) (lf 909804095509397516) (lf 3342673) (lf 3342673)))) (node (node (node (lf 110511187435657) (lf 123156242300952) (lf 765703201487142950) (lf 110511187435657)) (node (lf 10994736881380184383498) (lf 85766202294300) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14832738507) (lf 131956428636224) (lf 14832738507) (lf 14832738507)) (node (lf 16577781975) (lf 1099000917242314812) (lf 16577781975) (lf 16577781975))) (node (node (lf 44531361898509) (lf 927848737702264884) (lf 828760192534904882) (lf 44531361898509)) (node (lf 103916265447603) (lf 109962840096808) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526426882073) (lf 14966128703) (lf 66526426882073) (lf 66526426882073)) (node (lf 8658067577) (lf 122610311200856) (lf 8658067577) (lf 8658067577))) (node (node (lf 87971199107208) (lf 117660831416406) (lf 945859281344299068) (lf 87971199107208)) (node (lf 94905178124558541550665754) (lf 102262903357484) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 1098983321835044876) (lf 1892581) (lf 1892581)) (node (lf 3457325) (lf 76971182817292) (lf 3457325) (lf 3457325))) (node (node (lf 1826967) (lf 1116976278524985368) (lf 1826967) (lf 1826967)) (node (lf 1728707) (lf 9150503893848021368884) (lf 1728707) (lf 1728707)) (node (lf 16107995340) (lf 105014769516586) (lf 16107995340) (lf 16107995340)) (node (lf 3490139) (lf 990868890010124300) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155655) (lf 3162467) (lf 76972793987084) (lf 155655)) (node (lf 2214830105) (lf 109961363685400) (lf 2214830105) (lf 2214830105)) (node (lf 11953940561512599404548) (lf 1008923976355463220) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584210991) (lf 1004413778987139114) (lf 7584210991) (lf 7584210991))) (node (node (lf 900803498022609030) (lf 89620667007004) (lf 6936777503711955402790) (lf 900803498022609030)) (node (lf 1053937981793255562) (lf 981870486713892892) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1695823) (lf 136347764326464) (lf 1695823) (lf 1695823)) (node (lf 66528440393817) (lf 111057050353732) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10035389081661512728584) (lf 1116991671687995444) (lf 828760194950823986) (lf 10035389081661512728584)) (node (lf 1098981675520925874) (lf 109963242799144) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1794139) (lf 860278797419986952) (lf 1794139) (lf 1794139)) (node (lf 8657969217) (lf 134148203995224) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269787) (lf 136354475827320) (lf 891816085681651772) (lf 1269787)) (node (lf 103916399583387) (lf 131948912050220) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925351) (lf 105014769303572) (lf 1925351) (lf 1925351)) (node (lf 3162419) (lf 6789149493632830849036) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1597587) (lf 3277173) (lf 846774590507466772) (lf 1597587)) (node (lf 3557138473) (lf 1008906382290108440) (lf 3557138473) (lf 3557138473)) (node (lf 8486430125394151096454) (lf 981894682144096310) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2105585) (lf 1004411580500721714) (lf 2105585) (lf 2105585))) (node (node (lf 13624500363) (lf 10939105320) (lf 846767996390572070) (lf 13624500363)) (node (lf 16040452263) (lf 837755300919853084) (lf 16040452263) (lf 16040452263)) (node (lf 62127843434513) (lf 119860190216282) (lf 62127843434513) (lf 62127843434513)) (node (lf 140754200461496) (lf 14966128708) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 12013723795) (lf 963877535123947578) (lf 9002920932959310135346) (lf 12013723795)) (node (lf 135801968418983) (lf 8322023464) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 945860934235734024) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326217) (lf 8117197971152999383048) (lf 3326217) (lf 3326217))) (node (node (lf 33537050976269) (lf 918813493921382416) (lf 1098981670956761148) (lf 33537050976269)) (node (lf 68723839311931) (lf 123159127375916) (lf 68723839311931) (lf 68723839311931)) (node (lf 958565) (lf 6375997460) (lf 958565) (lf 958565)) (node (lf 3375425) (lf 765688909446594572) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617319431) (lf 3539325) (lf 103358656905236) (lf 2617319431)) (node (lf 10847144912193109426215) (lf 123158725328920) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 99740291233317385788735498) (lf 1008918479199895610) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007157) (lf 1004411580903374904) (lf 2007157) (lf 2007157))) (node (node (lf 86321394720901) (lf 95668450738220) (lf 9002812842170206535722) (lf 86321394720901)) (node (lf 11289920815357093109778) (lf 8043699236229295472668) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 16309248211) (lf 8855401038958056620110) (lf 16309248211) (lf 16309248211)) (node (lf 14020102025499227619388) (lf 111057050468426) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1237015) (lf 10939760704) (lf 909828284765208632) (lf 1237015)) (node (lf 66524279136297) (lf 1117010363385823272) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733389981) (lf 765688908842614796) (lf 121510733389981) (lf 121510733389981)) (node (lf 3424537) (lf 7305712368694143107080) (lf 3424537) (lf 3424537))) (node (node (lf 990879889489084556) (lf 918844284810657808) (lf 134148203937860) (lf 990879889489084556)) (node (lf 68723570745373) (lf 918844286823923758) (lf 68723570745373) (lf 68723570745373)) (node (lf 66528037642281) (lf 1004400584578973734) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195211) (lf 828739304229896204) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79790579942186610048679940) (lf 89620398538776) (lf 120952453726228) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 85764860084252) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921869) (lf 123158993141824) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 1004411581171810364) (lf 2023543) (lf 2023543))) (node (node (lf 9731956875) (lf 878301994572759086) (lf 93463857627178) (lf 9731956875)) (node (lf 4094074931) (lf 95660598984744) (lf 4094074931) (lf 4094074931)) (node (lf 103367511432038939215151126) (lf 123159664623702) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105535) (lf 14966128720) (lf 2105535) (lf 2105535))) (node (node (lf 31338296188949) (lf 112163273277516) (lf 101162049732664) (lf 31338296188949)) (node (lf 136901614297269) (lf 109963242799148) (lf 136901614297269) (lf 136901614297269)) (node (lf 1153045214564941984) (lf 76972189941772) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3309861) (lf 891787498916200456) (lf 3309861) (lf 3309861))) (node (node (lf 1319067) (lf 7526974227183351070744) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705601592) (lf 981883680853590068) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040943787) (lf 990896932522786854) (lf 16040943787) (lf 16040943787)) (node (lf 3424599) (lf 76972793823244) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 828753594659684372) (lf 1138821)) (node (lf 4362346521) (lf 1116976278525018136) (lf 4362346521) (lf 4362346521)) (node (lf 12027664488512300269574) (lf 1117015864970772532) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194319) (lf 1004423674591936554) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033271307) (lf 837759151358033948) (lf 6936804525309719674918) (lf 5033271307)) (node (lf 3020251149) (lf 85770228826140) (lf 3020251149) (lf 3020251149)) (node (lf 43435743043599) (lf 123158994157644) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528305946681) (lf 6375997508) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 88520417976457) (lf 918841538581725238) (lf 8117414167024857743410) (lf 88520417976457)) (node (lf 1499191) (lf 100059853537320) (lf 1499191) (lf 1499191)) (node (lf 104576584825607806998102042) (lf 1004400582565707784) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141303889133792) (lf 1098999263142862940) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 6107389979) (lf 5756068777307456864272) (lf 7748542341442337062972) (lf 6107389979)) (node (lf 138001260109995) (lf 113263120072748) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 105015708942356) (lf 1990891) (lf 1990891)) (node (lf 3424567) (lf 747674509326467084) (lf 3424567) (lf 3424567)))) (node (node (node (lf 73733) (lf 3424633) (lf 945853783786012692) (lf 73733)) (node (lf 6778429485) (lf 9150422813661565763608) (lf 6778429485) (lf 6778429485)) (node (lf 13490503816) (lf 1008918478931460150) (lf 13490503816) (lf 13490503816)) (node (lf 7852679219) (lf 1004418177570586674) (lf 7852679219) (lf 7852679219))) (node (node (lf 24740957888523) (lf 100066497314856) (lf 91265371242534) (lf 24740957888523)) (node (lf 1966254) (lf 123155771818012) (lf 1966254) (lf 1966254)) (node (lf 12396716465226540220432) (lf 136352864632952) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8389615707) (lf 1004413780866187334) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161436819) (lf 102265521143866) (lf 9003001997752602951730) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 119860189937704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 105012488110088) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 1098953083653881864) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736280084) (lf 109960826814480) (lf 108857557303364) (lf 85837127663781805736280084)) (node (lf 33539064438813) (lf 1080983764853276716) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047274567) (lf 6376062996) (lf 7047274567) (lf 7047274567)) (node (lf 3506497) (lf 7305712370893166362636) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9597689991) (lf 734172510832263184) (lf 945859281344233492) (lf 9597689991)) (node (lf 127005875364007) (lf 9150503878454858579992) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410282221707) (lf 9150548933142830039098) (lf 120410282221707) (lf 120410282221707)) (node (lf 13724936103172250681396) (lf 1004418177973239864) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 702640716170477700) (lf 100060054863916) (lf 828755795293700138) (lf 702640716170477700)) (node (lf 102816485367955) (lf 918820094212669468) (lf 102816485367955) (lf 102816485367955)) (node (lf 16376365266) (lf 8855419053356566134862) (lf 16376365266) (lf 16376365266)) (node (lf 14020102025498824769596) (lf 111057654505546) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10268893331) (lf 113263121031246) (lf 990893079265837112) (lf 10268893331)) (node (lf 66524816023605) (lf 15033401384) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832738461) (lf 860288693293219852) (lf 14832738461) (lf 14832738461)) (node (lf 3473693) (lf 828737103596027912) (lf 3473693) (lf 3473693))) (node (node (lf 990895282853224588) (lf 1117002668415320080) (lf 990902974870585418) (lf 990895282853224588)) (node (lf 12685099164) (lf 819754092523339828) (lf 12685099164) (lf 12685099164)) (node (lf 13282196222757368004648) (lf 1004406082137194534) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359055) (lf 7453331359479384997900) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9740061028098951421956) (lf 107212584779800) (lf 134148203937812) (lf 9740061028098951421956)) (node (lf 57728185999369) (lf 109961632088092) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132727140421) (lf 981897974504865856) (lf 51132727140421) (lf 51132727140421)) (node (lf 7986667575) (lf 122608163684412) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222795) (lf 981880387217866798) (lf 909820589123387434) (lf 11745222795)) (node (lf 64324987412501) (lf 13422133288) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 122604673818632) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056383) (lf 1004423677276291154) (lf 2056383) (lf 2056383))) (node (node (lf 48932092846089) (lf 123159128334414) (lf 101162049798200) (lf 48932092846089)) (node (lf 136351858475188) (lf 837769590141796396) (lf 136351858475188) (lf 136351858475188)) (node (lf 876645) (lf 76972190007308) (lf 876645) (lf 876645)) (node (lf 3309863) (lf 74773770731528) (lf 3309863) (lf 3309863))) (node (node (lf 1826977) (lf 819738698689347608) (lf 1826977) (lf 1826977)) (node (lf 1597507) (lf 98964368523316) (lf 1597507) (lf 1597507)) (node (lf 16175161549) (lf 122606687420454) (lf 16175161549) (lf 16175161549)) (node (lf 3227993) (lf 909804095912099852) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 91266444738580) (lf 1138823)) (node (lf 15100813469) (lf 900818891721572376) (lf 15100813469) (lf 15100813469)) (node (lf 118211393167559) (lf 837769590544482358) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911055) (lf 1098983323848310826) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 927831143905607708) (lf 8117396146029278461990) (lf 9597722763)) (node (lf 1433647) (lf 7527082315773431414812) (lf 1433647) (lf 1433647)) (node (lf 131405532717199) (lf 981897981886939214) (lf 131405532717199) (lf 131405532717199)) (node (lf 113643749955258445145505848) (lf 122609640030276) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 720655664502898824) (lf 123158390030390) (lf 97861904138290) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 109963645501480) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 105012487815176) (lf 138003542139083) (lf 138003542139083)) (node (lf 3285391) (lf 134155384815720) (lf 3285391) (lf 3285391))) (node (node (lf 14698127515) (lf 702640709391581200) (lf 945859281344397372) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 131954818023468) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 12818350100) (lf 1990819) (lf 1990819)) (node (lf 3277113) (lf 9002758782482003574796) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 101159633616916) (lf 4630618117)) (node (lf 1315106070263562244) (lf 981868287690801176) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1646728) (lf 1117015865104990262) (lf 1646728) (lf 1646728)) (node (lf 16846332147) (lf 97863514972210) (lf 16846332147) (lf 16846332147))) (node (node (lf 42334217707533) (lf 13423108136) (lf 945847187119161382) (lf 42334217707533)) (node (lf 1966224) (lf 918844285615964188) (lf 1966224) (lf 1966224)) (node (lf 63228026216531) (lf 1008923977966075980) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315739) (lf 122608834773062) (lf 16846315739) (lf 16846315739))) (node (node (lf 29139004465171) (lf 113262784528448) (lf 7453331383668640809016) (lf 29139004465171)) (node (lf 35737953558581) (lf 13422788648) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718491165) (lf 1099000913752653832) (lf 68725718491165) (lf 68725718491165)) (node (lf 3490065) (lf 747672310303211528) (lf 3490065) (lf 3490065))) (node (node (lf 103914386186381) (lf 1008905282241593360) (lf 111057654333508) (lf 103914386186381)) (node (lf 35738221977629) (lf 1117024657037197356) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040911047) (lf 6980100116) (lf 16040911047) (lf 16040911047)) (node (lf 3195205) (lf 801717706465624076) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208351879) (lf 107212047908880) (lf 1098981670956531732) (lf 11208351879)) (node (lf 1035923583015338118) (lf 8043744270026546003992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478226456770) (lf 112163608428608) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16712114419) (lf 122607895380024) (lf 16712114419) (lf 16712114419))) (node (node (lf 918820095354028164) (lf 13422321708) (lf 846770192997908522) (lf 918820095354028164)) (node (lf 8929061901273753084066) (lf 927827293467426844) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16376365266) (lf 1117015866715603022) (lf 16376365266) (lf 16376365266)) (node (lf 1007727) (lf 115455096930384) (lf 1007727) (lf 1007727))) (node (node (lf 12282159251) (lf 15034024099) (lf 891813888269008952) (lf 12282159251)) (node (lf 35737953443865) (lf 819750793317302316) (lf 35737953443865) (lf 35737953443865)) (node (lf 778327) (lf 105012756250636) (lf 778327) (lf 778327)) (node (lf 3408159) (lf 846751501300236296) (lf 3408159) (lf 3408159))) (node (node (lf 221207) (lf 8043744265628499492880) (lf 6980042832) (lf 221207)) (node (lf 532543) (lf 837768491032854580) (lf 532543) (lf 532543)) (node (lf 7449960491) (lf 1004411579695415334) (lf 7449960491) (lf 7449960491)) (node (lf 3211601) (lf 8117414146134136815628) (lf 3211601) (lf 3211601)))) (node (node (node (lf 84122371432581) (lf 927848735823216664) (lf 6789167522324991524902) (lf 84122371432581)) (node (lf 10994520702001000833034) (lf 85770228793372) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12249052440094493458500) (lf 981902372551442496) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16712130743) (lf 103361073111100) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892968591) (lf 837768497676632116) (lf 93465468403754) (lf 13892968591)) (node (lf 4094074901) (lf 136347495268392) (lf 4094074901) (lf 4094074901)) (node (lf 1108007568553951382) (lf 105015709261880) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1958079) (lf 1098993765584724050) (lf 1958079) (lf 1958079))) (node (node (lf 101715094462601) (lf 123159665205334) (lf 891816085010546748) (lf 101715094462601)) (node (lf 136351858458776) (lf 102258876825644) (lf 136351858458776) (lf 136351858458776)) (node (lf 843843) (lf 105012756545548) (lf 843843) (lf 843843)) (node (lf 3309867) (lf 828739301008375820) (lf 3309867) (lf 3309867))) (node (node (lf 1826971) (lf 927825091356852248) (lf 1826971) (lf 1826971)) (node (lf 680003) (lf 1080973873812209716) (lf 680003) (lf 680003)) (node (lf 131957100675276) (lf 1004400584847409194) (lf 131957100675276) (lf 131957100675276)) (node (lf 3391835) (lf 909804097522712588) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204363) (lf 3506545) (lf 846770192460890132) (lf 1204363)) (node (lf 1008894837687255184) (lf 819738699360550936) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 127008023109831) (lf 1116992771199598646) (lf 127008023109831) (lf 127008023109831)) (node (lf 13577380161132323209296) (lf 1004406082942500914) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11476787339) (lf 123158389817372) (lf 846767994779959334) (lf 11476787339)) (node (lf 11745452199) (lf 837755296893321244) (lf 11745452199) (lf 11745452199)) (node (lf 1071978770998018190) (lf 117661166960726) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1153058410315284664) (lf 120959097602116) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3422724115) (lf 107214598537270) (lf 1098976173398458418) (lf 3422724115)) (node (lf 101717107859607) (lf 112155286831144) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 1004411577682149384) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 6789032397843495747592) (lf 3178761) (lf 3178761))) (node (node (lf 14698111115) (lf 7526974222785304559632) (lf 1098981670956695612) (lf 14698111115)) (node (lf 1548349) (lf 963882476215304236) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 111063492804628) (lf 7852597349) (lf 7852597349)) (node (lf 3473723) (lf 765688907835981836) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 101160975794196) (lf 9463472261)) (node (lf 25841275035655) (lf 83571205734424) (lf 25841275035655) (lf 25841275035655)) (node (lf 99740291233317385855918146) (lf 1116994970222854202) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577880243) (lf 860290895269298232) (lf 16577880243) (lf 16577880243))) (node (node (lf 81000834017453136196747268) (lf 15033720872) (lf 6789203553321033809962) (lf 81000834017453136196747268)) (node (lf 63225878470707) (lf 1117002669220626460) (lf 63225878470707) (lf 63225878470707)) (node (lf 12470512453668770955282) (lf 1117015866581385292) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846119099) (lf 1099000917913403462) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182836931263069331474) (lf 15033983040) (lf 8117414170323392626744) (lf 10182836931263069331474)) (node (lf 35737953558569) (lf 1117004865827602472) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890977997) (lf 860278797688422412) (lf 123709890977997) (lf 123709890977997)) (node (lf 3277077) (lf 6936741458422261956616) (lf 3277077) (lf 3277077))) (node (node (lf 121506840682637) (lf 981863889644290064) (lf 6979977284) (lf 121506840682637)) (node (lf 68723839311901) (lf 810743594733699118) (lf 68723839311901) (lf 68723839311901)) (node (lf 15503777959) (lf 134155384815636) (lf 15503777959) (lf 15503777959)) (node (lf 3342661) (lf 7453313345080875483148) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13356032135) (lf 123158389719056) (lf 134148203773972) (lf 13356032135)) (node (lf 2751782921) (lf 1117015863091724312) (lf 2751782921) (lf 2751782921)) (node (lf 8634058124478159274122) (lf 15034024000) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905641205941) (lf 105015977476156) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5301739535) (lf 119857706909740) (lf 846770194340085802) (lf 5301739535)) (node (lf 1482805) (lf 981870488995971100) (lf 1482805) (lf 1482805)) (node (lf 65426915254355) (lf 9150566962934502342742) (lf 65426915254355) (lf 65426915254355)) (node (lf 2105595) (lf 120952655151184) (lf 2105595) (lf 2105595))) (node (node (lf 14429905047) (lf 981896882039767116) (lf 909828286778523704) (lf 14429905047)) (node (lf 94300641436780481776877608) (lf 123156979630124) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1827031) (lf 909832137485139980) (lf 1827031) (lf 1827031)) (node (lf 3178789) (lf 846751502642413576) (lf 3178789) (lf 3178789))) (node (node (lf 778263) (lf 1117015862554853392) (lf 1098993765584666706) (lf 778263)) (node (lf 1564859) (lf 109963242897460) (lf 1564859) (lf 1564859)) (node (lf 2056427) (lf 945860936248999974) (lf 2056427) (lf 2056427)) (node (lf 3162451) (lf 76971183210508) (lf 3162451) (lf 3162451)))) (node (node (node (lf 684626317392527492) (lf 123158389784600) (lf 765703202024013862) (lf 684626317392527492)) (node (lf 10994736881380318601226) (lf 109961632120860) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 121509793849485) (lf 136354475212864) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577781943) (lf 108864469516356) (lf 16577781943) (lf 16577781943))) (node (node (lf 44531361882121) (lf 963877534721294388) (lf 7305739413381651562546) (lf 44531361882121)) (node (lf 134702591025331) (lf 123156979630120) (lf 134702591025331) (lf 134702591025331)) (node (lf 189124053770326) (lf 860264503768612872) (lf 189124053770326) (lf 189124053770326)) (node (lf 8658067569) (lf 12818645080) (lf 8658067569) (lf 8658067569))) (node (node (lf 101165808427158) (lf 123159933378650) (lf 103359999148092) (lf 101165808427158)) (node (lf 94905178124558541550600218) (lf 13422297132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 1098955282677751820) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 76971719688204) (lf 3359023) (lf 3359023))) (node (node (lf 1564815) (lf 810731499300421656) (lf 1564815) (lf 1564815)) (node (lf 1459221259950268482) (lf 918833288352202804) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 1957999) (lf 93464864260138) (lf 1957999) (lf 1957999)) (node (lf 3539291) (lf 76972793921548) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p34481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd2458748b586ba0d1c1ac8a1e90d34af4434835b11694af61ae835910dd4aee14f8284a57349943da4b1387e200ec0a0927b080928a65898a28a56f0ff426a4b7b96f62ace5598aa507462a3295ac55f0cfa106c27c52b38abe47c4952867d09f14ac659a8a4900ca273a957c8c3128a0d5c4404b7ba53e2e241d28b7a983f162c00e825887330f7c1cc45678436159a589cc1f06ae0d045894c1f964a0d1460f4a29945227f419f8a3ca55b005400e807ea5574a8c95252a9803201fa953c2dd00520a040ce839aa54b014c12c52a38b7a16e437c52a1842605ea94fc3af077630fa94eca21067e28ca94dc8130e4b200c39248bb8432060a43bc8bb10ee0d5c49b529981ba0a721cdc3df07354a5e2f680a705114a5637e864b0d914a4e2d085ce84ef023413b52918c3218542cd450389ba140a947c08d04f915ae386856a939327242a4928da51a291a5c8c9c7156e02cc5c649c9a51e4a4464589c9016e2e42948c4fd157e2e6405c8c90a51f29044c980b7140d4a3664e91b589fa32aa8aec5a108092f4e239847108ce46d250ed15d143a4a345e7835b17a54a361a0834917d928768ae8a1d14260d0c50a528b8dd21b7c352528982aa13da3e4c3f50bb61f24942528783ce07c40be5285812a09f2941c63909a11ef640187bca503485c0a0474190061d0293fc5ab0cc949f61f884750352488491c927b8f7e1d0e3d28742a4f3161c2c486c0a4ef15fc2c086c0a3e316fc8f852758dde1bac374824f066607e415442518dde1bac12882a8893b156c076849ca4e7181c1ee80dd053549c638083e8a4df47ec3af526da4ca1cea935c3f90ac2157c215526982d60502933c09504f5499641b8786a4c708640c2c0ed022d06060c081e90309498609784ca862b0f6c18a471b8e361eda201c0310805497e1fc805901ee10aa12bc22100be0a9c12b525d863247c292dc09d08b149660cb819308b1495e2af815d0052064410152558f4e1dfe425877e8e9b07b40ff811681b320fc3a640d581aa003c06c52538442095a928c09d08b547c611091f0a49f0764082524d831a1432904c56101ee4822925c09d08b949262f085f6a48f0f7c35e860b0df1490e2ad854b0acd48ee2ae83df0d7e1be20e7c645025e0b620e6c1cd03ce073a91cc2ef023e050a91bc5a3046d48d62da804d082548ce11a922580d21c863b0871b90721c82389d16f0e263d44912871a8d4f12248b146a38d4e1b8435152258062453238dc71b07e2453238dd14d24661ef438d87670e263d442d591710b3a09b491c47e384da3d423a2c7e310961d1238bc26d04691c4e8a685ab09b21c5c912915b013a3f0c8b184710e2548b63e087b4a44b4894914c46322c5489638b92251f86026c86885ab22e2003c2ce83ff0f7a1c6c3b3903f0076120c920913d0386044406c522588d61c4a3b9c379079d1c4e2ce85ab22e21c5c8a683ff0f7a1c6c3b3923b003e005c2c28581246e456c38990d1245208d411b829305be0bb489e922d22091c4e3de871b0ece1ed43898773229a022c00b85850afa489414785db04c209ec91a9094a46f029c868828f24850ffe1f883fea46b0a5c12b47178b5645c491b914d0e2e1d9c38d87bd007a0fc491947178e2e118401e92350b3a08dc11c922921a20a3c7e1873f807e04440694717807a0fc491a85ab22e2167438b803f1f8640fc17d92210f7a1c6c3b3921d046e0a3c91490d08e2f00f491a85ab22e216742c285830052101c3dd87bd0e2e1c6c39f8767248e43449149238a48f00f49218119051e3f0c088903f019e0bec922c1a50285490e90e903ea4830be41468238880f0fc4203523f842605fa91ad235247700f48a65235a46a48ea91ec0f90c3a0ac2087c1bd021e033a91dc053212a16ac8b8859d04c248e611b923785f640fa91ac05522aa45343b3871b0f7a0fcc919c59d080948ae9158772a45316142be8261245148c638b88270ca548be340815f065d48b61c082da8f8b1f14915c8370f6948a684a829f04ad489e3e288370ebd489601b828f244716a411a52218b4a00ec203521f8242050a90ec5a705f608e290dc68102be13da90cc143242f1d9490ac8170e7d484e0f287f7107e1d5a908c14b0cd605d434b80898e922014419408781120034043520f8ab615aa906c6bd072d482e04d829f050d47f627886828ed747f43b552098c361272903c05d005148160a9836502f5480e2b0849ca40320dc3e247c18e261f028ffc5b1049147f641b880ea3f720dc3b9481182aa080a3f0c7170fc11e262d784108e2b1c54408476d8eda20e43c447c988861ddc38d87c8a3f320dc3b54775905a1dd28fbc5b10b9d1cd640e87348bfb085406381c682bb05640ae80288bf317f42bf85f8a3eb056c0ab8028a3e705440a7802888f302dc23c51f180be09628f7c55d089212720f0c1e103b21ac41bf86cb23db1e64425883a87d70f5c1f551eb8166040a8f4d1e9069e0cdc1a58b12a3d347a460f8339164947a619e8353161d45768ae91e906aa0cf450f51e9a2ba307c19d8a3ca2bb0d3c19b834d1451453e8f4914f08d645728f4c46d08ea451a8f2c193032e11728f1d1e523c60bd41709112a3cb0bc48f251e78dce1b7c0ca8398a3c7478c8f2c2f905ce44228f1d0fb05da450a8f0c4a3193110061f884009e3300bc01c80351e31) (ReplayFast.packedGroup 6 0x5d43a38732a697076499d5349846e4d1e3b487bea68b0fa49a1c74902e94d0635f852ca67f054c197533d81ba4cee1f5930102094c1e98392fb0c454ce637f8537031a1abc21d86cb120e143299bc6cb0ea71d4c4235335831e1ad41bf474f8e9e04122bdc57b181d4cce21c8449104e302a998c1eb03f205f2997c15306614cb60299252a49f493c0d8532ba6020faa994c14b02e94c9e38083ea8af715ec38692e307a54c660cb852a8af715ec3879318a64b16fc214457b8af64c841e95323832a0f2a990c54d263f085c2b2531d83e6045a2bdd3190af61c3a37dc52f0ac915ee5858c1326321bec5fe857b2637085c2a58564920f1e94422457b97da30541cf8907153614dc98387a90f5a203440b86cf0d961b5c35686ab0af6188298cc5f907a64c4c60753178426071a98ac4492411078635886cb03c220ec3bf829aa627085c2a68568a6230874987c5490ad14c36224930b83421afc2955309882e127c37884f8a60f082c982c70707d54c0e10e920ea6031cdc3d752ff8efa1eb297ec0ed259d4bee3d88820a5f3013497bc7110f694bd610e8568a5e7085c2b447498e921eba978d2a701054bbe35886caa5db1f3c39852eb8c120a723a7c7350e9d4ba63f087baa5cf1abc28552e58c3a0ada968c48301a94b0e0fc8182a577086c90752b38196071a957c6af0d954aae04f80a724054a9e027805104054a660f286dc8e7304143118739104149f6307849ea4e3005c03f52698b4a4b622bdc59f0ca2170c405857aa4cf084c0be524d818a00a2920c41709f1209e3578826a473037c083521d825e191416d5211901a1b3a905c225254d47ae11092b2a2bb08849554a2989fa484245ac02d24d121a610491ea909b1574961484b806245723e4c0950f91212643492ae907f088495d483d87ba4a6241cc8b5145120de1eb927088070fc42014831807649f2416c5db24cd209e2aa924c8f130fcc3c4481d8072487240dc5a72481043e01f810e900b00ec91c48038ce61a723fec22324150fb61eb83ec85370f7414d444787ea111a206c3f30819104e1f98412862f0f6c18b429d87ba0a7214cc3dd0531110e1fa844287d30f5c1f443e787ae0f9a1f2c3d707c91ece01d8400897b0fdc25e440f87e6103a208c3f3082110561f9841489730fdc25c44bb87ee12ea286c5550a1912462ac84908eb31ecc3ac47b18f661ec23d1c7b30f451ce63d9873883cb20140f24751900a1d423e6c8050f991f4e40287d28f4b20143fe4737900a1cda3a4c8050e91002e3d2800a8ed31e943b4472f8f4a1cba393c7a50e4d1c6640187188fe7200c3f947db90061f6a396c8030e59205e40e881a8fa320743e84785903a1e123bec81d0ef91dc640e87708fcf20c43f3480d907e20f23fbc83f0fed1e6e41f879a8ef720fc3bd48099096202238ec84b0e391f3e42587ce8f33212c3cc478d90961e32405c817104d200640b88008fe3205c3f84797902e1e5a3ecc82d0fb11cae416872a8fdb20e43f647d790721f5a3cac8390f29201e41b88068e2320dc38847df906e1f7a36ec84d0db9202642486dc8af720242bd4807900e15ea3aec80d0af51d6e405857a83cb1d6c0f247598eba07923aac75903c91c763aa81e480171c7400547198e32002a388c71100150df61ec837c86ff0f641bf450f8aaa143a285c5550a15138e2ab84e289cf155c27344eb8aae13aa272c55709c913a62ab84e888830fd4220444587ea111221fc3f5087d12fe1fb84bea54b088c968456b8ab615aa2b3c55b0acd4a2611092a4a50b157c944525d8b7e4972128c5db250903ce0798250a4b30fec92c525b87f6496a930c64524c1492e1fd924aa4430fc491052e3842e490a928c3fb24a148d61f99234a41b0f7c90642a987c60aa2250c56109410a0e1118282850f088c143428584460a12292c55d0a49117e1fd845e88b30fec22c445787f6115a24dc561093512662b08498893f158424f432d87c20cb2198c3e106610cce1f08332873b0f7c1ce439787be0e5a1cac3df07290966110825884ab088412a425b8442096a144c22305110b5611282d485b3089416c44cb87fa132a129c22104a510a61fc842889f7157c27d44f98abe13e227bc55f09ed0cae1f0832a865f0f8419742dd844a0b7216bc22505ad0b6e11282da8517088c145442b87f210aa213c3f9084d108e1fc8422884b0fe4212445b87f6116a22ec3fb08b913ce2af84f289eb157c27a52cf8c1e47ba296c55d0a5914a62ae85288a4f1574293452b8aba14aa8f2c3fb23c915962ad85648ac7156c2b145698ab615a2964c3f9259d4a5e1b492c8983f088c94b45998b32307a90dc55f2435073e11281cea45f0f84917474790621d1a12bc5bf04ad1d5e3ab81e4a5c300ec20252dfa4f6101296ec12116251e1e3c3883710461942959c155256605f23c7c8310f1d4b6e35f8c0aa5af4b5c32852d98ca2101496bc7bd10514b5608f8b12a5a7152460752d18542027c14352cf80be16fc21552cd81e603bc014440587e21012965c58b003a494a964c3e10cee054c197529da5924a744f9834116214a761ab929ca59328cc60c834516394b1e0aa92b4a58b082c1d2818b035d4b0e0cf80e704054b060d787538f661d4a95fc60d0c16166a95ec3e102a60caa417c831105d22d645a92bd13e20d0c4f752bd86b6)) (q (ReplayFast.packedGroup 6 0x50a46e2542f8242047c6ef8dc5285b0f7c1f0942b825e191416e542987be0f84314862d05ba04bc6ef5423851a508aa13c1110559505e1ef83e3282d50960b489f0a8473704a10c3df07c64d7aa0fc63b05ad50761d28bdc8ec7023405f472b8e561d8a549ca9515260e9c54e541b87be0f2aa0cc68b08f1505e04d8282a42f050490b9236a82b1a141b854138b5e012420954118072050490b8236a81f16bc949540d807a4f029ffc633024a12f29fec16d02812f465e88a1706822f7a9fcd3ff046d2eee9fe8dc527f22eeaa04c23927ff19444058764a7fb4ff45ddc3e107c64ffc5dd83df179a2d8413a935f1b81501ea00836ea7ff4ffca01c5a31bd54ffe1f0940706da360ca04803902c64ffc0a092150eca500c11c540b8c5e1942a01d40307be0f8c15681111a7e0a4c1e58dcca8130f7c1f08119023e0b546e254039a0e37ac01783e1280e0db40b194030d0a4ffc1f185a304da48dc3b387610e4a1c54037923d0ba5501e9ff8dc9280a07ec0f6817ea80b501419f8345142950164f683411609500e9ff83e108f20dbc6e48343068e2c12a00c6e70dea1a729ffd3f91b8a4ff61758d82a7f71a741b753f987be0f8416b863b1b060bec6f853f786d605fa9fac3e107c64fce029825289cf13f427353f1877220da9f7c3d90d6220229f6c78d0f4d4cee108933aa7d732a464c84a713994fa601e83ff268e08d231fc6430c7d4f9e81e82fb22d14f9601c8230a7c702d410481b0a7c31c3497a53df83d6480a9eec1f10a594f6e0aa817ca7b300bc13485a705ea01ac3908236a40f080c0949206a7af068435f8528a7ab039c0748028a7a7152c38592f2a7a3064c0c893cf80ee01c401453cd90d2062698083ec816302c40c481b0a797062c358837ca79319fc19953c78e16483a337c66f029a0c5a9e2c3c704ea4d92273c14b0cd6139a3cec78f0f394f0e323830aa78316a420252db87664b6a9dfc349029219b418b53bd82be13ea9ddc66b0d2904b60c881c4825304b40948202a77306541e481c4a76f083c1dc8701069a0fa24efc9df094a335a9dac7010d5e14c49ad53b387be065410153b1832a0e6a9d7c54f269a4e540144b0b850e184c58553ad8c3603dc24f5367829a4d9a99ac3a304ea4cd29d5c37f07d61e6c3d453a981364e929d3cc0f080d4bfe97f8294a74b178c143477984ea0e8c14a87790efa1dfc3d6829b0da60faa9b5c2090dfe02d49b5537990124de2927c2090e6e1d4492753a3807e033a9d0c4c109ed4e7e3a38170a73b011c125539b899213429ccc5eb0511075e0eb837ea6674ccc0d75397879607229cac191038d4e4e0af84f8a723055427c41e184ea07829c6c4c10dd214a29b9c3fd07f6149a9b4c63b24fd49360ca81c882a3153c0f88151029e4c5c9a6924ca6cf19bc18a536188924d0a9a7c19b04054d0e36f86e30a564cde0f992028ea71d4c0d853338ea21e8296dc18b0d624cdc0d8527383e614aa921c4c12435305605e8c138e5e1efa607c5cf18171c543db4bfd842e4d8223ccbfd08f24c7c6074c03a6860fb25fecc0f0a9611e25f6c3df26e515ee953807e88f311e42bd9366978712d42684b0b8bda480a54dc5bb085126e610e856a8af72a6c5f6820b182a1c041df852f181e4d6c3578b0a88f326e45f68a9b0af630541df924308f22ff405a853701aa3f5a23cc9b92486303c23c8c130f931c342b14479a486303c54d8bed04164c9c3d787510f4a11e42538c030f9202ac5e1853518162f6e22485650ac6079c36f852a97870efc105933303624da40c6934f25b62f6a3e4c479094e300c9218a9b0f9214d4605844909091f2623c84a7180611849218a9b17da082c99387a70efe1ebc3d28701077e15ec9998fd72412464c0598bc324e64d6c35887c8a487303c54d8bed04164c9c3d78751077e14bc2a48bfd016a06c40c68b0b8a7a302a23cc47916160854607938d2486304a9c6cc0f1616187499085f8a5a7032c2fc4b6b82a605fa585ca9b25a62ff460a84790af62dac05c83c71fa204447ae919d04da2c2a969d2d308f24d9e607933d843a1592976c60501be4bb42484479a6ce2dac4dc8c1517da084438083bd271a02ac99e933b1786037c6019209181e085c23c85690e1a4e3e24085f888f330545f689b904222dac1de8701271a02ac99d80df18064cf45e19209181e10e41f587af0f9a4d9c297854d08f22ff29c6cb6b182a2fb41de89b926ce15ec7e88c0f016e4c845fe4f379ed6098479b5367982a2a6c5b589b901664d9c5f6538b842e490e3869242a7131e942865387842e15349b0538587d64e0e0d893818ea21eba9b3c9b904124c9c3d787510e6e0efc9b38105249e2f0c06f85370a6a300c5fe931518154dfe9a38404a4af031c92b536383164d8a9bec191032600a29b1c3b326c54d3e0c3818d269d4dee101832505514de640c86228f9f1f3c24853778cf21be29bac43b0c1212429b9c6b9073218fe31f86f8a6e3182414d536f8b9e4db638a8760a6d703743038738a6d3062c1d281b0a64f0efc99352eda5da04129b3c0dd02094d960c593638d620dfa9b0c70d0ad14d7e2f182849023157c408535d8e024d6e1f593598d964d5e40687a8a6ab1e942855353842202dc99d5351a59e112407a80f10a4e1324014534f8a56302a9a6c0cd038d4c1e38393068e67) (ReplayFast.packedGroup 6 0x1732373c25b0dce00f4070826126fe48da373c3df07c20b7c17d82f705ae18ec1e58e7a84b70ae412d82df287e0bec6cb44e78902360a12dc0e104c2096c91b80391b2d096e6ab825b1a2e0f8ca1342b38c3a0f8c08882b284b71d8438a87670e4a03842d8826107c6011c017923c81c3038412d40fb8a121112070c0fb0dce038413693f52882343212dc0e119fe096c37385a3289211840708d13246e1d7c3b387610f821c943de871509ce101ca1d44e78dce168c0708de70826519473f425b81c203ec37385a328921184715825b05be48dc3b38dc51d19104e2d780490b9a01a4253841087e701a494d85cc81f7038468580fb07e61bdc0708dd1051e50e21f9cd0b01f603846e881230dce168c75d94648247355c1478dfc81f7342c6da86e70b4603846f383d51a3a018c13682350ebe1d9c3b087c10e4a1ef438a946519f639fc6ab945f07e616bca0a9459082601a42e7820d02961c4407d8123024a1d643f484e69a3b36d468e8db50dce168ca2484610ece1ef4203943b01c1348634885ce9a3b1b9c2d180e11a2608e2685c0e127ea36d474280e11ba21b9c2d1944908c2379c20387b524023aec68e8d0b0902348469180950bb612242214ebb8f7e1da40708db50dce168c1368d13246d3a160708dd10dce168ca2484611bce39fc6fe93f51a2e1204689826d1d0a3a3491b80950bb61224a30875e9b6b038467fc03d005e50ea37bd3f519fd1b9e07093f501c2379c75d94490dee07fc37381ed1b6a120c240856909423b3477184311c6b122464c4db5a89e35dc6da80e1051e37447084db59a5e00bc0709469046a08e416f94411c6a0b9c1758db4a8d31d9c3de94651d45519e244808f08855196017944908c2101aa31c5af0b9951869008442a8bf345c0248e7ea8bb1a141ba545b9b9208da77ac12107be0f84a1682dd0c763bd2a2cc08d011e37f4a178e84a8af0bd411b54558062101438d8068a8a7058c589545184de00c43df87b70e4e1c540358349252537461ef83e107c60a146e88282a89f168c2d48ea2a89b0f8c156544b8afa161c2fb544981c20f841f18255277715f40b9c5870bf502260a593bb011205caa18c61d0b9949462f09250a80b50145805415809201aa689c3df05be096c6898e2105ce0f2c72f4e6582c65052689c2df28920b9c175944b283600f46f38e751cca1014a1893f51a25512e9fa8db59b6a0f7c13683cb1a25512612d8e35289209b49fa8d0ca8935124a1bc03d286d51261ef94211bea0a341e58e1ca88f4db42e55445807a510aa20c3df07c20f8ca208252a8874dfc11b544180320b742c4825484b70f7c1f083e305ae0b542c4801904b550fe1ef83e11d52507c710543d811a02f2a1dd3f51a2d50e69fa8d0aa86f4dfc11a5431805e16bc02483e30f7e1edc3938715247b01a491e85cca85f0f7c1f185ed014e0a2aa14d36d0b99500ea018cb6a847176c2214e198d0a0dc470c5403997e13f45264df18b3e0bbc6f8536f8b464dbc91b52818e4208d290bc6e707c21bd490b524b8ab203940f2521786ea3c4e1b68f058cc21a7277fc11f05d6485a6f8c62f28651c6638c87669bd7326425289cc9bcf0f841f18de38b7e017c12d4ddf9bbe378c782868d1dfd378e348868f1e25377e7288e550d1639626e8c587002e096a6c1c5e1249503860708d829b9b16a401e82391b931d9c6e2c7bd080d37060b7806a9a7f168c01e8d07a6fe08e2206c5af08192eee288924a95f7015421440e3812a176c22240e1a85e038c6f38afb0ebe49943b2880b17760b7c01c87670e82050c0a0940301c2341c6f840e181c2082c5dd82df2852194c32883bf0e020d6c6e683e91b921eac17e878f1b8a4efc1624d07807250bc5dd82df01c6379c57d87670e8205040a1875f24ca03846f1816d1b920c0c17f8dcd1b8a0e941638633099a377a57dcafb00722eec16f940304712bee1ef9423284237346e0828f1a7e070c1e740e380722eec16f83e31a0e37c42d380e3103a08dca108dc1051e0ab469f811115f637aa071d42f00722eec16f80e30ecd341ea17803917760b7c6e88d0728621d9c3a08143028206ac0b49280a863341c01c940317760b7c11c8237284609a4940cdcd060637226e8c03917760b7c1f18dd10b524a043b382392842370414782ad022234fa940d42f00722eec16f80e38e82038a4a4d281047103865dd82df1bd6168c4a48d83007250bc11c87670e8203846e694311be20c0c6e4814102da378a071c0e3028550d60e183df079d50ce3458650a86350a46f585a317760b7c4a48d83007208e43b2880b0ca21a2c6f15425834a0f3a070c94907be2ddc6f585a317760b7c4a48d83007208e43b38741285e050ca128df11bd6168c5dd82df1292360c01c82390ece0ecc0705425873e37ac2d18bbb05be25246c1803904721d9440587670e820f7c3239429061650b46ef921f0ca633d61d98b7695f709b468349499b0650846e0828f1a7e0f8ca13942f007250846e094231b9a37ac2d18bbb05be0f8c683826d046e1d7c932894906060bf46f88dc528520b1c13a8afa929337ac683826d03f607b46e4817b2849038e0d283df03560f3c6e640e18e822eec16f8039285e050c0a0820719ea0f7c1ea83e107c619846438949188230845e293bf031605243c981e501c6038438c54298c5e))) (q (q (ReplayFast.packedGroup 6 0x464090811f1ad6353432284ca85d30ba40a14d8f87fa49826c5c30f0589361e17d82369b0735749648d429afb15742b08d778bc2115a6b9c055084935b62d0855f0ac2503c6ae92c923ee350a6abc5371aad35a603e82b69aaf12a405a82090dfe0efc9a593849a971afc0d0839a9a8b1c04357935a8c6318c435882c69a73017c9924d358e121a92697c11f0c5e0bbc0a0926d058d349e60585cc9a47168468ec69104ca173a68bc1e72639344e38592f49a1b08749e34d0b86f20a2207dc08f08da03ea60bc293182d34062c7828899ff0be4149823899f71a2c27f4cf78bc617ea610c29f2749305e17b81a7243208e222dc5e108b52f562f6845c979b0a7c1434bc587020b6a514c5af009210423c5c31904b11bde2d8939c87ab16bc2e7437186320b62160c74302810a2e34093bc84f3108c2158055086d096e01e8238848b4ba4203409180ce09e401e85a90122096c1458d4b1a72354c67d82eb023e08e43af87670ed249943a08143035609146b982c7099a18cc6b4428b85161e2c17382eb1b250a2e2d4803d1b16387417b937f07a9096e2d4803d07be0f8418582c1178a096c70e8c171c760f543b387650e82202c1458bcd179e0e9c5ea428b86e2387414583b3074a2fba145ce1d1b1607b40fa814505162a540e4854b17d10a2e0b183e1074e0a2a1b8c3df16c50a2e1a08e190ca9096e2d4803d07e20f7c12d8dbb1cf6047c1ea875f0ece1da43a0814305162f5c1df8bdc8517069437b837b0516385a12dc0e107be0f841f1825b1b26505c5148d8684b718bc2d4803d01c20f8408f825b07aa1d7c3b3876524ca1d0440582c50282194418881630d0a0dc471f425b823e18bc2d4803d04b60f525e2c2c10b5200f46a58d391aa633ec6be811f047218bc12dc75f0ece1d94932874110160b1c40283b30ca5024613c8067012216a401e83df04b61e2c16f83ca8f171d742d4803d07a91d762d4803d26fd096e0708d4b1a72353c08f82eb04ba08dc3b3874104b50246033875d1a9634e4048837d1af90246175811f01c202441308d768ebb0df4a1a84d885831d746c582fb1c7509e603380e11c42355c6cb82c10622390413c811f05d603841be8ea901221dd61308ea286fb0f7c18183ca84f338840708d9705820c44720811f05d600e472f837d07aa15bc2b894171bfa0a341bd93e5058e08f43c5877504f10df67108d97023e0bac01c87670e8205040b183e106da0dd4330830a858303841f182c104be509c68b42c1823e0bac01c8bc51d523a641608e5f06fa33dc118437d823e1d7c3b392650e820b140a1863303563a4c2668e9e858300e4175811f178a3aa4070837d07c2505c6fe944f046e1d7c3b392650e820b040a0827502da2d841818e40978b169c3178237058a1db6932875e86fb0df43af82370ae215b4162876d048d0df68fc926506f9024601c85a7012208da38ed3270e3a1e9a5dfc20b270902461ef80910ecd1d7617682eb1b750afe0928633097d09161bd8d45023e0fc41f083e307660e946108bc5057e03841ef83e304890a2e07083df07c60afc1d28bbf048b0914121875d0e221754045828a99f70a34a108d4499ef0a34a0b8dfc99e305ac0354c17851a505c6fa400980120b1a5dec5ab09022eee2f085fa87ab03841f1823704c20f541564b03874e2d92548c7b1106928a61bd8bbd179a08f4581447f88fe2eea419c7050d2a20d43d883ec8fd31c141f6474b877e2df2048c741284a050a025c0910096002a37bc3df07c22f345e783a515210df612385750589019e15c80e100ce16a42d38d57287e3aa416f82ff0602505c7208e5f1b2e37f412e80390e960a349f287670e8205040b68e9880cf019ca2641698022007c0694167802e034a049c52d0aa1019e0b480e10126097403388331a71019e070809304ba03e40b4803d05e608dc3b387650e821c9440580670dee059c070803d01f2097417982370ece1c9403387bd0e820df4203474b82323bd21bec46105e600f4088942d07be0f846938d35024218ec0a182dd034a004400f80d682cf50b41ef83e10222349c090862d243e0504328865302ce0d241ad837d0766305a1bec647285a0ae41ef83e106920d6c60b818b09ae14bc0d8874b0f320df49e5862b0ca51bde070803d04ba0bcc11b87670e8250b46b4812104b705040b68d6c812705a401e825b285a1fa45148cf11ad234e46a780930dee35f2514c833007a50b41ef83e1145233dc72680931cb218ec16b82df288528a6a1686f709a9024e17d8093046d20ce07c80e10222340402394548fd30f546bb46f787be0f8431d82ff05ad0f56070825f022234ba0b4c25b285a0ae40708cfb1aae3a4c6cb80390dee513467f87e9012608dc12f8168812718b409083f701c20f543af87670eca1f7c3a0880b097a12fc90f81410ca2194c27e866b02961abc29a818d040e1bf434b8a291066011c3d281e50e22024c28647e981f200e46ab87e901c133fe07c82b90dee00e4070943f1d520bfc72087e984ba08dc3b3872500ce05a60888d1680cf011c0b480668def0b7c373c2fb287d0ace2c0858f0bf5096e12d86e71a7200f41f880e10b6209841f082b31a02011c42587b50f7e1edc8fc87270ed21c54125806b246e4a4c19e816305be1a141b88d8e856700f407085b104c210143db87150566) (ReplayFast.packedGroup 6 0x3a9c0b98d7b0ab6157456e854f197611c47734d6d85d215740b981ef03ee071c2ad8adc9a671eec400853a84b716a412d42e989be3c0c1608db902da395c0b98d7b05d2069c73c83030f4706941e942e989be1e8c7868db9099a3bcc0908ea702e635ec01b82e908d610043df872f0e86023c0a180bf017603e469982df09be13347798db902423a9c0b98d7b006e16a460b82eb051e39e471c8e150c762f12699cf03058236e40b58d3302c633f600892a88f473a9c0b98d7b006e0ba423584010f7e1d0c2af855d0a123bcc1fe92611c7236e408f81a91b891d8e2f0845e85d33b4417487591e190ba60b98d7b1d76385475380370f4610043df872f1b721e8c0b98d7b1d4e00dc0d4828f0ec505ce78182e91e1a33f42a78d6d05d23c3416084df1b7205ac69984cd02e533f61748f0d0ab61574241855085d30b043d18cfd0f7e1d0c2978ea70abe15746dc84d1007605b41fe92611cae38e408f8de71cf206ac1744de789be0b042ad855d0606379c09c8c090a6a30426f3c11f1d4e00ec6e2c2eb028533f675387f9807a10023d1cea708c211a472c4631809a16d420844df9d4e137c2308d7d1bce3b4226fcea7007a3c5c2d284070f76202c318862d1b72137c17d865089bf3c5c31884df1b711d6623e8d7c89bf0b0431685a5080e1ed43ef812109be12f2329c4fd19cd18c66e28f170b4a101c3dd880b0f6a49943df82c119fa157c2a9855d1de60ff49308e391b72012e31787430b4a0fc41778805023e194c3288207031a18c416382c50a6a142c1d981490ff21ffc3c787a30eb24efc02593649b8b0b04372855b0de61574781869d19d616ce2ad855f0aba13f466d44df89fa3c0a22cc05524d50b067538f030b660b046bd84591da2137c6e281fd0abe07bc2ae8db902fa00ec0b983fd24c2133471c8f0d023e11a43d987bf0e860bac0a041738b563bcc26884dd09063af402a817324d538fe91887ba8b673c5c75385a50abe15746dc82fb09aa0ff42d942c185823a9c01b84591da239ec786846d0abe157491e8ef307fa498471c8db9023e38fa91ecbc31cf73a9c93682df1b7200cc91e84cd1de6048420087bf0e8604f40d281a71cf549b66dc8033247a13347798121244329740a0469388d6101a160cf170abe15746dc8033247a49b41fe92610d2638e4753811f05824882936cf171b7248f40198ef302423a9c91087bf0e860bec0a0523d88b23b442338ee69cf70f4c73c483181f20ab222cce7b1de611644188db888b3157c2ae856108b2115c00f91f78b1e132a418d1f71af6157c2ae83fb1cf63bcc9308e390ac2178423e845f1d4e3c3400f8831099618e478b42c185821efa8fbc55d09cd39ee2ae8e7b09ce35ea73dce7b1b713b8e1bc83d09d7715742b080a70bda117a746c63b05b539ee09080331afa118423e8ea71e1a38fe0d4813d14bb48543dd840089bf137c78146938abe15749308e3905de36e226fcea709be3c5c2d286f30dca1a742ad855f0aba21fc74682df1b7213542d9cb1324c238fa26fcea71dc639ec2a784611d7614bc6e28cfd0ab6157c2a9855d0ac2191c2668db91de600ec09084dd09be3af49648def13d21ecc3da87bf0f7647e43a187f102820f1452a8a5d0a0a1abc37e9295108220ec41788090d2618242d983531deb0cf41234ee38ab629346be8ed10ab61584771843b14a93b8e2ad855d14b939ee73d8eba9cff20343634e7b9e1a156c2ae8e8503de07dc0e4855b0aba39ec73f839f0c8e0cd452e8a390d5e1c041f38ecda6ae1b1a73fce7f1b713aee2ad8a609cff3c5c786855b0aba3a140d28e7b03de07dc0e48e7f05be0bf471c811f0c5e00e42d3813b0e761d049328829058a1944187945c9cff3c5c73f82ef1c723a8e26b8e9f8abe15746c74e9988ea101a746ca611436192c52f4e7b8ab61b943798e7b0d3e3c5c72b8a5f0d1e3c0a73dcf0d0ab6157473d8e8593d2297429a8a609cf739ec73f8e5703de07dc0e481fd0de60c04197855b1472289c1a1866114bd39fe2ad8a1a9cf7395c1798db89cb335f47684e4d81ca4dc271fc11f1c7135b62af855d0ab6336c2b08cc5196e496c6b64e2b8fda1eda6e2cdc508c23c0c6dc8ea70f6638763dd8e198fe214026e2c55b0abe32dc2ad855f0ac237146624de788c63b9a6e2cd7d1da2364e2ad855f0aba10ec66d4d818ab6157c4ec855b0abe158466284a5196d35b621d8ed09abb4d5c3644d51885a02126a4c03d25b1350e6b88d7b0b421b943798d3d007610143df87bb0f6e1d0c3b4880b0e2a350c6c0869d0d1635b41358d511a920bec23c4d499be235343458d9305be0bf432a81431aaa0f1c40e4d439a7a35ec37286f31b8a1a1435286610076168420287b70e2a35b42d587bf0ed21d0c2af85611bce355413082f71a86096c964828d1aba35242d785e31c2f17246fac61d0be9379e6c982611a860f4c0d28143027a0bac0b18d4d1ba30c641b64dc59a7a00ec2d084050f6e1c543df87690e8637146b6826b1aa2379c6e884789bcf364c01d86ed03ee0b7c18182ff028635541cc929f04b5371669e803b0b4235c420287bf0ed21d0c6c986ed0ab6157c0fb86911aa2371416f830305fe05040a18d55073213f412d83af189937166b88d3d1b2637146e8d27f0c760bac6a64dc58ab6157c0a08db589fa301a6c9c55f0aba)) (q (ReplayFast.packedGroup 6 0x44404145c380720a3c04682390ebe47ec932827b0af2347a0c1c5ad0b6216bc0c18ebf08b2170c26f4d499c7235b269fc4591a91170e2d885af03063afc2e185ad1bae0bac1798e271a7e372a0c1c26d0305212e26584d4830716c42d781831c4e170c2bbc2eb09bd060e72c80630b5e16c40fe86e50ab607bc37985771b96060c352816f0d22297a2bbce5900c616bc2d881fd0dca07bc37984df02d605f42bb8d6d0d3a1a2c4fe45778c7616c42d784df0b860b7c2d685771bae0c6416c80190f1515de72c816b005a15dc2d68ee70e4e1efc4254e598b5e16c46dc4e278abe158478145c38b5e16c42e18db89c2b09b411b4d1f861e0c64713811f058917162b6857525b210142e293488b8716bc2d885c31ada347c70a4d499bae34fe029878a9a3f1a2c2b685751a91170e2d785b10ada15d42d6855f0aba170c75a83fd24c218e472c8e15099600ec08c8019080a2c4c93587b502d6375c68f8e2724ca34fa6c5c039028134fe6c59288978701fc0888d828b873c242d785b10ada15d42ad855f0ac238545e18e59024200ec58984050f6a1efc3ef8743097a050c27e81a50b860c0c3308ced1a7e0f1c73392c91b9d170e2d6855b0aba240c48284790cba195c2cd85511e1a170c2f78c0c9e1b156c5844f098b6216bc6e5826b0ada511470a4f039c4e4b246e34eb58abe15846f092c91d693bce13582369dcf49ac021806a9d7f157c2b08d1f25923422723c31927f5372e2af85611c8e4b246e54d838abe15846c1484b9096385275bc26104da3422753c09b050d38e631d8e389cf3178c3fe4e398dca1bcc73c4db5822201fa6d1c55b0abe36166da8a1a9a7b168ca2246298222014c70b44df81f602bc2af85611a7a168c7538d9b007a10143df87690c52137c11b826104da361468292c900a600fc6cec1111c2d18a60578e5901f634f42d18d9b007a10143db87151b52156c2af85610d0a172471c85cf0c3a341413081111b0a4fac964842c89bf0b7c2ae84e71b46366c2d1803d080a1ed43ef8629090636cc93f86390c76137a314c5a31b3600f420287b70e2a1efc3b487b5240216ac2ae84e71b4639642af85611d7e15e43148eb71b1202546d48463088612246ce92c91b0a098494982371da31a1416f927e9d7f15742738da307ea168c72c87b50f6e201c38a85db1d6e3622753cdbf01f634f40578da91d4e366a75bc5a31cb2178c75f94310bed3a9e753855d09ce368c1fa85a31cb200f423184070f6a1efc40387690baa176c6c4809b05123afc11b82ed05f23adc6c64ebf84c21ff46c24ebd8aba158404e845e9d6f0e046ca4ea78abe1574316862f1b5a363c6c64e498a1239226a1cd431ab539ee14881ad017d341e605929281f703ec75d8d07051e362273cc6a524fd341e07d8d7d08c200d405785a31cf21efc6834e798aba03ec2b085e108be022c6be84610eb200d4057872f0ed202fc17481a505be0f4c6d981ad1b29385e21680829b630a4c17c82e89a4704941634cf398161012579c4070eb7304c05f471785821eda359c5b1008e099c12446698b461c5a318c5a1080d12fe16f83d28917178c14442c98bb6201a07dc0af0ac2368c72c808f01f6366c2d0803708d6101c3da87c124ca48046d48489082218c42218007008636142bc85d50bb6362414f883f04a60de418782c91b1a0e0418c8d951b220a4c1358af281f7366c6d1846b006e02bc2d084071b3a15842af92c91b0a03ec6ca87b70e2a1efc3b4872f0f6a48040478e5904c2173430e848b088617542fa85ab1b7e0be491b448b9b5236542538293017903ee6d1846b006e02bc2d084070f6a48043de8d9d01f612fc2b0855f2592361404783f51cb2348c3ad84430d660e7c3db87150f7e1cbc23580370b42023c72c8cf30a5e156c2af85531b52122c13085cf0b9a1c0c33484a70dba202405d87a51076063428586cb096e339a691c46b006e02bc2d084070f6e1f5c25f8d9d0ab615842ed843d1b12348c6d484ad15aa02cc5d34d238abe15842a78cf70afa09e225fcd9b015e36c42b0855f1b3a4b246c2808f1cb2168401b846b080e1ed43db92010fbe1c542228d230af217546c88e791b7e16ac2668dad097e049413c8d8d0b120bfc33286851c2d39e60578db10dca156c379855d0c8e1a2c34e8cea81f703ec26c4e598abe15842d885af1b0a4b246ce4e579cae1a343458e529caf3c243488e5c9c73168413685ce9c2b157c2b085b10b5e379e6ea92c91d05371613085ce9b73157c2b08de525923ada6bdc053010935b62af85611be64b2475f41338bc617d207dc0ab015e07bc0fb8db31b46071c236808f026635b46cd85a1006e3a643da87bf0e5e02fc0d680fb1b2935b623682df0b4600d417487670f7a341e2038d9a89bf36b415f8d8c85d3168c01a8238826716ac055828f0266362215fc509057d03ee3ef920108da0f441748dad0a1203ec15f85db1b1a0e046c442e98b561bb42af81f70aba0ff49308639073a366c93f82230bc6168401b84070d0a166c2fa87b70b5a1874160c7150b9105ce1bd82508267121467b40af9ada341c1748ea702e635ec01b84df058202e405785a9051e101c70a87b51d76178c2d592010fbe3b442fd84450af212142668db91de604cc25f4d079b7235b475385a902e635ec01b82c10272341a6b6cd6d05d2) (q (ReplayFast.packedGroup 6 0x7f42ad81ef1b8d04f601984091bce10b460b85c30a06168401d84050f761fc43df87431be62c4c6f98bc300a600cc175813c9be704646b68d9c827b04f46f98e2f09ba14026f9c4cd1ada38cc00881a9010604446a64de7982e140c2d08de71b0638c26f3cc171786170c02985030066168401d84050f6e1c543da91fb0aba158474f863b1dda048458982df05e60bdc7298e6f088a0c643c5868504a60b6416b8587281e0a5c00f838108be089c706882d1d91371e342844502fe291a6cec121023e38ba6c1c11f1b0536060a2813d05be046408f8d6d1c5e18ec16c82f30632393a6b6c55f0aba35ae31c84ca982f2f0c2e180330812157c2ae8163182e18e4265801100a6354260bc5c30a06168401d84050f6e1c545e18d6b1dda04846b68163030617242e6868506ba394c6848dcf1ae2305c7374d6d9ad6058c26885c30a06168401d84050f6a480430e8bc3006634246b88edd08e216ac3ac85f51d921754a334d6b82c6170c2818033178610242ad89491ada13747778d091ad610b476c84711b02323c2a78abc9adb00cc204855b0abe10b464e49498a5e13422e1c5030066168401d84050f7e1da43a184090866170c4a4852f09a2157c2ae83fd24c235b46958e3105d638526b6c55d0c72157c265811907fa49842ad816d02d6344468782eb028606ac6c08d1506062fca4a4c5c31292133477e816b1a5925262e18033081210cc28185a1007610143db87150f7e1c9c3da855b0abe25240b58dc71a5125263e0803b0b4200cc695826d08263b722e1c1ef03fa05f401984090866156c5234503806610240fe855b03de3a7426f85030b86346a281c4df0abe15744a48e970c72132c08c80111786014c01984090b4600e42818d6d028248543b282391bce36746ad4de7803e0a3c6108e009adb2f0c02980330812058c6a8494989be3a7401984090abe137409085a30072140c4a48c171cc635b40b68e45060610b45f94d6d824200e40a0873d0fda14024a4cbc300a6356c4a48d6d1c71379631d86649bc300e490c82369bbb0a7c1c0932d0b0e0a126ecc5ab0265375e17982369bab16ac93f8dd18b1e17d2684c03f1a11373e18183769b970bac17b8e1e9a13014c6da4bc39bca375426f803d0b4235b4019855b0abe10143dd880b1a1237a45e18de11b8f137464e4bc38abe15741fe9261099a2f0a6e1c4cd0d3934266b6855b0abe3274297803d0066168420287bf0e8635b42ad855f0aba13746f083fd24c2371c26c811f0c72132c00880191a1236046c1c2eb162536068da81390cc22fd2684c11f027a058c0b580851a1135b60198d49881210b268fc00108092f0e6e38df11be5252601f8d5a8c532074937882c8a071b9437982df05f60bcc17585031be639747238e3c8a070bac17982f705be00cc2ae85610c5237547318e451c4a014c18c878b1d3e18ec16c82d704a6161c74b801f06f20e0414b845f1ba238047448163012a176c13f836f0eee1a143f985028c530bac17982f705be00e42ae85611ca637947378e3100a63a7c31d83190f16094c77682d905ae161c14b8121003e0de41c0845f1c1a3b242ed809506da09fc0b187770e821e8c09e45c382fa10cc0b58a46806700cc26f44b78abe15846f34033806636e2222c31906dd00ce0198ebf02d609b40f781fd02fa156c4fc40338066360c01f84450c52375a019c0330156111425b8e670b86161c2be81ef03ee17ec1e9854f038d00ce07d8033088a347c25b8e670b4635240c182df0606372c1359429046d12de25b8d830b8616242d18bc2896f11146eb80530b8616242c3803f022201fc2d181631bae137c3fe8039096e0bdc701828d129135262e1861d1a7d2f0e07d84b7178534fe2be85870be92f0e01c8c16896f157c2ae81190242132c75a44458ac2157c9648dd509be168401d84050f7e1d0c02a8d1f0b86162c2c4855d088a498426684cb1c4e37a4008811905d605040a1816303522f0a222c5610abe4b246ea84df0b4200ec20287b71bba1f5c2e185870afa11140888d8308e203e42fa861d0965111626f8eb5024215842af92c9030637546dc85a1007610143db87151bba1efc3a187b500aa347c2e1858d0b1616242c3857d088a360c60b8dcf0bea18742e486850d2219941818dca888b137c0909201007616841f881831d7a37642318d3f1b86176c04a8807088a12dc2848d81090637a269fc03f03fa07dc04d802905124e8c09881a50702050c17b8dce9a3f170c2c5855f0ac235b42cf8d3f1a3e4b246dc8dd50d1635b469f855f0aba137c26a803b24c24b641778e269a7f157c2ae862d0c5e3ad49308e269a3f137c6b6859f00720bec68f8dcb0d1a09ac9fc4d1f9bae014c6b68d3f24ca0bec68f82530b3e170c2c38183053e380c74180390aba15841f888070bb63abc75e84571b0611841478407268e207269fc59f1046137c17d8ee68b87170c7138d3f1b963acc16f82f51a913ace22c8e830b86389c69f8dcb04d6168c22c803d046e1d9c3de8eb31b061a4c74c8eaf0eb23ae2759c03d0b4611642ae8561080e118492d8eaf08c63aca781c12127f9170e22c8dd700a607f437982b90b860cbc12c4d0ba4ca201c16385d51a15170e22c8dd72512170c9964ee7a86636e22e1c4df0b460bac21682971bae014c14f8e030b86360c72cc03f1c73) (ReplayFast.packedGroup 6 0xfb29f4cc7909fa28e2336c66b0cd9288e2d493e890df0d0c1ad8a2290db21b41ad886eaa1b1c1c311550b8906045aa84c7070c424bec9824b7987760e945bc5507818603248fa472b851e1caaa82c1e903f2045a8c9c0b91755138e33584e2a2f3464c237846522f1464e8c984632301540e1fc842ea9df083c10589e8954353bc1d383bf154153be62983a515c5533609784d498ab1abc0c685350a1530de9d0855095cb140c61b491b833653ba440c91b11012a9657283a7077e2a92572cae5074a3152a5bc21b0dc6483a908c3b9242253328acc46b22b152d6a5394b6a86707c40fc80a923e5484629b921095232a44a1952db816a4b6a9cfc0b5094a3f429b1c063273d4a662ab866b25310eb6a5a936287570eac1d68ab4aa03150498c49458e0a25125e5c0df01ba2f2aa7fd4a9251953f610d930ea9f7083c103899aa9f3459c3459168a3b3458c8ec868d23ad43ee81a82eb21f551cea39920e882b013420a54f7807e0202940d28100d553d62a1884aa94b1bc4a528e269a4718bc691549b8dd61bc4a4d486d90de0d0c43649458dfa320248dc9450682246aa79c70507d130ee5578c3b07663202a78c5b7085553be264852ca9db18ec16c54eb81da126a63ec70518f948ce0179232990b3c5c9464c3d8b6e108a558cc8515620ecc61e4c258296052461254a9a96652a2a74c3a1076e0ee455354e79472081c55746458c761912336c66d18694e0e10583b727065332a72c099012e080aa71c059084d53862f38286a9bf0aec9b353f9a6ea4fe2a6ec0a30405536e006801701ad191632284d4a9b3152c9f054d78a624abaa6ad3c5296b47b4977490b8a8a52d2437c86f0692242aa69c52f09ad534613c842ca99f4c943e987aea99b082c1db83e8a9970d3423c54c983d213daa32c32f065a056c9294755a8ca1d52a63c4c309ed531626384490a49530e2ee85f4a983153c0e65333a5b20ecc0c59332a97f17742fb54bd805e489433454a5882e5292713c6171c4d52ee32384d4a9732a2c1df8bb8a96f52cc2cd54b5898e3b9aa59c3fd07f213ca322c22507fa19142cd48e391c2238c2cd54b18372035aa57c2cd065d52b60a98369117552ae32284d4a953057427c54a789864a12a52c4c309e5528e261921aa943086c2b5549f82aa4e82a4ec09f050d526e29681f109f5526637e83bd041e4844a4c534582964d123abc79b0ead52661de835b106d525e37e93b70772192c9085495877e2a22a49c80d255d524637186f128d9523e05a8a7ea91b0b2c917548b82be0ccaa44c6e30de21a72a43c4830bf1521602a849aa907079c29447458e8a05d2a40c5490ac551fe0f883329e1b052478644e98cd613a2a3ed357255d4a6e024929b28c50b3e18482cf079d09fe8fd827ea8f704ac1015211a4221ea220ac5b5082951e6017866900924892a3bc15f066151d601e8236a8e707a427c547183d2483aa0bd417176551be10583bf106d51b632e869c8fef1fdc3d4546b8a9e4c5a395c035287a1cac11a5469831a1d4c9575467827205c20dac381061106ce0d981d1036951963c78f0ca8c3302c1ff545f87020f3aa2ac1c307a55126382934494770d7451d544380b609625e2c30117894d161079344a7fb02649fe5441a43a0ccaa1dc1a1073950e602f92528e371c6c03753fb80b64fea979d3bd25e60352a1ac04727251dae2d886b30ed617329e6c705041e4f321e8c1a1032e0f42a19c6fd0c961a52a18c00f002e0212a13c66d02924a62a0bc4fd17554ff60db80cea7f70c7c12c53f982ee13e29f6c099036e035a9f2c7ab0cdf1e3c33753cda77e4fb41f453cb870e0a229dec1c301a94a6e94d8068a74f04a42655393806201a45bec71b08052dde5bb83b907422df25bbcb77075a2e2a9c4c09b01a54e1601f80d2a6ff08540e2537580aa109a9b8c62f023e0b1a9b5cd27080d4d9659383c714d94d6e00b82869b031c046c0534f8b424e9a9a6c2112799022627e80888b8b00f42e24e7b811a39ea349c03b0d253bfe01c8efe82a307a40a8534b89524daa8aed3f522b938e60958e389c2b168c70a534982224e8a6ebc0391bad4d1e2d585f4a64f00dc34952e18b424b8274cc0371d31492e1ee924aa64b03949ba531d8a9e4d32334c02f0cd11bde13386f6a5b30ecc9e552a98a92159293ec20b264d37be076927c97872f0c6f7529fa53e4aa449783a511494aa61d383bf111d4a7e490894707662242937c225044649b61e5926b87a606541ce52618b42100a91ec5a508094866288845c9de7168401e8ef29e2f1a049c94eed8a8a3bb2786c66d06293c262a08bfc9ddb1304773c1970a513b2602e84249d7f07c40f481c69d6b16dc2134eb380b2080a757c21501d2080a733c36704a9391e070826104ba395271cc1f703ea21ee31f82da90f321e443d859a931f082c108820f131d38c634294029c5f155c6724e278c26166a5edc53f17b5383637592029c07029428c845c9be7026c1444de7843221349e7855d269d360629886af255e4ed442281d12711305e10a80cb0309170e33086a28a070d0c1a08a5e826f04dc26f413da4b63b2209bc5030b4200cc5e18409007610143df87430ed2305c6f3842d027a3a7c31d85c3023204846c08137246e09ac72783191b8f0bfc16c45c38b4200ec20287bb0fe22f0c58982df0a0a))))) (q (q (q (ReplayFast.packedGroup 6 0xa7c14b95151a812b762ce803d08e2101cad7959b0f6a1efc30e92010ed238dc77b85f90a8615546d0881d016615242a78adc9def11f42fc4e378ab21554ada40ad815a38da6d5cda108fe36aa755c2fb000539de31782ed058538de698859d0062155c6db84050f761fc47838f00815b02b425d4e13882e10b2402c297056102b62ce803d1da63aacad7959b0ff21ed43df87690e8648040318db70db615642aa81d503c61b5440e8621103e1cdc0818869051e02b414988051c26110473b8e370702307c7674eab88de11c42318eaa9da7101497484b89d5715fc6bc8f0b1d9e11fc7784e5b8f720ffa711c5db1bfd12e631685550aae12e26bfc62d0aaa155c6bf4dbd9c4649746e94d7f8fbe12e225dce5b1b7a15542ab8eab007611c423784631afe3c3c76985e108fe3bdc09084bb0fc21eec9e04f158fe21f0a04bc097013a480a59dc5590aae2ca459c841716753c1e0b58500881b15642ab840c9cb73aac6de85590aae56e472d8f070f661eec3db87f10fae140427f84ab02c61a1478a85c71a7a0b7c1bb55b99b7a3c1c2ab87b302da3872adbc26b1bad56d60478440ab6715542ab81210975504e3e09412ab63012420755af8ab21fe43dc84acab371564acd54518c660b129cec6910ba54aae2d880470f6a51448fc939c8eab183c95593a4823b047408d811f0ea937ae6f58c8eab5b0f8433b86f897ab029c5ea55a580be56929efd3df0ac956ae10d8564ab5319d434f55a7816e523aad2c5bf084d568e33e84f8ab430ff426292cca7330e249cc54098b4e502265cccb90a6e14c456c4cb9996a32e429a8ac4ab3f190431e86f8ab3b19e437c864109f5566e3fc87b9095547b68f6837e938f29044e38065165112ce25987b98fb21ee2accc6370c6a1be2acbc209078e02cc0d854c58d6e5312acac21125d70ef41f54e5381ca4baa728ce531ca2080aac9c6730ce2166a6f9c5e31be5564630284a70c45041e1088106ab1f19ac27e8696ab1b0da4997558b8cea1a72ac4c4172482561e0fc849e8313084403281078312041a274c14b09fa13a2ac2c4172759560e010845cab030f841ba8e4680df19d427c406d80de0004036557f87924ec2abec70b0ac555ee5bf8359173155e62118c3d2aef16ec37c557584420aa26b5c4d91ad6134202cc059084955ce10883eaaae30624082417b82a605ea995c2112656040aab7c5910b0617d25fcd56f17be0ef45fc556f876a0f0c631556d87fa1342ab5c605284504269958108aad30a241544b0396c62c0c5b6544180aa020a9d5c209078e02cca34530587721c046ae93b68fa717a422b47198bbe17d214dc15f1e2e486ca1c944083a7054c1bb4145874609d43838607028a0a6c0e981d9275505163c0877f0f361e9c1bf81d1260904de09b80ae827f086c9e34003828a000c09f461f8e3208c2248c43b0c0a1bfc29886af0c3e207c3d287d30a1a076424855678242047c88c4a6b874e29aa58aca6d164e0ecc58a5565a3e6379aab1c21927a20712a7dc20d29f5531e33c94c698fb1c0c63e54af8cf652ba786c3491e1938560178e1492171adc48554a78cf2529aa3bc68128ed50e62df9438a40f0fe4903537b87c64dea9a8d37326a154be30d860f055d30aea978c2b068e0d6460c5561a2de098484a4c2b98560cfc630555f84d6097485c5417a82e282aaabc25d215d27d64fa955f2aae31a2aafc35906ba28d2aaed16704c2424aaadc4ef099d433e7e0828f219d556623a846f1f81425e84b826122e5555e1ab8a4eaaab004400c8084aaa7004c00d8084aaa345fcaa395389d6b015475a554f82ee080aaa6cb4d168a13f44fc554b9ff6473423591baaa933f6414790e2aa8f469413090a2aa8b307c242509fa13e09848ce554382ea1d263a483e4aa83014c2dc553f83e214a27f7c4691fdd54f628f81a2aa770a3c86e55398b52516e01e945aaa6f0a4c1468f8304c23e9a5bdc5c716f542a68d68261215154d684e8261230542ce8e482612165404e809826120b942b68568261237d3e2e7c582611fcd18a61478628aa670d6452f5531843a061279dcf3b04da097c85e53e9a7d231faa97cb1d166a0d0c588552d963a2cd41ad89f2a5f74beca87552b8b4601249124f3995da27ac1ad8af698773dbc1308f3895432a8461d550d963a2bbc1dd8a6ea8474c1497dd2fb2a19437e04a94229f070a4c1468f829ee33f5414790de9e3b0a3478e4f3b9e7609847b8552984be3e52a93cf87051e41da798cf1b1e530a3c7984f1b9e3609847944f3da3e622ea3aec75d04b52c7e79e837493eb27d459f835b163d3d561868f3d86320c2a799d5271e6609ac12e8f3c9e673ccc7aa552784d209b412f90988b7316e492955258b720a9c9294f3384c23ccaa91c5b12a4309849b7551584c247fa7a2c25f2a293cc67a282611e613cd6a908f6104c23cd2a90c25f04da429aa8fc7c5088522064408c8e9ed309b47b4551d98ae0d5c520551b86ea0bf4a454f37a16a3cdaa8cd09522de099c7a8551784da097c84050b584da097c85a5515808e48960179225046d1c6e20180310e3553be01d9268a9cf16a439551e1a9de539a5bcc20f06b6543a551cb7915160e8c5514ae58026008406b4a27841e291a440d1e11951140e2818ae506b6289a436c86d1101544e244894eaa23168c395550f8e0e) (ReplayFast.packedGroup 6 0x10862ac8c9901b210842608dd29be3389c24c849f08a207e4ad1859a9ba7155c64e44bb88a217ea210c5570842327225cc1f103f23834296442181b211fc21086f10dd6124c9ee84f6884303646e981f92406114c0ac847f08420fe422084bb1de212e43f087bb088212ec75289570b4a101401580289ba711fc20f83f901b2027427b86e90cf21f749018dbd88a236c64ab859a8fbb07cc24a852c88ff13d427981f90de2127a06cc5550fba25fc2ac8ccd0aae336c4c080d9013a36c423f94a52b0e13d26d8c7dd1b5f15546504dab842a06123eec7dd01b2275c65cc549099d275e2ab855519c231dc98d8cb913ad32d69e3867529911f7606c86d90ab215540ea86d50fba13dc94281e90aca4f1c297854b196a31bc5698a5319a2334c1ad83bf1ac34d641f44cb58fba32d406c84f703d2483c38686e303f2027466ed249240532d606c84f703d24aa23eec6e10de219d42b1930325c6483c29781eb04361f74901854919691f7606c86e1241e07a427a83f90ac619f433c809d0a9217843ee4cb58ab215540ed81d50daa31bc56989d31962294c6688cd306b60efc9f1938107d11f76ac1859a81b315542ab87dd19c235842ab85550fba31dc22086db03aa03643868cdd26362b6464bc3bf2a11275e2ab855526362b641df86d903aa4d7206cc5570aaa31dc2b1930325c614bc4eb8ad9077e325c06c87a924f9325e2aa855703b64f8ca408cb48fbb325c21684170ab215546698559192e11046b0842d082e155498d8ad318de1b6c0ea83bf0fba32c4a40870d2a12333a3eec559192e358421684170aaa4c6c5698c6f077e1f7410e89d303b61b5405a8537177d1f762ac84170aaa4c6c5698c6f0db207542b2852f0fba334a651c5590aaa155c0f481eb256a330c20c8617093d325e6b0809d1b56328c2a485630aca1b8437181e907fa15642aa85571936325c4a984c309f2480c20f8d58994735846d583fd013a15642aa85571b5e1b8c3868ca31936325c4a984c3093a127c20f87329b5f35842b1930325c614bc6ccc55503b61b5462e8ca7191a2aec4e583bf016a2efa651cca31b3232326d5c1eb0aca483c38685491aff15642aa8d7f192e32340768d998952272a6bfc555194535862aa8ca10aaa25fc2ac8ccd0aae336c1fe809d08fe529424c849f03f202846b08d6f8bc211726b0d5a324821bc433c84991ab3112c2cd4d418932126c3788d3b83f213ea68cc49909361bac93945278a4a149c3759336999306849a04add9d9e118c75247f3a936126235bc6b70d76166a3f7c60f24051f66076849e8f8b1bc424984fa8a7700dc20344ab853e50e2220c4410956120c26c44ab8882118425d859f09561f143f98adc8957110423084bb0b3e11f42558e9b0a7635ba255c4410bc2118425d809d0ab235843f787d91bea12aa56ec4610b3e155424285430a921f1469d840d194211fc74047c59d3635bc3e28ec68feb15642ab8cc92afa33123f9cf151ac11f761df935c8e6717842cd44418e6611023e2c0371c6e1f1420347338976027439984631776167c01e8add1d8d1f6e3f688248fab189437c47338976167c2ac85f90c3a1cca3e3c5590aaa02542ed84468963044421b447f8ab215542ab8cdb082e3332220c4bb1d3636642cf803905f635843f587f50fda1f043b48825081a56dc11b8df11d02390c1308dbc887f1f5c3e340ad8e12562a04ec4bb015a136421f8ea5013a35642338e8708c215fc2ac85f90c3a1fcc23f80b7051e12c46ff87d5014e48646bf8e94813b3a942308559013a39840e193bd0bf203e430e84b10fba1da40888d1907a60b7c70a409d88c20be42208d190ab2155439f808b013a026c6cc8e871bfe00e42ed881b244e111a220cea50afe16742ac855504da38543af876124021f7c38a84411d0e1f6c25485cd0ae616c42238dd3012a1ff46ff47db9d4a38543af920104da15fc2ce85590aaa3d149128dd3000a1ff47118446887f136405684bb087e39846a087db1ab1350621f8e611d4a36c43f9c7670fe6358474d47db9d4a15fc2ce84830fb60a342fc8dff0c3a026c9d487fd0e7e0a5c6e98d190ed709843b547db8ab2155c5cf8b8d1c262e7221fc5590aae10fc3ed8d5909064ef45cf8b8d173a17e459dc4171bdd1f6e2ac847f0ebe1d9c90087db0956187471b85f908fa3a1a23fc81d1b3110fe7528559087e3a1c23e85f90c3a12ac3ea87c10fbe103474084411ab20a3c6ff80a71842374c1308b3a888315fc23f443f8afe15642aa8d411c6e10fc2208d590bb6022c2418dff050e4ef415585f89a8315643e387d7095a35042554da184d6515a23fc47f09723a526b0c55719f5351e24082c1813a034a056c4bb015a0b042ce8d4708de00f477d8add8aae1a2c56e84049a8f56bcacd8d4181f24b9229dc037080e1eec40085551df614ec0d48dae9a77155c34583ff15bb38ac27f47339cb612aa160c0ad09762b746a0846308c2167401e8ed30afe17e430e8d47058203540d28dab05f600f42ac81d503be078c20285c50f7e1edc3a187690e2a1f5c75595b71c2a172425881030d161cca160c59d007a34ec17d84050b8a35bc3db868b0581351e30e859d007a156407c84b10fae1edc2024d418b3a00f4203959b0f6a18748fc92010bf215fc2ac8555090611f46b08441000a022c04a8d47050e)) (q (ReplayFast.packedGroup 6 0x1d4c20e849715aa25bc4b681d50daa10dc0b8819f0342066c624802900f213444ea852f0a8632cc96d8cd882e3155c2ac81ff198a1fcc2aa8ccd02e2531c26080d912de25b43a9841b0d6e02740efc7330a5905c62ac81ff0aae33143f98555199a130490d8c310c2e03644b7896d0ea6106c35b849715aa027432386d903aa077c36a81f10a5214b4297843719b2018c36288410e8e05c409c8c010cb61cca3f9c55903fe32623a9c55903fe10b464c4617868a2d02295c15524cd125e0ff85590aaa33342ab8cc50a56125c624452b8ab207fc6388cd9013a191c36c81d50daa0e9c25dcd5d0d8d125e35f8eec88ff1adc399852a88a31d4c36441ff81b207fc37084512966185c64b8cc70fe611fc37186df098236f424b44518c2e07fc4eb80d903fe114430b84bb2685114606c85570fe625d44bb861708fe07fc37186df013a133424b84510b36327420c842c93af150c9b0497186b60efc4a9cecd29e51fce30b8bdb03fe1c3404e853d19f24d0a3eec3bf0c411f162a495aa8c2f07fc2aa85570c2e336c6638ca08c2f15542ab86171936185c04e85ab0aae15544b8897303fe11fc37189d7255215246518d5927bd185e04e85ab03fe331c2aa89530dc252cc23f86e30c2e15249ef8565089607ac6bc859a8c2f07fc663870d0dc635fc66e45278a924cf225cc4b906b60d0c51244b9946e0d2460d447f83fe11fc38584b9013a18ec37086470db215540ea86d50aae149c6708c7719be185cad5852f0f8a188419a8343267e30ca3e2c5550aae0e7c1df83a715b2479c62546218d924d5ca7946178aae155466f8c7714ae396c30b85570aaa338404e81d503be196c98d8c0515b24edc21b813926c61eaa30bc5570aaa326a293c1ff08fe1c3404e86390dc213dc0f485650b1e02742a48b4488ff12e42aa81ff0dc21b8c04e86390aae336c293847e8973027431c81ff0dc61b7c24b844909724f5c2948ee703e216046fa809d0cb6155ca638ce7196e2b6c6038537078a0f3473844b983fe1b7c371809d0c72125c224852f0a7a151432d86570972490ca538cc7191e32b404e86470daa287462f8abd24222fd225cc6d903b607542ab8ce7196e2b6c6038ce5078a4a544228751232606c224bc4990fba480a23fcd3b093d07fe04e8d990c2e07fc31c863508fe350420b8daf097213da23fc09d03fe18e430b85530842124c23f41ff813a16ac30b84970c4236642a981ff098211fc20b89568c430ff41fd83f90fe507fe7138c971be21adc2cd8451240607fc70986f8892f125c30b8d99013a1554266852708fd125e30b8d99013a15542a9849712fe18843e2841f0926108439947c59b32125c2aa842d194118866cc8555092e25fc4c08617013a03643108d41093218e471346219b32125c2aa86170a4f105c65044978c2e125c2608526892f185c6cc862103e6125c9c68e0c8c4311242288617013a35e431086370f8a242e2c285fa8f8b1ccc04e46218c2e02742a984c10a5207c40fa87c52b3216ac30b849f082e35e422883fb1b3236c230bcd990aae339c3108d990aae25d44bb855519b602744858ce30c2e3464a6284490b56389c99b8e369a3336642ab890b19c632dc25489d901da37fc6cc85571216155466d809d19f311445a2c5ab0be5185e2aa855719b6185c5a28449196e12a464e89d908321f625a2c5550aae336c7178d18921718846cc855712ea25dc2aa8cdb013a16ac5a28adb1216065c71b8e6119f2161c04e8e818b5617ea730c60f0aae07ac717849e9c6f1adc2cd84510a5533e698e9350968b02742d586211b32155c67c8b45284a155c4ba89770aaa336c7388537196e4b3c22481f31a3214ac35b8e2f883232725a2c557013a36642aa8cdb0c1e06945a285ab0c4225d44bb930b261a11449dd859a8c4336642ab855519b615146738adb0c4233e61e38baa8c4302746cc85570aaa336c2a2862115b6150c65b8ce70a5e191c36c81db0daa1b24422875127c627640768e36968b155c56d8ce70aaa336c2a9865b0c6a5664603923b078a0f3467c46219b32155c2aa8cdb0a8632dc673809d0a5e191c36c86d519c612a436289d9108603b440b8dff168a1884717865d2491188636d86d50b8e18826ccc5631b3214f42a489d69b33398407c85630a5e483c97181e903d64c2429e85491b3139862b1809d0aaa133429e847f2606105c4e54e5b8aaa155c63b835b14ad390e0d086bf0731357642387b107d50fa66ae83e89c6f183c90185ab08fa2eea711cc8f139a12a46544e138dd213b43ee4e0d83fe07e42a986f91c1a0fe420f8417013a255c2d586b69c1b13ec28e84989bff480c06c860f297d35e630b841f093d1cce1fd85ab0e651086acc86390c6a07ec27b40d98b56027606c84211af2027421080d90dc214f49d081e90ac9331e37186e12b11325e2c4858d083e37c2220c53d0ac9027621080d908821b6c2ac81d50aae0274636853d0ac64c7c665870d15a2325c663409d8842036404e8bdb0a7a158c9a18df58e1a49226bcc53d0ac5108626a8d7901b202742ab83fd084213044ba84c71c4e126456ec51109b110861fe8d7908420364220809d0aae105c20c89750d6e131c713859b08a2480c0f9852b0a862b7465b4dd3833600a26bcc5590aae331406c84410982133c2a18cb31d4a2b7423892511af1) (q (ReplayFast.packedGroup 6 0xbdc8894a37a0ae0b9c8194a258cee5632084c211077602cc0844a1d83160ecc0d84a198a6a51a24ebc26d28f12656941866492eb2a4ca7483ab153d25c623e85fa902f1eb440b959092d304dcacc49538abe4dda485c63f05b9234e2539422919f136490c84d4919b0a94929479d89e210aa3cdc38305b91e462d38cfe8f0707b40fd817c8f0307c41cc47718e02063429a8bbe859b19ec1988333059a0dda1bfc26304ce1a5a14cc6ff25dd075e11e81d683bb0954129858726b5075e1d886b104ea075c0ec81dd06fe1e7418b42838506027ca6e41d7876209d435882990f061e043c7879b03ae0c5a138d3bf04e21dc43c848758cee1a92439c87510e600a2464c8c92996293a464c34f06b6286245ac12528a108ce2d1823291533e3c2318f8c903b11c42358ec08ffb164c48547f58fea3ef47e084631f7d1fd63fa914908ce451a3fac47122b11fce2388037080e304c05d47dd8ec612123c4c5a90b4645423bac35914751d4e531835719051c4621d8d808dcf46248cc848923211b6624484b88d8b164c2c285f28c3f16442c185f28c2f088caba43f7a43647c215ecf17287251da121c3e30e1a184437c424187c2055ca3d823f8cee0cba118d37d0389048e1308efe80cf0f8409186c504620244a2c80351b2e08fc710943f05f6019c5b0423f81c20f84175823f16c20af415d823d0486233430f423f87c20f8c5aa82bb16ad08c604882df006a08c4a278238846308c4710823f023e365a11fc75f006a51641f08241119e0f8c5ab80e10e2208fc57542418462388409180e107c60af41888e4107ee397c1818d9701223aa401c9459103a1d7c12088c9047a22a2120c0e107c61c44121824115cd0fde30b81228463365c1f082df00ce2bac3ba80e080cf03843ba83e107be50ac74983f701c2019c01a945902420f8c118875f0e22090c573412381c20f7c1f083e30db2365c048803928b2048c5ac88d3047a090c37382df04621d7c388811f02423884a158e928dcf02440918d9707be2d8c17586e68db30f7c1f08b6f0d8b0244091c0ab2842048a30bc37b284237f22a0c5b10b99125e1078211132911fe0a983e10d0251dc37c833306ca0e4471c42c58b620c4413285cf101e47e4932824b000e0b121facc13080103ee07d8ea087e3156c2af8561198904d62448b2a81f716a401e813501f615742b0847f046a1d9c3de840708c2496c77084631d9504d607d8d75006a11fc09a8ea087ab122426e8c94826b35d401a80fb0b5208d43b387bd264e3b2c20384611af903ee1fa8ea107e200f42d484971a5a185c76581351aea03ec047846b07aa100c97b8047026d04d609a93a9052e185c76584971a5a3a842d4829f1bd23b8423184030f6a47e435980ae826b185c76584971a5a3a842d4803d07e2157c2b08e0f012a176c77084630972100c24487b50f7e3ae439392c91bd21504023844100d61c4409a8db28c2f0fd475d8e0f051e2ef46ba4497892e3ae422c85870c2e3b2c75e8ebb1aea0a3c707461787ea125c75c8137015e098477084590b5a1624750803d08c61104768934e8acb1a1493f44979d4200f41fa80af026e01342b28e0f051e35d45de84968acb0fd409b804d015e3a8401e8ebb092f3b2c7708463091218c4916878887eb3c441fa8e0f051e35d424b82fb09bd125e707855d09ce3b2c2ed80951dc2157c2b084971bd24b2475c84891d4212e6231951f0ff1125e2ae84e71d963b842a08ea10883118ca9c43f59e2211042d38ebb1d96125c6d983d500720bec1fa8d750bc63a8499387b50f7e49943b484b9046e20fc6f4854184c202ba25cc37907020b1c71943f59e2236cc17d83d5092e3aec76583f50882169c04d84b91c6615942a08d0a8acb026c17d80390b4e1cec3af82370c2e15943fe8de88c2f169c17d80390ebe08dc39d809b07aa161c2b28de9053e4cb469688b51df9159601c83d504be34b492293488973026c17d80391d763b2c1fa84410b4e3a7c1c08eef05120a0c2ea829f1bd21504403873b0ebe487c11b81a504be12e22a0c183015d14a63da92651ced12e69a48d2c892f3c4473982931aea026c6108de9015e098426f82f90882169c1ea8039046e37843b283c724610f56090811f07a911fe0578261026e3c442208db305f650243458efc888318bc31683d59c663a7c77741ff8b4609b4334936d07a9077e33a84f283b7197432b859a82e30c0c0bf40d9860248ba04ec0d903fe027432386d90ab215540ed81d50daa155c0b88cc318de077c6698441241e4f1c3708cd10a5e31bc323931b099a486c569928509721f72220c21715a608744e9852f077e11442a480b51961077e2ac81ff0aaa0364637809d0c8e1b640ea86d52b564c7c2b18a5315a61c2c668897119a505c604e85ab01b211fc0ff85590aae077c220817103d2086c24b8ad1256a2ae224bc4c101b207fc04e86470db215640ea86d50aae31b46658a51077e14f43fa835b12a5077e06c809d03be18dc31c853d2906159223fc541263d077e06c81ff0ab2155c0b881df098225a20efc09d01b205c41fe844103ce14f423f41718882079c29e85290dbe158a06cc0d903fe15642aa8ccd12de25b42ab8cc50ea61fcc20d86b7083a0274260843702e22954a53807b03be066e0cf8dd282e3155c2ac81ff198a1fcc2aa8ccd0982) (ReplayFast.packedGroup 6 0x2c34285950b06049616f8664809b00f42d48244801755b41fe822f05ca08b427080230b220fbc2c583f907f6002c8d791b32386471c09285a70ca2208c93288b5058e0c3c1bc9289051242bc87485b50591002e2d4803d07fa0b9411684e1004616441f7858b07f20fec02691af2366470c8e381250ca2208c4159265116a0b1c187837925120a24857800b21d101361fe82e5080a1ed43df926500990b96319862f23bd013611684e1004616441f7858b07f20fec1fe926923aa477c8e58125116a0b1c187837925120a2485d90f90017013404a800a845f08bc172866107f210b44ad42e587fa0b9481f916b024a45342d4822d28a60b941fc915507f6456c11684e1255a1fec35388fc845f08bc188c5a30b524712117c22d045e047c15f830308f20f4c9e98904857f138415f917f06220444a2992ac86230fec8c8917f11b6008c2c88fd51ee22f3467f42bf91b6138400e85830046164400a83f905260a3415f8fa3050e17d41558e16857f138401182be845f236c2708023045e0c0c82882931efe0afe241873e845f0fe421688f8845b236c1fc822d044e08bc175905b20c241b4679940e848b11a412282be85cb0b84172955f003a162c12c82b909c200541fc8877003a162c12c833509c200541fc8849267e1b8470b821900fa483c65542e58f0e0ae4270801d002a0fe417283110eda16644618877a52e3542188cdd311850b96172830f0622166485d88c30cc222b23b6c3fd216e16a445a876d28e91e1e3c3830f06221664857478792960ae4270801d002a230c4589297255a21dc04242e585ca341c6f08599061e37a43c391c49bd30ff48ee47878b4a18bc3c34de19bc20b943178de88f0f1e1c45a4de9aaae236c11492689bc3191c19a86a31185374e19a82b904760c444588d3b8cee0cb2683c647066a1a8c13588c299ff023c01b83ef07f20ff48d0918920a2428c349812125f12df671f83fe92a306541ca494b84d647124a1c37b2a9646cc2338fe291b7236c49fc4611277160c2c885fa926f341c67f48db91b61f442ca85830b22162c4714933803a00541fc83691aa1248e1fe854f09a123662a784ce91730c0c26a487787f646cc1fc91af09c21fec03e8877091246ea3c0c931050d1a56165832d06561ba43c044e1aa0613842cc869511b222e4475c25f2171236613688b88d2b540c61d88b889c3540c45c869509c221c61358f6e89c30fe47b3950307fa0a2c4a88f6d09c223647a8836506ce1d3c438895b041e1c146014695aa060fe41fe828b12a22364475892306ca0d9c3a7887112b6083c382866b07da1eac41794bb0d29248ea8188eb11720fe41fd915b22aa54649658d750d4e253a475c26911712366a8188f91172089c46c489396fa01aa42bc6e90dbe1a823fdc3f907f653aa3a7c94b127e1d3c4498d3b0e9e224c2a5874f11262ff430f474f927e1d3c3e8c5492ad91d3e30f893f1a8224dc3e8874f10ae14f49f0474f87fa0fec49f861f1a8224dc3e88cc9124624c447580e5126614dc10480b5094a1d3a3e8c93b126614dc49888eb0876209c3fd87d1264a129425188571372250a6a0c3f907f63502498d56f055624c251bca3b146d370619082589b7b09b4a944db387f20ff40a4814b122e36c614589769b5f4ab4a814a1d9e3a3c823a7c74f016a28726ccc3f907fa365e0aa84f49aff19d4a59493187f235fc21889309aff007400a80831afb0fe42164d758c360fe41fd80f7094135660f881e90391350630784989a774e1cab74d2d859608fa68ed04b20a614248274d1986d22daa0dac1b50619342e10993b29a0f0efc4ba4cff92ea53a4a0e4cf9a2d20bc48cf4ce38022003c0dd81a299c311f490143ad87660eb23dcc7b9095d0f461e8838b24f1337e165837699bb16ec3408afa99b30e9c9774cd380ee5592668c5bb0cea2bea666c5130d81332e28e84d69987183c75a4b0f869a0cec58745dd8bba177c37c4cb186aa2c12651c5a9286d25c62f08c950b5618e44b884d0992f45e48cd917b08ea3f4264ac8cf190711f426c4ab1a4120fda551caa3156131de0cb86c098db2ae4625c12f243531261798b5698671bc437186a488ab03c422a4c3187c603bc052820298371c542a04c158b7619d4215453b88e214ea609c0371829301633b833297d7154428884d49237246c2a84be7890249425f2c4a518e12f8e1fc841b2946166a5a0c4a516812ef601d840696df459c2388fc696c316842d8936a86f72d841bd46398c721cca5b1c29728712d86231846b1ff50dee8e684711fe500261bd800904f9115622a920296b311f49244b578b525112394c037011a02f4394872f23f61efc13d856f080d0fd61fa80bc8e8b13f40a5874509d12d5630794f0892303b43f7427180fa285458282ab17d609c45aa847906ee171c1ae916f09fa2fa45f2821d2552490cac28be117de2f9c5f184a3092109c611d82ab179e09c423c8b559a1a2fa2138c07d142a2c141a2806317d6171c1384ae7868e2f3a56cc1db2b152b560a99442858b18bc17282c495a74b7c0014ad195de26bc0328a0695731a04a454a939a0e4982531c4170fb1295e2d88d1c94a705bca0a4a51808e29421fbc3f7259129461318dc0949f569c4d745ed814e17b414347c39c321f0a3e9c5170fa528ee17682f905f6409a51bca3705d6)))) (q (q (ReplayFast.packedGroup 6 0xc461fc83fd09ea07a4a5986e1028e008c9078959269210ba15dc74f07de0aec228852f0f0e151495b88ff0c8e0c42228c97d12ee22641df87010b22162c2c1859507de21e41078147113202ac29e8a1912e50aee1f789770a960aec4be43ef92ee114447f813f12f6051c055852f12fa0fbc1dc864b069e1c141fd83fd04164e0c3108187031a1aa4296897288a3051c055852f12ee1e1c29e92b70a9625ec4be89730c8e2264382818d0d5e082c1df84508d27084c0e2861f83e205fa303c5051c56100215dc5950b0616442c5887911320aec4bd4147828e0c521eec3d707ba24c447945998c0a181c122c96f1aea23ca0a3cd7d028e15244a64147828e12f4a508244897b118430f42458b3212842a4894d0a7a26e46a08955048a253c42c843b016a12f22ccc5490c3d12f61fc83fb07fa3fac26e8ff089430fe44dc84a08517153c44f4147828e0a2c42481468517366443f852f0516262c2ca85830b22162c95b88e30e9e191ca4c428b9afe261a122c54b1129051e0a3824512f625dc4be86fd073e152c2a4853d113225744b9886d10b6082405a8a18828f1d3c1458899048a25ec4be81470a5e12f44b9853d12ed12f638282b9097a51bc19a834f060a23fa25ec3bf28f90aee1df87050a5e0d6c4bb946f0a7a1ea4a498972848b0a2c44c81470a5e1d3c4be82b90b2a160c2c8858b077e1e1c47f824512224a5c43c8139276e4e0434942458e020efc1fd83fd05760cdc493946f19921ebc3d489730ea2203435781af05de1b220a3c1470b32091425e428b8a9625da122c5990eda091444f854f12c5091612285990eda0a2c44f87810b2a160c2c8858b130e262c3c389050786238a3c3c661256d1e0627e887f1316084c0e28195125a0e9c3a7476d8a92152c3b6886509fa228c44a8d0d1b5d1666415859910d609143c38793006e0a2c20087bf0e861e0427e86850a5e152429e896712be1bf40c6885290571e042cc886b09fa20ac43b8863110521de230876c9057152443189668f03166443582450b2a160c2c8858b10560a2c43b87810782238a43bc5950b0616442c580b911c50a2e145878708d61e4a415c82b031a13f4342852f13161bf443b87870f2600dc20087bf0e86214e35785950b064adc42986470cca1b2416f884502821e94090850a90ef16542c185910b160f1c471486b828e09144bb897d0a922574435885b10db26e430f486b90d625e49a58d57126223b2435c86d10d615244ae486d878e2372435cd41273e25aa2ccc147048a0fec18a859912f61c2c2a4853d12ba25f44b9886310d625ac21d93391f9e25e405a89b910b521ae6ba93031a8223b442d934b12f1218e1df874e8b33166418a85490e9e0efc1db8967131a1c2c3c09303016a218a2ccc315028e0914013801d0046005414587870f2611ac2a4853d12ca259c4af92b70c8e198447d8853027221cc10d874f1a32243c19b859890a70fe41fe904909ba413a3c0c0230b220ff43c084dd1fc21d741dd828d12620a1c7d04781804616441fc8fdb0eba0a341dd87811f351e4e1fc83fd0f2520ae1fc83fb07fa26046648543125a258c4c583b305161e1c2358793a2fa13748bb478d80fa540a3c3c3f907fa3f3426e8fd289434ab4217431587f210b44ac428b87f20fec1fe918509ba463a0a3c1471afe0fe41fe84f5296607a4370920f130d051e12288492966199c1fc83fd051635fc6cc84f503d221b40a38787062a1e343d3879303f20fec37884a103e21ba4296887f130225bc0e2889f040e0634415924b11e52126a5986e107f20ff4a3884f490571fa449848278876209a3c3c3f907fa13d40f494b30dc20a2c48b856b26064b8c2a4891910a62234487891f1aae4d2c49888e68edb086c2b5861e8d4f43541478fc88d270fec1fe92c5035e249c66489728b6b1c041f341af841606340d745998a5e0fa442088470f1e1ec49b3946f097b25dc1f7c54b11310fa635787010d910c462ca85830b22162c43c897312fa1abc9824245848a0b7c16483d284fb023c14785db04f90b96047846b051e176c13e922b0ff10b262a7893a848b091495b42bf81662efa122c39f0a5e1654013858307f60ff432382c90cca242412282d905b6332448086af057e0cd41b4886b0e9e1c0410783e8857f19dc2c185911a6a17d2122c2bf04890b26181830104890afe2ca801d0b06162c1fe83030cca35fc47f82c909ba44648958d3d04da09847a482bf21150b2600e858b07f244548918d3d04da09847a39089057f24cc12c424587fa091415f84dd05923eb481490fd006a559c781873b242a1f7c3b284bd0ae256dc88e42c9848a0afc011803d059240947ba875d16ae0a3c12e901b18424032164c4dd004604842d4875d080a2c4c3da816d0f823ea491a828f210a308485f42bf87f20fec890911520563ebc87f803d0b521a4c93d8f02848b008c1fe91191f6640bc8818c490eba0974147908b18424312117c293051a3e8a116c48301ad002eab6822d0016160c2c885fb0906160c2c888db0bea3504270801d004600541fc83fb085a08bc1438245051e3fb47f995131ff5091686890e921ee09ac5ab422f8556020a092c1f70df1002e00586850b2a160c092800b0d0a16542c186652ada236c2c1859106060c4411790510bf60a4c2418f7e845f55b408f82be845b) (ReplayFast.packedGroup 6 0x10e424888968f271e1c41887710d9200543c9893912521c04a6a47938f0e20c43b886c9002a1abc0c68793124209d49e287a10f3e1e643a887a50f0a20ecacb850d0532215421c894109221eb672689348f2720c43d687708f0f20c43b882250446009c1ca8793032a1e1c42389130ff6222a424c8491139211e3c387710e020894111839503ce0e5c36f86a9032a009c418886126ba1b2c1058847110a1ec419f85b490c31c0429785690c961ea4406889d0d96212629a897e8f0f1e1c1128223072a065457281e7072e1b7c241856912791e1e41886c90f0e22ca418c7710d92089411183bd078e21244a888908ee31b241128223128e1dc41d183bb125e254445247718d92005411188c5106208f448e8793125e09d43b84831918a20c443086c90442088c83c828f1f12044479a4831802a0a5c418484f8e0255cc93e884e90db08949e1859090d7027473548658e1a4c42431c015052e0ab242fc7d90fb91b2647086c9002a0a5c44382ad002a0a5ca6c82ae90b3305c3fe464b844a08841f583e7041e0cd445f864b10f91b2647088e510b2069494f8015052e089446a88d10e0249f435887af0f4e1ea43a88799101a4b643ca82ad27c214bc96286c905de191c18588ca90bb1c34a40485991ca08941118395032a2164443485b8ad6154242cc859077e235242cc22504460e540ca802711aa237c44387fb8a6a1eb61058d448f2708941108223072e0e54374947e8e6b0054110822304ea0ec483c464b867e4af448a4617aabe558200ac0150c2e22fa00ac6170c961e4c00a87ad12da238449e82110e6a088485a92388f5b192c3ca82ab0c2e217200ac64b0f2a0aac30b885d0c2e238449e88590c961e4c3ca82210c22088c15480db0c2e25b42528961002a24f410888e10f5e1cdc3d6887d00ca3ca408147ad8c961e4c3ca82ab0c2e25b42528961002a238401080130f5a033c44e80b30ff51eb632587930f2a08843088223055207e430b896d094a258493380158f2a192c11082230c2e24f41088611055207e40f581f301b60aac00d801300c601fc3d6854f28d607240bf80ab073e0cd400a81028f5b192c11082230c2e24f447086110552036c44e88690e6b1cd43d688599312214e38095948f2b16142c985f48d8b132c26946178c961b143ca80eb0c2e1b8c988410781be041a428c2112a1d212646a8947076224823cac64b0d8a0adc11082230c221c3415481eb261d1b16325822104461e54362482b851e43c23fdc2210fa336f478d428b84220a2a3cac611055207ac2b5418986ae06223c9c0f70c36185a325c7fd11e2192c2c28593270e17d23c6c54f09b11d3e29a8d448c97222447a864b079e009c47788e90e9e14d46a288e9041623c499088888c970084009878d0f26033c3258ae48f271d3c46387871155192e47888e90f1a2224105874f0b0a164c32588f50bea35149f0853f11dd1e362c285930bea1ff49c388f08f0f08843c08f8904c23f623c0c22104460a3c83c877184c2438a3b6d53b1fa11d3e46388e9077a23d238ec2250df746ac176910e8dbb14d41f446d1810a3cca367c28f20391b361478fb88ccb089418440278342009a325c21d0df5166630a82a8820f1c140834595803a1a8c33b836c8b231b3c36886cc8b170b441ce458380160444ab1454d87320e542f58ea68a970a7c15744fb995a2af429a8ca089c316c42d18dc4897b19cc2e044a183d607cc9cb445187722b3a1fec5511ad50fee7e8919b035241321fcc20b04122702013c22504461afc1ce4023931e0f9200ac73500290076384869c802b1eb41f2400b8016009c00e80151afa020c270400b801634344ac878d10fe008c0b1801d002a35f404243ef8f2a1d8218ac3d7031a1c72164c677066109168a78fc483a307448f640d7841e543a005c5950b06002c33292b681030d441ae84788047009c270400b8b0616441fe800b09a215242fd400b8102009c1fe898b01ae227c27088db09aa0f1c005807d12b1002e013800b11b6227c011801510be033c0598fd506023ed206bc2c92ad9020649d808101ae248c44f408181ae0204ab740d187924932040c70d010226e497188508103034407c8027003a005404084e081af035c4c587d1127e259a06bc93f01ae21fc4c38963048a217c1f788f30ff625bc072860906290fbe122885f0dfa0fe41fd83fd1aea24c44b783bf07ba15643d387a9101a0aac4c1859907de260466485430a4a24b49b986e927de07c427d866b12ed0fbe29a92ae848b36cc01383f9048a0c542cc89831a8225bc30488f312620efc1ad944900c610c44ac43dd86b651ba18ac6fd040e36cc1ee83f907f60ff418a89810a864dcc292818703e21ba435484fb253225da18ac6fd040e36cc1ee83f907fa1554357818d03ca509c36e89170cd636c2122c0df01ba091206bc1a50046005418a80d7019e15249f0956e862b160c2c883fb0bf6152424242bb8b8e563a145c60511a5009eab680270629051e06f933a81a352842504027828e009c4dc8023002a15240684027897a009a068c54b01a1009e013854b0a92051c01180151a1a0342013c54b004e15244b2402785160aec0a384fd0a92009a188c3bf0ee1009e013801d0046005406888730f1a2532145c3110a9625641fc842f0516051c011873e85170c440d2854d0515)) (q (ReplayFast.packedGroup 6 0x23be2e78e6500d5229e01388a691d310ac21645478a8e065c47448ed80ba3aca3e7c53527551cc6059933a8da70854065854f087723440e3410581be084405b93530876041436987cf0e6123a610a92b291cf03d401448e586ca2daa471c21303e20714470c0c1018e1dca3ffc18d077e4b9c3fb87ff02da4b023fbc18d25ce1fdca3748dfa8724824ad240018002001c0a048dd804e22ca23fc1f708fd174e37f92ae8ba314f42b481e9274115b62e9856d0ba100b60168cf08b6f16dcabb48db869e2a449f8400b8016334a46ac00b15b1076e00581da8d6f002c35b419b8016066a118c00b0461234e005925691a3002c9be48cb8016564a463c00b2ac5230e0058f3c9173002ca8348b1801650ca456c00b1c4d22ae0058de6914b002c9e748a380164f42450c00b27a9227e00593ae913b002c94841518016054244dc00b257d2266005920a8ff7002c8fa4773801647ca0aec00b02b900a600580288b37002c2cd46d19b0a11e22cbc47d1aed164e32085130995161627e850c804f218c0098585004e005414b8593055d009e0a2839f0792009c44388e511be1fec46a4593828a075c1e7422d84c2410a00dc22504420d9495e401390c6005414b81450b260abc0eb80210026006c2c28303045a136200dc015052e164c157801b0b0a0d944318597047a26e448a4597802a0a5c0a28593055e161443181d70606006c0b182290ee6089411082230b2e0a3c83a900b1a5e420a2cbc22504423dcc7c28d2f1f2d164e4318221113204447994585802a0a5c0a282af055a075c1e94299a68e1a8a012c015052e0894110858d0446164a00dc01b002a0a5c1568025055d006e00d822100260a64799889b00fd0a6600a8297055a005414b8585055e0a641bb458587a60512286c20f2a85009628681d7028a0f3c01389b909a215440128585022222e444c4025803608842c68013004a3ccc0428625111a5342012c1450b2e009418187708b270caca3281f10dd20e72286c7fd03ae05141e780270b2e0094265850d043204542c2c221044a2ae40a28f330606164a286c1d7028a0f3c0138597004a132c2af84b507be26e4112850d0a5e133418486d102aa4f6c0868203030e24f44c485850f5e1e94973897e8da308841128597004a132c55c8593815a0dd2286c145079e009c2c9850d0cc21362286c221044a2ae41ba801b00420884009850d0da1164e26c815502e1143621b842d0222105c3ee41d78b2e009400d80210b26004c10a850d03ae02143fe80cb0a9e121408684d1038e3afc28f84cb2612117a14cc50d02220a6410a889d038d100601b8400913b153c3fe46c581c22f0c10142998532143444d81450b2e00942c981950376065c3608885060602b4362489b82222262448c6751a69075e286811103ae26e414c822711320dac48141d78a1a01f414c82250442075c95e8111112122661108223113209ac12e8f95051e420244cc2210446225e44a828f20ee098486948959f0e09847e34891802a08841118c2b121a08f4a9341d78ffa051428681770c960f241b289b9066a165c2c980cb28d6065c0eb86c110b31894313812483af0a64333892b002a26240eb8914824b07d4092464b844a08841b7864b1109143628688592a0a499a42cc145003608842c688911e66225c42c87fd0196541444c836d060602b444a4899844a088460248979122216411082251e660dd455c858d00362256215843091231ff49c389568c8b1604322488f84220fb236ec3bf0db916d61de85b4904f14c4413488d81da3382445c0e112d1098e13192aa8843157c21048898b463682442d26f0289220e38594808b1706642c5487f807a488a43ec3671a591e762dd879c8f3704ac3cd4791806a1e4243cc5a32b6d090e2ad824290ef120c9de487381364e6222ac61308a921b604e8da690c302747474855813a3492427c09d1dc9212604e8ede908f02746ed483b813a392a418c09d1c151eb604e8d668f430274761479f813a3b5a3ccc09d1dd11e4e04e8eb08f0f027476d478580160a5c00a92cc80971554025478187b6509a3b8d4f509b11cd638092108c8b1624322471d84da52f2364c35b28910eae136952a87430e841d546b186824f32325c6e9066516160a2839f0e02192a286c0cb0ff90a669c588e083a303b4901418b844a08840a4814b115e2ae445e4145802a0a5c15681450a5e062c9f0879483171e1c3648015127a24ac13a87950ee2062c0a288490ffa1e1c41886c9002a1c0432587a70efe1e6472692fd124a4f1444b418b90621b2400a85850b26088c0c582750ffa17d49c3886301963e643c088be83171ff43c385850b2607442fa41458f0e062c0a285850b2617d43fe81d1a70e24aa0c5c8310ee21b2400a85850b26088c13a873521c217d43fe84830c3a11847cc90d70f0216a487185b11a4e1fe20a2c78710621dc43648015028a224444782750d621c0466c81d126b905160a2878710621dc436480150e3a248413a818b278a1e843cf87990ea21e1441d9597053221544a0850d0f591c7636480150ee249f43d387a90f324f14406879310621dc42c886470f0e1c7443688f68f2705142a187fc8a1b03b496787fc828b1b243b888310f0e1e4c00a88911136223c3578275266a063c0a287a10f3e1e6445087a50f0a1e9c2868e4d109e) (q (ReplayFast.packedGroup 6 0x33bc68284d5096a15bc31782ef0e42012c2d944e59a3634dc100c4bf16ae02bc272813683ef080449d894b0a1e24fc4a084bf0dda157c0fb891f14b605ac6df830305fe33a46ca83991b362524627491f8a1e24fc4a084bf0dda156c0fb891f02d636fc6cd830305fe1d746768d9507320ec4628491f897e002407d86ed0ab6157c0fb891f099a0c0c17f8a65128e0e6449e8a2e9297080449d850f127e252c27e8941097e002407d86ed0ab6157c0fb891f099a0c0c17f8a61128e0e64516893daa9a0ec412f875d1279252e287893f1282156c2af8a5902d612fc376855b0abe07dc6df830305fe339c6ca83991b3631344a4c3b10eb9251e25f8e631cda36542d492dc923f12fc7568dbf09aa16a45898e9f123d25060fe81ef02f924fe25f81fd0ab6157c0f7847902fa361249ece9709ba12da49dc4bf005e02bc0c1868b04da4dba490c6470d3915de2a785f88a1f1b94379869d09be05ac2bb420183de07f46c8820103ee24842878e50924f09b45ab49219c8a12fc00480fb0b524b7472784cd1d3e39741778e1a8aef12fc05781370aee3852177c5a505dd245e21b928c8e4312fc68d92691a6d15be2af855d1a1e363c69444bf8ade12fc26a45778e4201aa25fc5ab124215dc71284bf1ab6245c00480fb015e04dc13085a30306137c01c82df1bca1a142e788150ed208d41478e0119ee153c1e94921826e02bc13085a30306137c01c82df080a328c3db871509c21734342861d26d212fc2bb8d4d051e37646fb44bf922e002407d81c3097d245e26f82f71cc600f448b85ab026e02bc13085a3030615dc16f8e1f1bca1a146078404922f245c73e82f709bd245e17c891680d700bc023825f00d5245e17d8d948adf002407d84b5099a249a27fc01f0511063e3f884fe801314bc26c891709be00240b68137015e09940c784610b460bcca2d8e9c8013137c0578009031e11842978e450b42134426c8e9f026e386c130856e922f002449080af122e04dc13084df1dfe386c2ae855f1b1e2522490c4df00121bcc0fe8917026e08ec19880af04c2168c6eb82f328221d9c08c87411ada3674490863b1275245e05785a3031e1184297893d04d6137c1798eff09ae516c48b493d815e168c004818f08c2391472e83ff0f76202c49e8e1b05da18bc72b8650927b14bc75142ef85de4b5249dcd8b0232367418082d89243362c0018121124124e601d9220926b16a4170945a925724ac1a8834b146524ae4f9834d163924a62c08dd0847309b45984009801224d429784d882471b943798f04801302bc5e180090d0a137c0c7846109c2204c3de87f9030614bc26984d105d6245a004cbc3015e09840918239001216ac29781ef03ee072426f892916ae37946e549299cc606ac17b8a688e7700ec569456f85d6516a11cc123060614bc2d58994828700ec52e81428013157c297855d1ad6006400f81190022134474f81230dda07dc16f8303073224a46cd8e631c4a00e40d581430e7648548fd92650eca24e411c856f0ae200244954939851a24ae2458e009253063c23087f9007a37343df87431252050c6ca828d09163622494c18f08c216a46e6892b1b2a2c4c0b189289257156c1d783c718a524a66ca892b035201fc0888d54924f15742af89271b1e24a46d6412389be00e40578bc304c2168c0c784610a5e07f437984d71d3e0ccc493945b046e3ab47128765024618bc405816328ba1942499c01f099524c69f58edc925734540b58e6e923f047c71e486f8b422ef2287c16b02da3442272c23b1d6d098e131926089a700e4a9041e58b4a4b5c1ff418f8ab6247c4998bfb12720e7c2698e9f096a157465d856119662e842af8cb70bf207f40f78553125633041e486af18ce311c380818f10de079452693f7197e19ac272893106ca30bc2da814d0f561ebc3d387e70f4a4fbc275848d0a1d24c60fe81ef02fd13960fe855b0de60cd41a184e483cb0f5c2ad855d19761abc2b08cb30abe32dc0fe85530de6052c498820f03ca20dc19a834109cb0cbc61741e58f561ebc3f387a503ca1394247850e90df3a7c10081fd0ab6157c0f781f70de619841818cbf065e05c4718886f1ca124e629781ef03ee072449544d38ab6247c4998bfb0aba32ec29781fd03de07dc3798561125607240e38c6724b6134c1808661060632fc1978c2f068639247274935847604da499c91f0ab62cf42ad891f044e2e82498c1630abe156c379801d280523264648c69146a0d545f04167807e059c041492f802e020a496c35914e124ae48f855b0aba330465d8535159124a617d8ef8924f249c6df82ed1b19249e17d82eb1c79248e2c785810bed24860d58e6c923f248c2b0855d1242115c48f4925808e012401949219242248e23284691d2124862f0891f9d8a11bc744491d801a059a48cc62d0c5e3a5c48bce9f1c49245628b8cca922703841308e7492233e0c83c828f1f11209e0c6855501be484c41340d9860603623eac6270fa9243e2f785f10b35197e0078017014601fc0bc954e8af700fc2bd46598cbe19642cd490da8723c5a484c2dd05b20c046a5490585ba0b6417e8d4a9203073c66448ff8e1a53f20e9c1d3066523f617d902491f713f49a248f98e164c4a47bc2130c3e4c5a3fbc5350fed23d6385920311e707ac90748f1957210aa402c61d1009) (ReplayFast.packedGroup 6 0x2ba528c3e309ba497a526cfc30d163f1a51ac4dd084d19ee33f867b0b35186614b801507c60a041c38773015d185614b80150c321854517c1db291117a62f480fa945b02bc4a9816093bf1a6434d80fa932b1a0c07d498d8bc6166a4c5c01f02c1222e445927e93130e1c051848a930f190c3604823904602ba4c2c3e30ee6197a1a4c3491471260e132894c89e301742784981895a17d24b7c96f130246b434791a493031a3434891a692ff084c0e2497d82ba3b224bdc4c5026125e605c80b7133925de0598aa892e744cc89b8463227125be8a191410d1644f2162c68d0b3e0b124b6c4ad0bf525ae2de8dc092d3437423390da92cf08ec070825b064e2596256859a81330264a584951a2f225448bd496384b223443fd80ae8f731ee4201496183e607ac0e4494d92c225345544961877a0eec560495f963e0dda4aed36507760ef453b495b85e650424acc161015d255e8a1895585f640d24a8d179233611a48c6494f807e53dc9d18773091d25361e38c62929716849b5494982f205dc21e494782f205dc05749418b42349c29d493fa7f6494c0fe94da927b4eec92943f3808e16c41f9493b9f9e3f342448fd081a710f406949319a6a1a8c2d588ca924b2344057491f8226042c057404f809e521248cc0cb120d242e10a8195038d241e33083d291db1adc3ea487b8ee648fa41fc3d328be0c22411c12702c12026a1583088fbf169c01c8d868fb7096c16c47d7838e0f3a316c62d22191f562f4845e872351341ec40518b12014c028801906da0f849e482ef026e0e4416d47819662089c5ca47598eb20bcc170902c8eb340f417591008eaf0674391c199005113c62788a9a8e43029422e46f9a29205b482c46f384ca536a376c3bb17dd1b961f08153015d1a8693583968d0f08540fe465f843203ac057463f86ca4a82318c41b08591886260854327ad184e0c686ff078e14d4957890725cd086e10d85dd82aa05fa2dbc785055116ce14f85ec8b2f016c02b80ae8af707cc92c91e50c26127a2b7c115015d15869e481570995157e2d48d828abb128c5d3455b814602ba2a9c20b069a519a272c6f10b7607442134343a3d22c0423c83431609000600088ec89bf00042bd44dd800216da269c0010cbd12fe00087d4896f000461844ad80021772247c0011a150a0e0008282891b000448542418002090222cc0012b39110e000887a887b0004a72442f8002567a1f8c0012b310f76000957887b3000497842ef800256b2132c0011d5d096e000863e8407000490341fd80024eca094c0010251060e000937a827b00045f6413780024a9a091c00125450486000915c820f000492340fb80021be2057c0010405012e000959f274d00ce46586a08013482458540078ae6110a000c4df001203ec3ac8137020e048401d80af027a18c43db87d70f7e1da43a187b50f82060c091804b097e098412d80331786122420880070002050c0b18d091a8602cc2564137815e048c130813703fa02bc5e18121007604f431887b524ca012c25f8dcd04ca350c149828f1cd2381c2f18ddd107e38a41bc937084cb02bc0198409020e012c00480fb0ab615842418264827b04840578123020e012c2ad856108c211c4231813d1ac60984019840904cb04442168dea83fb002407d855d0ac2165c76a41f78b4210120f7cb411351059631d8bc4824707dc09041079dba048c08384dd1db2048c0838121097e002407d84cd1d3e3bac7168da90c5e0bbc27e94ee824702bc0198121097e09845ab410787e2041c00480fb0eb23b12083c00901f6156c2af848f091a364c0918265020e500c2a7800903fa156c2af85530de615746728a5919b6339c56d86af0dfa06341038781186a0594197833518f20f5c1ee83bf0c421e9c343880882cb081c2af855d0ab6336c0c680090aa60ae41658c4d07b24ccc96c81650ead041e02581fd0ab6157c0f78ce5193a01f44ec817f0096018c2ad855f066a041c63c4265897e156c2af8c06824712fc2ad855f0246301a100c9df197d04860908e9c827b00243ac80fa824304847568919097e04f40b180af0b3e1a2c32887db0a0904f609086e50ab6157c3798561027a331452a84fd0d3a335a09ece9102423ab448c804b097e002407d86e50ab615741008e8308b216b440180af0b3e1a2c4c2865119d6208c403843d0279080600480fb091204f63ac8e88824308040b1800901f6133474b84bf1b36048401c8d8b242a04f2100c55f0ab6080474e800901f6366c01c84cd1d2e048425f80af026e060c2d1826109a608dca088d850ebe13f417f87df27fe3892100ce9d1c8a156c2af8201015e04dc132954c8403198425f86e50de6368c3528478827b1d94057813704c248da025c13d1a3604f46958201009634da0fbc4bf16ad04f609e81f704d212fc217816f16ae3ab409e93d9124a02ba217c13d04d212fc5ab8e9c83ef04f413484bf16ae3a7400480fb099a04f4134802f097e2d5c25f8e9703ee366c39192151e0507de5288a53096d04f60fb84e51d3a3b7469584bf0b5210bc2048db904be3d14a9c80ff027a35c2287c7610e2a518a272cd2b09ca02ba09ec55d0ac21184231813c89cb12fc2ad8561030624941368e150b4648943b080f90e2a173430e893083ef07dc272804b8c8e346c01e93c10f76202c3da92650f7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10942e08a6514b128b60ac82ab0c4a189c08a8111021a008441c8375090a4e942fe84610a9e0f4c45ec2df112e54e2404c897166110862f888bd121e19e453284f3084220241e548bd8cfa1702425c15d2952568c33c890e804317c42f7800f002e007c0108ab5284233bc6268cd701f619ec516898b0cfa243a1c9c013117d0ca633e8a5482b30ca403c8073021a0454031839f02b20f840c58c9107260294057815f0bc217ec2d58581003e4eec039842d08561616229884a8317089446e801314c62ae4433818b1182161445e4c9187c200a43fd8c7996fa02ba531c8dd0026219c1ad88c0872712440ac832900f201cc0868111022a189c31282ab00424eec55a935f072623a2364d09104c245422e2c35d06b228520acc32900f201cc08886270c4a1ff49dd81590bc217ec2c085c508b61174531819b0d0648ec1e785c98a8a305a2e2c111022a0ca4039837b10720dd40ac85e10bf616ac353859d0bfa043430e8c790e261b245b7868b007a4f043db87150ada172411385c48d9326e4052801f10721b2459e84172b0235dc42684c10f3a133c28b84be98f310b41944c47aab245942388fc482b30454194807306f64eec3fe883906ea01e4086811109221fd455a802916fa10b421589b902b202bcac08b3c96fb23440cc83ce956b02a4468819d079d0dee1558c4d06f51b260b094031ca117f6865828f1f7913c62d48b7c86f7189c31282ab0eaa508466b8c7901f50ca6a18811100c60e7c27893bb06520ddc17e8ab915f637bc22d86c886532ad427883e12aaa043408a837b065212fc5e68d15070a07c41e792770a8a17f2194c3e1065236b4057437ba86213c49dd947715f637bc22d82ab274a0444031839f065a0cac1bd86e903e2536462344f1855650c49d29555022a189c312839f06ea13c46f7845b184513c69dd93750922178422e85fb0b0216ac64882dd0f360f7c278923a99230c2465983ca956b50c4aa9955502220454031839f010a01546f7845b18460f8455a81370d0236b4364c9b906f514a601e86c90a524f02520c9f31a86052c59646c99f620a3c861437b98a21b241bd91c5215e098459846c9991632445208c5702961b226d6c68107060f3c0dd81971ad5308e08882ab06ea20e43fa8bc7184632445208b290d62315a6d4c6112a81075e0eb88be9b4f331445d4343a3d20d0a6d1c05d02aa10aa6d0c30306d91ac611e86b09b3b04a426a4d9b879e0f4c6ccc2cb0739337e1988cdf06650a1e14380a3102250c26c8c03d1b2136561418376981716c46054d93807a16c46c84c0b8b92302c29d4d9184c2252a6c6c5a31acd362e0f8831f1b0536264a681951871359e0178d669b0f1fec3b9837487e7099c1f94d8386ea086460e4d7b86023792141c22300e205dc057828301461c8a55acd7b156935fe03888a31afb1d5c1e74d75953e30e40398230891f0f2c1e9837702ee123a6b8d4610b9135b6615807d1071359e136929a9ac7546c1bb44af8b52097ca1a443f891212bc21f90de8407080c2684d5b86ba0d5c6304d5587a60f3c17e8cb2956b50c43fd8bcc954f08f461148af868222ba45bc013116d2a7e6228aa7153e0ec455a4d51aa6628e26a6ca2726ba32b26a1cb1d0a1a27ca65bc3df071a32da6a0c0a30051314e79a8b3095cf0a3c708438795ce0f84626838718a50e4e1f0815f0d0202bc1c980fa9a6f2ae4ad28f1698a34a3464295a515712b9e1f08285050617ac62849ed93da27c41a789fc86870d0c23c835915cd34b60a78d2b891a0c22671cce3050a0a0c2c781550d0534a67998e47024609524bacc4512e9349e1c981249a4b164c26a4aa787460ef45534c4587760f1c1d78c409873311463183b1187131161de83a31889346e62f83bd19591bb61e386ec9a330fc412d830a87830ed41e083c3156934562ef85fa8387070c6624d11a3c23a145198d45149527965258a3313ca0c445224d0f85e60bd48354d0b899a1212683c4ed09a1341633d832e99ff19ec99f4cf386ca0f2a678c1f903d605fa677c0a3279533161e98cc5079d33ae051828899d30ccc3748c4699c333841e946978e061a5a461c0c90186230a673ca69073933961f8842f09a9338e1c388110d05338616583ce99b7039c44f4cd985fa04c2625cc4b245d29961ef80fb020f041c5324cd7a74a2624a1080e7015d334e8a4868d2381332e465869c99930e2c28d8ce2998b0bf41ce4cc188c63fd265fc5ab130132ee06088d2989b17ac6264cb7815e049c3ed4cb38d7e50ea651c4ad0d81137e01f93fd09bd31e63ce842c945f0fc493f460b8c1628ba4c5c0171315314e0578c51864603ea627c001085531361c48284988f0e741e744f189e212540574c358a8e1b02618c001085130762cb8252982f08540e34c0f8dd20e141994c078cf603ea602c6e9070a0cba5f6c3670cb21a7a5e6c33106662f1617e8376930b0a5c00a81b7018e26125e1d489186619641b64bbd8cb21a725a0c611052e00541f18709119603ea58fc365267d2c2e0918258960303ec091867b04b12b9619080fa95b3087c1ba831f015d03668f880d925912a6e098802895231ba4a368a698bbe299635c859a928b251450c4a5d92a619f42cd4a5b8dfa1f3a162d1c7229a446c8e282c5215d29662a783ce94ab106c2e04349983a0d2463f4a5389de) (ReplayFast.packedGroup 6 0x219406583d300c2006c33d406187a60f3c1658b1e8027004c21b863f0be217bc012801310ca120406580c30192120c24883cf27c20f7c32586ef03e60e2c42c819905561894313839314ba00a41ee80610b7a0952377c0cb079e0f7c48f464b87261dca31fc02500261bbc31f815307c24eec10c86e9055628b46078cf3265d18fe01286ef0432004c31f8873036e192a439c013004a1bbc31f815307c2247a31fc15307c2086468b82ab097e335c6d392a10c7e0c7493646ef802610dc43293bb11721b7c37586ef1a2a21cc15585ab04aa23840db813a91c3042c3fe80250432247c40888e11372004c085802504322cc47998d55147b012c2a884d691730acc9dd80250432004c45c885927b61a0a45cc8650156024443282b32776009448f81550d0612fa432c0132a0a004c012867f843205f2325d20507a5151e22c8bc71ca63222169c7f51651009632588650049062e21a8c84804b004c0c5864b004a17bc1f0837705a616242c6867f11722f342df8431097e0e7c354854707921afc51e4547986a0f3a169c3930026062c32585f10bde0f8433d88b90b362f3416980cb079e1ae425f42d38c4a345c155862724a6299413283ce804b17c42f783e1004a19ec45c82d31a0a12fc1c292790a8e0f3a012c221044a009419583cf01965412169c59b11720b4c68248b991725412169d4af05a60f2a325c9b90c9528b6929800d0042165a404d4390869192e0c58013101210c415594390ffa4eec1598a4106ee373c17e8ab9145a192c21580ed0922178452c8d550aa2117449984d68c970f84006815b0c9529069dd87fd055650e4a3b8a2d148210ac0768491148a296610a8dab0182031c6484a4587a60f3c1658cb30656139ca824a4187c200340ad8021065609946704a2d8eaa4e9400b842a9013062c1f08013073e03e459882ab2776202464288dd06ee0b7c5168321063e494c25f800d0d52313401082651aaa28f662f84fb1a9928b61158c3b04da3d1485c48dda7760f847999253001a005c02d8021274a099445bc3d3079e30146cc48098556062c009943910122f147994809a7760aac1f09439157210a4211800d02b61d54325c02104ca33a20c5c0131072192c23085ef03164f8410e82ab270e120c08b874d1a2e4a9460e837507a63ccc2fe87d785be54e20c5c013086e0dd441c80130c96189c155861d01f222dc59895811e6634a4a1c82530dd231346f7800d002e016ca7f818b0fae032c09d891e8faf005c68b87dd04ca1afc1e7418b88c211f40c5464b9372192a362c9f316522c7459b820f276a14f4597464b80260dd49dd82ab04aa12ce7998157886e2cc209dc38b079d00869f68d1680270454086802100ee004c0a986e51afe0884112801b0c964af2009c13b002626e445f413b82ae008403b8d7f022204ec1ef946b079d04ee09d8157004201dc6bf82ab00e2094c03e810d02220454313862501f202bc0bb8773137210ec2128c2b096612142f68808896730ac598955d112a558423e84610c3a150c02584b3228a452c1ea9146896712cc2004649983230b46a28c2688771134248413b82ae008403b8d7f08c201c40b1810d0222045415580f902aa204466b83df2836513c03383cf05be069421d809108fa00dc55a80290232101c3df87430e5e04ec05d808f1b3d055e3fe802100fa01dc0388111022a189c31281570bc24eec2fd85810c922bec3418def1aee48ec1e7854508751926010807d02ae17842fd859d00ee35fc155807104a6058c086811502aa204436283df2836019c1e782df034a024401b845908e22b4c6d2445996522a9c5e341578556008403e8077021a044408a86270c4a055c4588d7f015e019c048881d1372323a101c4592b46166a0abd4210bc6313407d93bb0bf6160467140218c4e1894155815727ea50e49968def0afa16f40918d15004210b410145c5a1a60a3c7e343538b4235c2040c08108420d2c1a98a3c8843171423c4203a8621f542a38159a4760f3a010c2ab02ae4fd408a810d0c4e4cb4091805304a6088431281110afa34540108c91090a33240578d8b287201e42308c4d073e187407c89b9190a05640c5d0d122b6455421f916282b3153c2a18b311ab634445224157821a044408a86270c4a018c1cf81590bde17c4324847d04060f840c5867b179a12fc0f8815b02ae057c21085890b821f5c03c8c91089e49e41c2832d1b9e1dc245ec26120fe0a3c7c947d7979a057c0ab8ec9259e35aa210c67b14ca305c1e7420382b2192423e93e1072604440ac864906ea0aac2f688390bfa11f49f0810d022a189c312842100aa237403c88bd145a00a45be87d707be080a516c0a51316394405795812a9922f62f884610836243c33c8a65117a0f2a46ec42100aa04440ac864906ea0aac2f688390bfa11f49f084610c3a2374214928d0b5a42546c8916e91bb1084a1881590c92044446048c58be2243c532865b0795230623e897109a2107c44bc4c10fb91086324811102b211f415585ed27c220e421683750c4e1894031839f08424a3444b8a408c930aac3128627022a0444086815900424e942308063073e12142978a2d11ba004c531818b10ce2314460837529321924a4b945b0bf928b60ac8111090a0aac3128627022a043401084910be217bc516867b179a056c3fd815f00f2)) (q (ReplayFast.packedGroup 6 0x4eec088802510fa18fc01982ab03ae50c49d282b30a4216ac39982ff0bf6124490688728a43004c088802510fa18fc0eb95552862043408a830b06360c7416580af097e068c290851b09ad18fe15581d728624e94aaa82b327760094009863f0cb225346114659a776075c00982b32862555415593a50c7e4cb40888911004a0514442830d060a196416e89090bbe1c841ee839a910b004c088802510fa4eec3128145110a19642ef89de910b4eec0eb8013056650c4aaa82ab274a18fc99681111222009443e810d022a0c2c48287212aaa02b41ee801a8e4326e42a8463f828a1ccc6b7830d120a0c2a0ebc0130222009443e82ab27764cb4159810d022a01cc03c81d70e42124431f947711d118fe9dd82b310fa05149968885157223a21bdc63f04c20dec7ec48858c4e0c6c18e82cb015e12b425f819b0d811c860a285e10e660b64186830b063602ba0ebc0130222009443e82b327760454313814503ae0dd418683050b561ccc2fd856b0bc6177c25686830e42341c21647218aa2246c48441d780f201cc0098111004a21f49dd810d022a189c0a28d0d03ae1c84248882290fb0f7ca108a9f1057354c1478dfa904710b460a84ad17791c8615993bb028a199639984d885b3066c39041d7828a15442e18661242e066c05688230615009608881150026051416c81d710560aac9dd932d004a044408a801328624e9448881c528620ddc15593bb265a189c31281f1032a38e40cb832b1ade0aac1ba866490570aac00981450222231c0eb9431274a555415993bb004a04549bf93b9032e20ac6b7849110e74dd442cc0131372321461c8f7090570dd416e83048e9b0a4c4548f8a8af709841498fff04c20a4c7f3844188c63fda012c111022a004c012814505b301c403b8230804b189c01283e10cee056e256946d0bf50096012801305564eec996811103ae50c49d289112aaa0acc08681150c4e05141b682d902b616ac39985fb241a19920add5550d3e215cad486f519a20e5c00d857b0cc900969dd8627002605140ad82df00260aac9dd932d0222075ca1893a512220acc312814508821ccc32c84910bbe4dd4abf802513be199661c8459253a25ca220c0130222075caaa82b3022a19921eecd89192e1162012cdef08b60aac9d2801300ce00941ee8d5f08823592332c30b27720b720ebc111022a004c0a2807300f208c20adc3e1006719dc2568bec804b54dc4894013802600cc01289b902b60dac0eb89070cc9056e0eb83d2804b00cc01285ef0026056c49843939186541445d415b86d60f4c1e580cb032a51aa019c9b90726056c01982211e6622fa019c39302b600942f885ef00261c240198649120d1b4e7a9826d22e519fe20c8dee8727056c00983930049192606582150e9a541468b811704ca336a1c9c5f10bde26e41be830307a60f2c48c8215032a153c08b931d272a0e4c450447387a60f2c0658215032a0f7c1f9c137113d056e009802502b617bc498928b0b8622120adc111004a17c42f780130e12045408683f32aa650c4665830307a60f2c1b6819503fa056c44f43f39372004c01285f10bde01cc03c837d06060f4c1c986d286fb1c241c98cca838716ac1be8858804b004c38482ab07e626e421b8625004a4a2c1778472804b004c3128025015602444398013004a1c2415589b90d3a1ba41c593a9038613621f9c111004b00941f98547aa0a19fa1f9c013004a0acc9dd87fd00ee35fc18bc07704321c2408683170d4624c435287330bc61bd445880ae862f0dac0bb941b015d0b4e16c926c830b12b432c4025802606140f4821507a60f3c43e821d03ce0814415802527760aac12a929d0a8e004c38482ab079e4eec3fe861d01f23c641698a9119890b4e1cf82730bda33dc6478b310b3a3cdc62f83e50f521dec14a846708e242ac7b183f3236d061618b882b004a4eec00982ab0e9a541408b8185145a0b240738f3308b64a7416945479056009431280130e1226e494582ef055611ce6948b30862f26e4415802527761ff4009870905561d34a828d17022e06145168cd701ce538c22d806f18be289c5988a47062e12b40ed869c862f3cdc1cf833507ca1e9c3bf87ab0f1e199c3748677198a30942a3847308ca15143248ca1062e4ed411e8bc89057009421b44739e6e3cec239846f1f1518fe31f826120fa0a3c7c7463fa1ea0a3c7ff437b88ce20aa012c0130d0a187401280e12842019ca27809115ce302c31f402586f61894009802510e716ac42ccd1513bd0096009859500261c2401286e90d391196239846508de3f72012c02500e604541bd801306ce02b43fe810d00f212fc2168c1509222164052886596fa00a242cc5e1015e262c64a437b804a01cc086811505664eec3fe801311220dec399881d892223a21bdc01311220acc384869f10ae1bd433b837b0f360c24936479b8f36208a012c0130e120094374946d1a291bbe7ef828f21cd00960098709055650c49d2862505de009425f80e100ce024431f864b88e2116231fc28f1c110f7603380e11bde116c40e8458804b004c384862505de555408681150dea19d400d802513be26e41c5c4d909aa06ec28a8550804b004c38482ab28624e94159862505de045408695550dea19d400d879b24da19843518012803704dc4ac40138c7e17c42f780250026) (q (ReplayFast.packedGroup 6 0x1f4230861d015211f40e68a9f078225741ca831b059621cc498842083af044c03c8115002605140eb83df1ae9075e089807d021a045401285f10bde118431386250556004c0a2861d075e12fc16481d700fa17c42f78145090a073454f86b91a96299433f8a550faa007c0cf801a875f043408a81450dd229744658d6d06ea21cc9d280a30d29044e03c807300fa043408a80250be217bc23086270c4a0aac00981450c3a044c22984bf075e1aa4325801f08b202bc0af843b0bda4d7c242838f14ca164c2d689b9080214bc2a791e116424d745a74401865a4d7c1bc830f08a654d42008d9505be11fe3fc87b524ca11fc13091a3116a444223fd087214218cc1614401861e1a141a991a31fb2444420082270c664ae4161443b8026114c1d7810d022a00942f7861d08c217c403e8113097e051403980790c961164057843b0c4e02a423e844f27c210b40af842b045e49e4141954d072a0c6c352445983e2067c321833288a7508441543af802601f40a282ab0c4a189c01285f1022a043430e84610bde044c16483af1ada0dd41ee41d788fa075c1d7c013028a189c012807d0bde3c4c49841d786ea075a164d3a526be007c0ce8a6514aa006a141c5211221044e0a288cb0cf635b41ba908f2282364c89940e9875e2a52012c45907c20094155801327760a0c07482c92752044c2a684531e6651dc59b8b1d15fa2ca4380847f1bde2f9c59589510c121c442978b2f03c2352c58b447f986210a421194db0922065c2734453855650e49298def00b61bcca6d8be703724f844a88c8e85930a0c31f84530c7e0094a828d1701d20a0c9dd845907c20aac0098b37163a2ca4164943924a637bc00b82651656116c53780b912750b2659495051a2e0f84a3b82c906622cb459a86670d4e27cc10c86e524c630c407393a508b611fa353c20f06b613f489988db16ad18fe01295051a2e03a414193bb08b20f8415580131e6650e49298def002e09942cb93a508b6253410c83dd2a3a09a43a68a1c81d30a0c22c80250556004c19a80e901564ea431f854d1e6a2cdc58e8afd16521c041f387a90ef6203414a8275162e352ca6b8b2e8a9b36245fc8c390596153231fc10b02260acc9dd83e10c4e0aac19093fb24a624fc25f84ad123e31dca6d40e985064eec22c80250556004c68b863f04321b941b2926301ce03a4a7193a508b6494c1488bf908fe2ca231fc0251a2e0a0c22c82ab002618fc353895d042a045c07393a518722fe4362c2cb07291a9e31f828316621b149f0463f804a541468b8283277611641f082ab0d4e18fc4c192528c7f0a0c01282ab00260a442f185ed293a18fc08b821d191d1a9e0128d1705064eec22c86270556004c79a83212872494c18c8017274a0e5442c83e102b50a4679a8f312a2e0a446de445985564eec12a828308b111fe79a874d12762caa22cc025002626e45988d1b1e69114e59b83bd163904be18584d5025e241402541858d3206121eecfbb051e43221bdd0e1051e3f5a141c025086d075e6b687f510e500ce03b9421050500961bd8033004a043408881150c4e18941558013028a4eec159887d265a075c372847f02a64af409588a5033a239471c4153821a189408a8627002605140a988ab00960d9493f84d483af00cc03e81d7002600941bd83dd137225346478d6d12e50f769dd803300fa075c155932d00260444012887d00ee043408a814508a5075e15593bb265a004c088802510fa0acc019807d00ee01c40868115028a178416c8733015e20440bb89b915f60c346f781d686f700cc03e807700e200940868111022a0aac009814527760acc43e932d144a0dec22c857b11620f7445587208af7178c49843dd828a244445883dd015d11669dd803300fa004c0a28115021a01c403b82b30222009443e837b05564cb4512845382ee0a0c05788ab12221c841ee437b8bc20b6439980af02ee1a8a019c03300261a9c1bb82ab08a650c49d2802508b2044430e93bb265a51dc57d8def08b60dea229c45900661a9c1bb82ab27764cb4a3b807308a620721bdc37712220dec1e0895d0af61084439437b92220ddc44289f506f61d347bc8c491f95221643985fd227211c47dd445388b2004c0a28079021a04541f085e100e60b6405787fb055600cc353837727764cb4a3b82b324fe009431386251372114a353c4590c4e0f8433b84ad006617ec2d58594833f067c0ce86c08c970f843fd8029015e04ac19941d7856617b422d81d71222007c54f82db146e1484584445985561a9ca1893a527e6004c019836d004a04444dc84591072192a22cd431274a4fcc0a289310bc21162439c9110b8a364c2fe46a7802600cc1b6810d022204543138625055626e443988390d4e17b49d2935f014632dc09e927f23c61fd45fd46a780660094009811110e620e41b6822f0b8a0acc93f86a70d1611e41e0895490e701cc009803306da051469a86a30ce219cc3998491182a10b2117c22f1ee11d3614789688c9717f441c801306ea0aac4dc8b311222557432588948d2b262c0574659802626e46428f708c7f15ec3a6452184c25522229c42d04f2114c51e44599222253422c837b1661075e2f68d4b1aed00ce0098111004a21f415593bb265a189c0a281d728624e9431f80330a421a54a3b8afb10b1148600981450c4e) (ReplayFast.packedGroup 6 0x16e091803304aa0994a56805a84cb002c453811100ee09946bf946b07a5099603b81110016229c1598d7f27760c5a12ac03302461c24239887500b5094e5bf8b5b16ce281c5c7834b041e394c92a83e480b73ccc7238709055634a4129825510ae016c1e88265120d11ce2c980330246391ca1895550af611cc01987090cee1a7c00588a7056612b42d593bb0b3515ee005857b08e7002c45384728af7229c2bd82b307960b4c35e8e8110ad164e01982ab0b26202479945938066224438481230016229c08a810d00e6391c35286e90ce219dc498879b0bc649b20aec00b02b9161637280a511490a0e3f1916e824726e4091838682bb26e457a4123886e26e40058af502ba048c16f8033050515962b28b8906ae283a2b2c35906ba2812141c07d02220aac005861d057a10b416c94392abe0a0a010cf331c8e094c60e800d00410ba64688d7c850745bc7e190950b460ba42d88261285105764dc81230066002c0ae8283092310dc5ca4283887e189415593f31372002c03e8d6d08c2229c30e86270bde17c414194170c62166c33c88c50aca1e341e786b912a50a0e8b790951b2645320aec625137205740b8c437070d05761418301021a044408a81230016229c15993bb0b561ccc67b849102ba308c03b88b102e10576216807300f209e455a802902ba2df44bd454d96ba2e045d28b730d622822141c1230066002c31382b3277615942a6843f079e043408a89b90016229c216807d00e601e46b68283015e47f4532923b0e26216caad94168acb391c6ef8af68a9b189c08681151372002c453854d10721614216807300f22344057856501f63454389941709de13522b2c5650d0516161e495551a551596216807300f2105c3ce892486832bb44f5834115d515361e48d2d02fd048e01985c281c30384091451b83fa0f2a286c60f111912c634e85ef0be2232a247cb9b16fe29fc1888b9288b326e45ca44538606136221fc9b9070d00ce4dc8033070f002c5ca437d921a2ae216cc00b1372505a141c19d10c9044e5048b9f0296044a0f0c0a50051044e504850d1701039e306860a806710dc01986270c4a002c086807d091e0db468682ef0d5216543238b69176a282c5c287010d8e4d5c9db4033886e00cc2f885ef00f201cc03e810d0222045418186270c4a002c45382ab19960dd4648838719062ad2019c2ab27764cb415987fd05fa0c0c313862500f201cc03e810d02220454216803306ea32441c38ab9003e2ad42c2827880674eec3fe830300f201cc03e810d022a007405683670dea305424885e105b2006c00f8970804b356c51983591491004e8de8bd31fc9002e009861d01f20aac01284610226002c24080cb09064ea408893e1129a314ca1c80330472462c871919d087e4652019cf591eba3d6c21f8f3e8017004c089800b1b124dfc4a6400b8c3a004c155802508c2044c229800b1a2e00cc24285ed045655249f08b310522039c10c81e1287217c42f786270c4a051432c837d0d0a0fc439985ad06a5078612a929d0b5a0f741a986851b05039e15580130016009401984850bda044c9f08d1716620a44a1c8def2a9208ac22985f10bde11840a2861d022e30742cb80e70cf6494c3ee84bf0b1216b40f08353122a48142b241e18026002c1558025006612142f6811327c2345c598829108a63074a1c859724a616b4aa4822b08c218741a986850cb100ce009800b1a2e114c08980250bde118431386250556187407c852f08fa223401981e105064e94a4e8017022e094c929821d043216b459884590962462c8ce91951ec212242d487b8896316841a983ff0d0a1ed40c587c11ebe46243738a2888b33d5c1369182850708acaa485a108b2359c28d41e19e6a0a0ca4e8b3102a7087408b4033828a50e479a8b1d15fa2cac59b87010c12078458b813d121e1374354935d04162cc49c38a6e8017043408a8113055600cc9f9800b274a028c3729430801700cc155932d0b5a16249f98627004a4c44009800b08a6044c230861d045655241a98b310d0a09ac78b83dd02a61962019c627004a4c44009810d022a044c23082ab028a187414193a501462cc4a1886e5006615ec6b68287a11e09848a04283845655246c989108017004c08980250bde189c31282ab0c3a4c441418485039a002c2f684fb06f50a0ea1c8055021a0454229846108fa22346b98a35050e08ac9ba85ad00aa043408a81450a9a067c01582832a91002e00982ab2872009424285ed122255242d8822b00aa0434229811308c2051430e844f001612c4042454daa924dd42d68145015e02a44be84b180560a0e141894a822712c4089451b9f9a0a3c86c44599e4210861478f3e85930a4c1468fa48227044c21b422b9f960a3c86b41138556044ca1c842c833f16240cf851b0052066493c41d783e202a43fd411380f201cc03e810d022a00942f885ef0556004c0a2811303ae0c3c1f0867b0c9612fc00f8459015e057c16485ed26be12141c78593065a1084115854f12b908ae1bb82df08c208aa1e3c3bb078e3202115c293045208ac7c584070f6a49942a682611f6e22d4801454d9f2222d47c2443b8526401c1308f9288430d9c2a783c108031bb41d7c3c1152a0ef454e42c983ae0f840868115004a17bc2f88013028a19ec25f807300f2192c22c80af0226)))) (q (q (ReplayFast.packedGroup 6 0x1fee28e84d08fc7150c9cd47d5a4364e843dcc4cd0fb911ae8e9846b200111b67ef846d23610d068df834123a111ce609853a88b31164495847317bd020604089ed0f720d6ca6547b999622c923d3c2ef1615179e2f585e713bd1e7617d94188f370f8433b84ac8d2b1a6c34a4775a29e3ef23a5c03d0e951b5e36b935c82b7056c5bf475587c2301a3a9d19b1ffa069c833434188d63ffa010c02106811bb63a989fb0dda2c8a3a9c7750ea51d36a558770804300845b8834514090e4e2f5939907260a223a5c03500723dea398c6e90dbe1a72390c3c9043d1c5e5a783d116411c4639984848de7121426683f68a27147428984848ddb0d6c5a84025804a54b2373cacb0b8e2b321e0c70507811af6127859a8d73136426a853d09951ac635882f705ce40c2358d11105d64152353c75d23891a7e2d0871708091a5634c84ad03b5044e38483e102251a1e0f481c48cff0eec3984105894a041233cc4a32ad50f061ad88fa862b082c18a4231828a08c2019c3c100650aae37082aa8ccf03044c2465f8016530a2e9c5310ba5196631d89088c8b051447146438b1e191214ec6430539192631d8dc68c7f0f8c32f4633921e002c43140e184760382306c00b05590c562aa83148c17178464a411d87b6047215fc3bb057d1826137939c85371a0414d4593a41250e22c1d14d2452456a2bdcb6f22a1159617b82f92089153600792708a2b2b5491f80608a1b159479c44d3813e134a281c365265d13a626a84d90a8a132a21fcd0f27cd10d6007892e877310d421f83b9077e2a62239c357142d0d761ae847288cb004c8e78ffd08d646f2009c465002512f60c6935486bb35441ab835d18fd11ce5908b4d06b627e222cc92b160d10fe5f483c5155d10d65718c81076e30421fac5510a2a13521a4c503069104ae09580ae840705549c886f504050e961fa8b15077e0e9458d43f594ee29ac53643e784160f463808d6083674e040d943aba34a3d7c1d59188874f1c04766883687270e3c185438789a204a46b5437f9a4a1362009c01317a633021bec3b915f10c5e5058bb306b62e1216cca5d01f506165b6818516c909565bb8b02825f09545024033825e00ca0dcc1b917090aae11086e90cf6048214ec38505ad0a1e5f584d883eb0e1417e844282f7065c0bd415d87a61a1c1e5402186ae0cfc500400b82ba26e40058021170900ce53e83c517150086010800b0372002c0198021073e229c0fa423d874a1d2a0fac2190b06238c0be4185877e29ea072c36b0b8500ce4dc83871372002c5c281850066002c2b282ab17662d7c50581f50e0a083c59d83ed174e1e9c30480e50efe0a7411d823d28ee2dd20c2c00b170a00cc005818506ae0d2c2e189fe830b00cc384887500662244155800b16be282c5d58bb516ea083c380823d27ca0fb2019c00b0066061212aca11074e280a019c033087d06e6a4a8bb4806726e4019825503720dd41bb802105560df41658aa083730dd40af83e100420e7c00588a7042a09940dc81cd02160304469841d0869099610a810d00e601e44924255937209520dcc1b91a2e07120dcc0c1018e06e46c3891e84ab00cc19a81f585b20aac0058bb316be282c5d581f50e0a083c33583ed0f561e9c3f3882f0efe13a41bf84091ca637bc5d34253987609b447541f59766282c5d58705041e052c601418593722e120bdc1f5024a06546514171842a032c08b415b97360efc53f412f87720edc5474033887e00cc21b411386ce19dc0918594806701e40398111022a002c6868b8500420e7c4538bb5077e08c4544402182ba04bc0b8807d0226002cabd811100660084005815a82e3044401080330016044c2b2815b9f7644e415580f9228244cc23880370b4214ec3df872f017a50f404790c90bda44da089c113025f0084019812f04d609a47b0412fa28209b47a6411380661c2401082ab00b64cb433986a480b70a1c135825d214d00ce0978033066a0aac005805b047650e46f7811280b7016c0108f34826f1c141f3412f80b610da089cb9916fe2d6c5c787051ca649541f3405b801626e45ca842d0066002c4dc805b06ee01f45ca405b85be0aaca1c802100161d74a9a4033937205c4089803280a3066445240338042002c45382ab006610dc02883671e6a0aac005823b287237bc12940518e120db479a8e670afa161c02d4033806604dcaaa943107c219dc1b3812f0e121a740868111022a002c45382ab0c4a0fc4487805102b605ec21288c11a16486a0bdc4bd0476094a0adcdef083e4b3c2868d6a826f0f8433b812f021a044408a80210016229c15580f900e601e423087090cee1a741f086850c3a18941f8890f0b5a10b4a1c864b2a6a022c1a98fd9006a0fd2097c70902b5048e2568e8080671c2400588a706da00cc2f885ef00b719846654033801626e45ca807306da1c24010800b114e244c15993bb030a02b4411862506da043408a82ab0eaa04ba010c15d0066002c453805b02460e4c10c82ab02f60082091c05b0227002c03e845880b7048c02d8255055600cc091805b11ba008410a83d280b7016c088812307a60f2c2a7890a80b700cc0918e47021a044408a80630016016c2b282ab07a60f2c0ca81fd026e0c5c0af82d9022624f413243178aca4fcc2a68265912a557423886c884ab002c453864907a5) (ReplayFast.packedGroup 6 0x2c43185ef0c6619ec12785c087fb09847c443c7874a2a8c2e38aa4878b442c175904c8773118c7fc424397ca2702009c01308ca090c23641e1873a162c0f043af8b0e09c6944859884cb0e241e5418787120f3a0aed01504c241a2091c2612351007600e842c8227044c5f08a97077e2ffa082c6c113bd012e00582ae803b012c00e800b02ba0db433b81050d3632fa082c04b02ba0db400e8d0d00f20454086800b0246051402a833529121cc41578d3f020a0c7c18c854b04ca02bc3508a3723c2061c0cd8271126e0f943d787a5126e135426c84b50a5e30246a2850b0d6a2f72082c64b0552029c082920911e10576025866100960d9c00e8079024652248f8810d00160abc154813300aa043408a800b055e1cc42c0815d06150e4e328940b0c590bbe41488250f7a1c541ff918309c242720aec1271131044e0898c6b078a2aaa089c3b708a100ae2388440803b015403f803f005633f42a6812300960adc15687090c4a00741b686610c16562c401920908550076384861d028a1a1419a830f0cee0d9c08982ef0f36007423085f10d5218dc2cd888317c616b42df841902ba122c1bc923b071e35ac265852f0a9e47841c980330d621a7ca9a8716872747841c98b69078e0eba1c9c47f0e2d05762df85ad06ce118434282a924ea07cc0f581f91d1a07143fe8379072600cc0ae8af505cb54d41a98fd921c60b948ca439387722da40aed5490d3e08aa091c04b00aa048c005810d022a01e4157815d06da47c41819489055226240578d9d09aa219400d415d80160abc14b801506ce07d4325800b055e0f2c0ae828102be056415441f5863e0572091c04b10c6153415b8cfd055a1c2431281230be217bc6658b4106064e640fa836d24ea1a52091c055056e012c3848863055a15349dd811306da208c4b892088097048c025831b856e068e29388588247012c02a82b70222043408a80790246068c1bb8375063608c423082af052e00541bb82df06ea0c3c1c982a90de2530c0ac859d0b56136c0af8cdf07fa08bcaa88af50d4e2dec5d843fd87fa2bd45508dcd2a690ff64888a9f2a9208ac2d883ff0f6a1eec8fc87f1048e33ec8544393826604142d5830a86370abc14b8015056e216c17e8ab902b20aa40538d3f03a253420d1c04b055e0adc03c8115021a0ddc1ba805512d60c7c05781a303733d542d5870f1301068e14b801505d10566a9794f08247012c2fc41058636049c6a080ae8097041442e804a820b068c2b58205042e1c343e4810500aa002c03f803f19fa15341bb83750246373c17e82b302b22ae435c415980160ab43088375079e0de41bb82fd1b9e0e7c14b852f05be0c3c19a896b053e12fc0ac923b0d5221cc25a81b907261d747ef91c12362439c314905887271bbc294846a848711d47f7410580961f242a4804b020a048e2b581eb03ce002c2a6837706ea189400582ad02461ba4190831d07322212091c6250e1a090c09183931eaa0aa2082c375066a373c1cf856b042e002c67e8063055a0acc1e786b90e1a18442b582050f9214bc10b800b082e486c34084b5048648ec35481b9020a0ff425e89ad094a2e0a25ec0b9097a129463a8c6f14b631ca25ec9bf1386271421dc6fd14310ff6011935d0f5e1d4439b83fd175212944da43fd817206c40ec818d059b21a44ee4105820a266c2528aac820b4d745478adf15ae04144d041b9801606e416689bd18d631a463286fd0f9e2e02166c02326ba1ebc25e8cbc83732b3c9ae8aaa8097068c1bb8375066a0b3417f83030016153402a807f007e0ff416f86630cb65304005821f055a1844230805500fe00fc2a68863061e102403186270bde18cc3aa85bf24ea0a8424583791c86012c3189551037210ec4ae4631a3c2505caa6847f078e2b8456d874513d111fe23f953487fb105c0af86810fa90c8e2f786c1097d0b360d1800b09aa33f4166877106fe18f425f42cd86ea18c4a518632838307c434341a3801633f42a6837706ea0ab416682ff06060c8c0d18ab90cc60ff472193bb0bf6122c92f859883470c8c166800b055a0a9456c85bf055a0a7c1bb830305fe33f42a6886306ea198c32d81c10b36134490681a32a7a490c288d20925910c8e1bb82cd06060bfc00582ad00aa01fc01f854d06ea07341918ab90a8a35bc9dd920929a10c8e02a800b00fe00fc1bb82cd060607340e0c5bf0a9a218c266897110e5056631381591add06ee0e081bb015d0b3600582ad0c22015403f803f19fa15341ba82cd0a220c8c0af889f86fe12fa288c00b09aa1364156805519fa15341c5851124124eec215438b89da30da166c2ad06ee0dd416681e903f20c7c0af93b90552340427442cd89aa0ab41bb83750716227c16684e8913f0dd42768d6319be227c0e281eb1109227e0f9888589160aa21c5c4d9054a3d541c581c1015d21f64a68b948c9719dc3254875837a06dc0574873956250e2095c029024f049c095486589de10b242dc3e11b0e31e40144859801617e241bc70b10e91dd61bb836d0e161a7633b869c866f27bc19b89f08b93065c2e44245a29e09143ba84691f7d20ae5778b990b8e2e5a40ed04305d6441a404c351161d144626a84d9119e14448fb45e988f22c1c2e38bf686970d441a58339143d17962f285e88ffb305423e876309a24e8428994f113bd)) (q (ReplayFast.packedGroup 6 0xa43f187b9026118c624284d10a3a35aa309c36b00350be617c82e7225d17ae37486f10dea0b622e4d3ad23e2055a2dec3650035164e22d801289ff47c4216438f8bd60e3c27f848c8a5b1adc296438d871a2bba2adc03b00623caa286c67b265d027e04f855a897712ec5c8450ba2d23f24238915282b725340ad44bb92f2293a1bed033126a417a1a7c34f15d20df457644b392ee26ea217d20305de03d421443ef8e0212ea05cc0b914e202cc4d343e3814211720ebc1f903ad0f560f581c686c709d457f4355885e18ca1a7c363164e0ed4586434d87aa0d341a78a38869b0d541a68c7e87ab11e45f4835b14350d3e1a78a5e86c70f0c1de8b04867f002c4318a650dd24ec20f7c1ef16790cde3188a3f076228aa198c4d509de03ca18dcd3b01a1090e1218c6682173c5c2e440d1867e0cdca02402180420adc1ea85f8804310dc08580d10662002c43189310bde178441b831b294200843fa8b8c86630344386800b086e042ca50856325c6143456892d11e3e15244d7948f06610d468af868b22c10d1e16d8a368217034408586a30e161a9421b86730c6a16ac41b8d0d27a64aec18d88630e66232c94e87f5066217bc15b433197220d4218dcd0d27a64b44abe423786c60fbc11b41819a1a0ada0a9c70d00164bca085c0d1021606041a394a102a60ada0c0c10b03020344025831b07c60adc38692e3241e079c0f488b7107203440c0804b02160f8c15b87c906361c3490781e725c607a445b862503d60aa48f893ad086e152429e8d770fea2ca45c88330863703440c0804b02160a7c1508153056e1c34971920f079e07a41c0832b107203440c0804b053e09cc1cf84371e662c7459a81370f521dec14a84b30635130e29385f88967002c9c5838d934a02cc537410b830203441c682b7043a042c99e8491aa1617e21c6c00b10ee1f220c0c1810719108e02583e381d6054a141d5a505050e361c6800b0bf20344293838c87ab149c068438d81a20e341e3d38b056d0e3615b804b0c4a189c1c68437004a10dc4a6896f25623d321c6c0d1241e07ac0f385630b5613342a484370bf6177c2f085e30736480c1548a9f10e60f8c0129135227a44dc89c83d522750e2e3e482b686a3271c78f434783d64b0a068c18101a10cc678f826d1f8d0c8e6e6915081a3034424842bd8cf60cc2141d47708463b242dd8330817302e405b899683bb11842fc41578c360772068c0d102ae0f1c14141dd81ee0aa20c5c9cd01662af2079c4d507161362068c50b122e0d4430984b307c60684005886301a20af4917948d0d023c5c12786110c4e259c25f843711be147493b40d1831601041a886130a1612cc1f191f108662cc426084c301a2164c1a340d183ba189c8f881a10016218c1c6847f00960a949d68deb0c66212c06880e101e611f455a418b8342142c309800b06a212cc1f186250c4e10dc2178b310982139c46f8499031620e423f8deb09060346005847f1bd618cc2de95a3064607a406884fb0da5193e2cc804a8c630ef41d18a3083bb0a7c0ee434794420d1c524462d81f61374341462b854202ba2e2c04b056e03ac154438d8b8a09b41c64629824e0b72309c50b06ba184a2c9c16f02da164a309c50b02ae3ccc01386130b5624a469f8733086e11fc6558ca911be171c17791571c6a457a309c5f909aa136421b84b50a9e150c6548abd1942184c656418f8f761a2c0c746218ca633b22e4d44309f1164e1358f2c8b1719542b8864e8a53164c964450b8b860d4226dcba1136212945d344bd949a3f2223fd16704da3d3a235c4db0a01110643a83d286970be489c433790120cda1a2c2a329c10cfe1a58345142a0cfc509434586ae0d145e74351886e0eca19dd1f1288601ba19ccbd106760ce41a88a2087c7486c8f884f309ea16f4a2143c784d221c21d9c78117e90cee4f9833b16210e96075949c872f1c2415b4393824e0b6a1c6cf4d05263c7a177c8ad09310abe1cb839905021c8a0dcc3a515460f1c2e381b8855b2b7426a41b9956630fc1d98c868037006c0d0c3e30097012c15641058d360fc4082401da15e09848e2401b803a021caa9943100160434157801b06ea06840af8f1708d648246bc89708343006c00e81a11b9e021c00595550bf224a43b841a1803a021c00585f90a4e0074043800b00360ddc08885f929820dd4946838d064206e200dc01b003a021c00582af010e002ca1895531a7e1a540d093750c1648220d0c087001624a42fc95551e2e1dc200dc36d0cc20074043800b022a0434aaa95530342006c26a839305dd006e00e9431003619d427984b50982021c00582af275a343408883350bf211b42288c5e80370074043800b0342045408695552aa6006c1c9c2af1a7e26241c942ef94a6006a0d0c36d003a0cd4043800b055e198416f8d0d0d0a043408894312aa634fc2fc928908c253048f083930266122c2ce81a10c4213ec5ca894d05de2cc462f90a90ca2195431583d0871b21f422041a1810e002ca18848b1a7e4a2408a810d2aaa006c1c68b95129a06845984393a5120ebc5e182a8834317e423089290266122c2ce81a105de42a4265839288db17242a787dc88d711ac66e808700160abc086943126ea56942c38cdf2ad111aea978eb488cb06542454451957a32843fb8cac8883551c59843ff8c22) (q (ReplayFast.packedGroup 6 0xd4e0d080ae869f0a5c02542e58c8a199c02542d9834221d216ac77315aa152c2c384570ff90b369eb8c1f05121aec2924117822e03ac02542af974215745d842a1a85a08a2051c07700e20864086804b025202bc45284cb0146162412c85b685370ba4057427985d218fc025422b80fa01dc10c84c5114222944088585033a487414d92091a6d08a611281d31b1d089e05185c483a70864264884d1149072665f8d3f0d0506fe12e90bc80a30674028419fa98634fc300419ba50a365c35a867d26ea015422584e48333082c33c4191892e064410689c08323125c51c413fa412012a077c0ef1fb104c606a81bf01a503ce499845c819f0ef41e84091877a4d7200ec2d50fb5000e15b8091019e10b421b801b06d247c409f807b02ee05e40b1861300aa1a6434d86470d0a0cd4431861d01ce068402584bf0d2a12b421986a90b5a10649dd802908c204643f1810508be066405792a501e60e7c1e981a500062d3c59089a904220e9a001c003044e26c45c28211074e2ed2001cb690262404c00e80030e7a1fb4282413186a624e483682290c0d03ce1bc8461072a1b4c2a7848301e60d3c57a954906a608aa079c0f300660b92079c19116d1033e04880cf086e10b403d807502ee0da427f94010e620dac43184d909aa073c15b804b0e1202b40798a51055e06ec1e940cf803610da048c2b70c4a033c0d08627145e033c18181a10c4e0fc421b85bd012218cc216805523e2106c20c84dd026213340cd817900f6012c3dc84332746144c3ee419b99fa01fc01f86308263189c06781a107e20244319842d09ba106421b85bd23e2015417f886309a2120c00d817700f6012c219819f0261024621b85bd019e189c0d085ab06060bfc1f88863277617ec3ff87330336177c256842d082e13b42688375294202420d7c1a105b103ce02a8b550342012c0798a5105510646290891081df3c841338f88819f218c21b80cf003652840bc817700ea01ec17481a10c4e18940258e17015e1e1415281c90bde17c40c88a5101de0f2c1b782d103a503be00d807b00ea385c0bc886305d205dc0d080af009603dc13c878502320a8406d82a501de058c1cf8063066a0bf466c81af10ee13620d7c2df0d52118428987dd24f214bc3c6837906aa06bc5718aaf0b6a1c049ac41af8ca60fe41bd81af059a4174809905f0d162d32166c6530e9650447c590b3051e34bc86041af87f22c4c0d7874b07e906be1f383e50f5e1d4439b81af05990fd61fc89c11902181c63d80b312890dee38b801d162622f4836435595122ed41f38b848393012c21b801b02f2218c03d80cf00ea0ba40bb81a1015e0a943c28e172776497c636836f2b423362079c4d30915033e21b886310460684216805506ee05e40bb807b019e10dc411837700f605dca50804b085a189431381a110c603cc2f785f103221bd41bb817702f2074c29484b70c1503ce1bb817900aa08c40bb804b06de4eec26c80f307ea497c37241918be217bc96383550d69033e1bd8483087a00a406781910391208e21b85bd09fe218c185837500ea01ec0d08625009610cca6680288867007c26985b6833734643418964812740241368f268123218c266809300ea01ec048819a812710cc9438213012502460bc80ab01220dea1a0c98f13c500ae01583408a1b208c286476d894a30022c6c6770ed90706348934e8337066c2a881c10b1a234454d46b7a00e09b4792468f8b3e17322e0c0fb0b821ada1a5c68f069611e2411c75319fd2026795826d20a9048e09190a48e8b14ec23887448d4b1c2c35246558fea2024135802b8056195223fc47f04d209ac7b548098fea09ac1a046efa0aa407c7958f790b461bba2c6c1c509e5067e2c6819e8c0714d430148078bd652d22fbc00b0bed0ea61d48b768d63177c35848038e024baa3ffc22313191ff600b8ab48fef08844b147d590c6253a0cfc587033d161610c85848ea708944b347198412209a301c20f0ffd180649487190e1e26521e1c6010c06201a1dac783035a06ac7bb41cb91a2072a1a2c34501f50ea61da83a9078631021e2c3c50ea51ee60e48191032e132a3c5c5e325491e0e81a913f03523eea3c0cdcd229110ce3c184328edb075c197475d816a2bc2290d5370a4110ce943843327b6313a3adc75b0ed903a649b8bd701d22d921bdc17700f6034a164c2c906f51d6e149828d1f3d1596391856512ad1d3603d8075005117ae37085ea8e8b00dc3ad434b86960bd467c468fa3b21a3ca7c434b869633e2347c68f0d22476a395c75d22650e6e534839a8e470bcc17882f520ad1bee66991be86a30d448ad44f592de11e2279c19301510e0e904943907050fee27984f50dc251c21e2c3c507f5116ead2920908b51bd6a66874c83a7074c1b743df87c2501a1b8c3710b121e2a16ac3df05a9066e0cd852c8ddf03fc39542d792020b5a1e2c1ab035a3df217bc3c505ee0b9c81645b9849a0dba2b0c54909b114462888430893316246c7856088b734e490d8de283a719ec0e943838936126407a85b8838b07cc0f581c4866707c41c183328143028422d46d3839e1342078c0f111cd074e0e9836e8d6b17ac27b46b18c823332353c68b2a451a1e8f882570ea919568db84671fcd194e2d485a70b464722328c26d1eb918d66e6918085f30be437d413180f6) (ReplayFast.packedGroup 6 0x842a38f4b00960a7c86382a5052e38ec0428fb904f60a348898413224a16fc9fd887507a635541e782df09ce0de470a912700fa1d7a209d1291e9609b420493ad17ce449c2448431165509ee04285471e9609b401785a300960a7c86382970cd21d7c3b3876123f61f043928715105a09ec892850f13ae15745148413041a4bb213dc5471e9609b4025829f218e0a5c334875f23f620b48938aef010a3ee42df93fb1c76139c240911f00062bc4894891f08de146489740858a8e3d2c13685a300960a7c8638297010a0a3c1f3875f0ece1d848fd872d0e2a09ec2b985cd0c3a14822a3c4cf2212151c17990328a8f133c1849109225a1a8c2a3450f8b4609b428786688abb168c136804907c1148601a85f908c21484a1e45478d2211e2042c08f011a151c89340838106014404245478b66431a298c8770a4b120c42c45238d2244b2290c0ff225113964a4854c899f1394267913089cb1324269801b056e52845ca44cf803605e40bb84d3099238ec272908d04c2133c7dc810f223e28dc69e44cf9c760a4c1479113218e133c02544e5886a014c6108083218e00fc36644d38992000a267c9890c551326028801a87b304342b7410f807e4ff421a810f07b106fe10881028363002c20040fd83b203f40d84199a12e09ac0df419583e606540cc44c5818625ba25bc4b709890aee0058002856b1844a6142b18c8e1a8a0c4c051056d039e07389e100a20adc54480e729422782073c0e7151105d610784fd0cd60d6c41940e794fe06244cc8a6700ca29f41ab820f01ce2a140a582b102ea1d1c3d583ed0e022a3a158c18914fa083c0738a8509fa2a34385948115024b9454587c90a7a2a3c54393b50186000c2e1418994fa039c542800b15161c1c533835701ae1eac4178d0d05762a32073c0e7151a19d438585631b8632d2073c18915161c340734189856229f2073d303133229fc53e82b115161c1407384c51506037c42e8a81094a062453342b181ce29fc2628a83056a0ac454044c5882e331c479849e85630d6c10782b0856b29f41ad80d70e0629fca408527198e266440b8a828563181425192fa81cf13144f08a89056a2a0c37193031332520454084a501ce0ac454587030bfe188c41087b116f229f2158c0e713c22a2415a8a830dc6002c308899914f252043e48a81151e14f453e84a50dfa2a1c1ad94cf111d039e4438a8d01ce2a341588a8b151a27845448d0d13320ad454184a7041a1bc435283350bfe4bec53e42b180a2185415842b58dc60ad49818998856b183c30d80f9056912de20b84b6898b52dc54444b78dc61bc4a39449780c6008222bc5e11689112e43284ce868b4e641a2431b8636020221ecdd90b324d1a219d47705b9108601b8af280cf019c6a794e71bf11006043802087f314f426085d10ad21ba4a4143e7806a08d21f0c02f25010f7e4e780b3157d0f6e0ad8a7f17360f9c5bf40198022006404143d794fe2e6c5038b7f0c062e4a1cdcce50d710e6620f84f8870f2b041158ab686f72aa462e8c590e32318a1b4c9cb133a264c4dd860313a10b961ed83d718310b5620f8806855b136435884d485432874149842084ff327461494df188509e63d58c9d0cde30a2115c5370a622aea114c311175d089e5608bbf18c5086655f8c61194a0c4465741618346135202ec05d02c107eea5c8b86839f33d45c541c9855a2f520a6cc251486053451041a389da16ec31e8682833f16e4025419999d60aa2092c4dd0851028605087f4820b02940828124830b29bc5958b33163a54340cc8b2882fb088402f8028829f05141cd41058a461172074c30119cd01c61538ae480a303a4088800b00a20dec074817700a2086408681a1015e012c03888a281d301442a382e524cd0396328919c80ef2cc40ad8f3480a301440888076818700cc0c24077843205f40288077028a216406180c90ee501de028811100ee008203ec0950bb609fa03bc00b00a20f4c181948709b1014602882190bba014410c8b6b034604140288219001601dc072830d02fe07ec0cf4077844e01dc03e8051020a0864005817f03e2053c0e484d506fe073c1cc86a301d107260a285ab1baa195c69f81330e6622c20c2c401030903a61a180e9103a43ec4ba882a81d317a40749140833f16ac0cf4105844e043408282190dca01440e48227079e05fc29380770432002c02593032b560a5c30c86e30a7a00542e482d50b890726113810500a20864005810d03421b9440880af029e0f4c2e1870f0bf224a40e48770844f0144010410580a204120e9c25d216104160f8821902fd01c614b801480a3068c038854702ee01441b2810506ca0da40cdc00b1ba904161f0814500fa13541158229014728dc5fa40518342028c2a3807100a20514005836b0e1e198c32d854700fa05dc086804b1156227408284cd0aa2066c0cf410582ee04344558219015e002c26883870252089a028c14500ee05dc10c830b09aa190ca6682dd054250b445080511021028e0d080a30a8e01c41b7814502ee0864086804b015e22ac30a8051020a179c1d740a38a8e01c41b7814502ee0f7ca4484d503a60864005810d014636740578227a3d6089c45240718a8e01dc038817700161e5413c43f59a720aa40ab8c3c879b1ba436f8cbe86f715dc47b41bf837e425a1aad3d70799))))) (q (q (q (ReplayFast.packedGroup 6 0x55c02c83f4825b4b24196412b866e04ba093c2b701a3012c30882a8815f15d42b8826f1a4102a6606800b136d01ce109805110c625fc096874d250d019e1d4806717de2db41d18bdc80cf09541d883bd17ad017613586c8806710dc013c051003601cc03380270222002c0198fc122ce44048a480350152458c095812722d100ce6a4805100ce009c0888115021a002c07c80331caa15ec7e3910722ae45443fc87890f6a1efc8b792650e5e01e486980d1228237644c49175015e18bc17681e509e21a242fc8c8306a21214047852f0fe60eb416382c31a460464187916d09de0172068c29305ce373203cc035051e50f2019c07300ce00cc0138111001603447d488951f7a00f47e181271f9204ac03c9538825716ac6238b590fe903460398067004e044400580a908c211c43fa803521fa45342f08b45024e142a054c0730b62019c013800b01f200d41309511015243f485f9105269e1a2c6ec806a815301cc1308027015245343fc95390f6e0bb438a84e10d0a03448b840a980e6009c00580a92196049c6ec9152824f0bb435340a980e609842d88027015254e49a782eb0d0a4114068c2df033501ce0338033004e044400580f91f0e42648499085212a424403984710152376484d40a98c5e0bb434581e480e741dc147808d2132168c0398471212101e61758f7680e711cc364818280cf019c21682250066044408a810d00e601e40d08127005203443ab80a90502012a068c10d022a049c005818d0bc60a1490481b880cf034421682250066009c0888115021a01cc03c800b01f217840958067024e00a405280af10b211f49a385c5089605620dccd3f125210cc215418d801617140ac94770c52160432f412b844a50bc053812a83074544a8890ca81a3118442c40679c8e019a019c00b0a96075c0c180d1004e01cc03c800b022a06341278111052e4fd4110810d01f217e423081db0066072c3fb847d09e500ce01980c303721d5c36241b9953e06e419141db87ba3eec86487292265060e0c181d780e6002c69f82588307002c2a5811100e604549fa8221021a01e40f682e90bf202bc64181d681a304440398115021a01e400586a30cae088469f825903b6090401484550bf21ccc379842c804f0144013835d10b20454954402780a2009c02581a1066a0454086807300f2060c0f082a30b861a8c32b80d10636192c094839283c3060c19a800b186617120c1c051066a0864005854b00960cd412781830b8601e40288027022a043419a81a10222002c49483930b1a1ccc351418380f201440138073022a043419a82410052012c127800b0a960444a92819d030602a40f08ce70cba215a013c335044208940138867116634ec45742198b8603420f6d3f50442044408a810d00164d1c69f85e12512075c14d418d9a7e4cb20a6c051078d02b6370831d003900ae9458c330f4d008e005870d25c64b44015920f03da079c10294a10a5e063425a853d099a02b439894890d3a1a8c1cd8227066a007c2bf845d11ea12ec0ad824307ae0da4172814d04320dec662802304e64bfa0c6c70d29424b8c90781ed031a1352113c6a30e624eec159800b0bf61ffc2f08cc5043312ec0ad8fcf1fa23f2c2318242831b0acc00592d110c616ac7408d1511361e6c4ef85c30976056c48383391f7500ae005870d25c612ec29e82190e1a4b8c29e93bb0566002c968825f241e07ac0f38205294214bc431802b0b563a0426687330ffe0fec22d864e8057002c25d815b044e2794121802b17aa0632113cc6318ba10ec554418d891e056c382835b097a0cbc5608ca7031a089a197d35d29321aa43458cc52a9100ae015868b20020ee47f4425f8e1a483c10292e32942002c29e89c902b608644f284fd1916326c64f93b518b5090e6498c8d1a8a315a09cc20104860d640f74129803e003c14085b6800b4394878833d02523d048768f9d0b5214ec3df876908e203e41368e1527261c6c00287f302724082094c0510252006c8664129825243ac876833d1f3a16a429d87bf0ed243c43db8715007a002c13588891de6503c87982df0d0a3752094c25f20f643b419e8f9d0b5214ec3df876921e20e0c086811500a608840288e0511be47c429483f700f2057c340812907b2006c01490cd065e067477982df24390cf6878833d21da3d0413685a904be41ec810838306e605ac877437380a2002c07c89fb0e36128c4fb433d84be41ec0288d0884bf0cf4264825e867b097c87290f10b4643341b987bf0ed20cf21b9c1111f3a14ec876433da1e2168c209902084bf3d04878825f005e011c02880f90b62168c7a2806905be1c7c39391f9102a1bdc2e7830f0d0a0cf41b990cc869f1b0c2c5427b866a008203ec5bd251101ae819913100fa423413085b104f63d2c1a785a3099e01ac38f872723f2205435988050b99133e13d85191e9509ee13d803d223d09ee2918fb9007e44a4898834f0b46133c6a39127223e118c6e4827a8a4744c489484cf221201f484685a3223e14ec3db871514ae44b21a7d11f069e44a4898807d211a09842d885a302223ee429d87b70e2a133c949852322110d3e819803901f201f484691310b6209847a5804700d21c7c8fc834f0491148623880ff095d14660b5912c882709746eb427ba21221e4819408580a6396203ed1310a8e) (ReplayFast.packedGroup 6 0x41342308463209617845f384e71d02352c58b827516ae2bf451b925d275903fe82a826d0b4602ac0319047209a03fc290847127264044377804909564122125cdd9203d0926795826d0492404413180472069092679582491ef203fc82642499e561fe43df87691c2a09b407c87b70e2a1ed490085a90ab639e480f824b0ada252ca3185ad2092017c12484812096437c2438437084d09260d08e79203e0b7c06a816904aa121c86f904b0bc2139c12484931a96189c2218e81146d095602f868505be109c96480030a56232481a424ba03e03e430e82492096437c253904c84930b7c6a3848109ce004449184571a960d1a023cf2b24c21efc3b4855b246e0b7c3db87150e4e1ed48fc85a1008e16c437b830f11dd091e01980028487412c231904c82fb312c0be41b9837253ec1a042418b4214ea116c22d201d08fe08c8938846b4eb402542279fbe069c8bd42258e7e0444272407f804e01fa098c01b02f2483a04cc099123e04c210cc2af0016136a0e5c6df039502b637880ac80af015c46641ff8cfa0e620f7d389022b002c08a41ed915a10ba0f2c2210d0d07862f883fe83b7085465d41cb8dd60e3a05cc0b901ce1d744d141b9840e08241058990822b130c0dc80510036178c0e58cef0bf206e401394211bb201441119431022204541f9883e839706e46ec80510396006c2f18051004e1a8c1a5806f074a50c43058008839706e46ec805100360c320dcc021066a17e42f183a51bb210dc0b88c5f09b213542a184b508a105266f99544821b0ed43c18fc5034e4102037c05100360434037814900960144013955300161a8c2d58d3f1252166c3ff827080df06e40a4802702be0a0c03741498372009c0a482831e2d0526013805100c604440869431001632ac4408051148e317c41c8c7d0096083c1f687ab0f1e30a478693bf057208ec2368149087a0c220a4cbf518be01445238abd185205240e541b98372009c0288a4718be0d5c59841b980a2006c088802700a2002c5238c5f041e3274440806303ca2af410a81db17ea07843d587470f1e06e4351854f12163afc32b939505b608fc13f41db80a2002c523820f03b632720f2c02700a2002c62f8063148e083c64e814b03962fd40edc1db26521d1c3d581e181ae32a20edc5c32519075e1478b948397083c1db87490aa506e68da9328831b0a7c02541839e460a3c7a1416788d221ba09acf3716610226655870518bd01862d185a9237d003601f81111a8d001e82f806120d600340108f2f20d60cd483980891f0204d407c843700c2001c2fc413580c20ada044c5a3031a018409a906301120a3c2a5902280c306e479781e120e606e479780611f021874017818d0b4639e481181cb02ce173440a87690cd23854146905708620b7c83981b91e5e06346dd85bf00be47c446681830881059e83981b91e5e06343138625001616b42d79063287247c40b385f10902000c0978510839741ac577905f051a415c298907108de252c59485af0902237c8314061a0e606e4797861d031a41ac07f8d8d20c616fc03041b98372072c83141b98372076c82f861d20e6364c0eb901883b7002c82f81cb20c6076ca2041cba0be41cc2d1861d03ca072ca3141e5a0e610240058dbb04d60984822901900a625ac0dc8087003205dc27c889e83b700fc7c0847120d5059e005861d02ce07949de907103b641ac237905e83cb3cbc14f902320ae0a34839826d0a1e418c8f88f5515d228dc18c856483b7076c00581671e5e063483941db8016059c797829f2046076c82b828d15e20786136907283b70a9414f800b02ce3cbc06a8dbb277a06f443a862720e615a4835826d03de17240c1953920bd059e0dc8166811309b4024802f07c208d491981ff0a1e08343af87030112504a027c16f04d20f82006d0730bf211843fc87bf0e5e0adc07c805102223e0403c9023001a41940538c212032006c130804e800f417c240906508c21fe425787b5203239e446f902320c6025400341358b7e04d20ebc05f0b7e06e4041803f1f0204d68358061a0e6075c02f813504d609b44668259208a3cbc4b5807d06320c7c0dc8b67146e006c0bc851b00c1075e14784ab204504d62d183e70ece1ef429d905e809f08ec822818d1e5e06e40eb804f171a0a3c149902320ae307c1c0837c809f11c482f400d8872076c80c84391f0241cc13081b915de0a3c81185e3254a00340418055009e04d4831400d9f0241cc13081b915de0a3c811843908c20034007800920be2cac6c984890c3a34fc213906283b741940dc80530706020c46f800f007e418c6108f810912408c1478b8e83af417c23087f90f6e1c543da91f92a72288c16f907309023e0414782932046415c05385ed183e308414b8381203201ac2d884e105c2091c3429045061e0dba0dcd05f0372072e40987bd281906e6839802700064114135906f0d224b942b6419b807e0b020c6d01920d6417c01782670b62168c023806904960c3c0c6953904c62a4c44982df1cca41120c6c04704ce16c40348249052e14847c085a308de41c49d485312046415c146887f0e3a1d842548c1a80d3011c13685a3005e1dbc8fc87250f7a203c0348403095215020c1c31f064a4114170806a82b332b429b8abc825f48bc3a99476800f48043e080490912001c20840599a72)) (q (ReplayFast.packedGroup 6 0x1c24330801d0cc219d4338928b02ce132c9e986770ce630cc16986a100ce0494a6880e9008d049625092028117034c69a86750016218c49885ef013a178406a93d3123a178c3398c330b561c24298833f0cc2019c045843729a2025c39f408b808634d433b86750ce619c494587090d0a002c431861d03da04946f5917b0116461c8ce803b17e62fc4205869e82cf151498c40d3813a1c2434c825b001616ac33085fb0906158c00183b2813b1c24005886309621894384800b123a027439882b8813b1cc435180ff0016000c48e80d504be19cc33a93d30852012c9d68deb026900260048786806317846a384810bed0026427800910da00c40b58854806321b4430803b0aae38740fb400980620154004803f10c202740b18db4806300c43c9409d8aae3874a064031813a218401881ad0f821ed420285a11e0236dc0ea8d30813b21b4430809d01a63c0204ec86101a600242d4940d031e1ed40b187c1013a34246f6403787f21b840e7400990da213c01b879f10c21eb42aa85a10012059c42481a91a663a62004c4cd001100de3d68861006e56cc3f087bb03ee213a0e7c6df039d078e05b80e6835b10340d68d3081a7034c97041d58aae05ac3e181ad8ab2155cad84031806200ec681418f8ab2155c28087eb0fe21f043dd818e813b15642ab841480131e6400488610f5a00dc427809d0f0d063e68f840e813b155c04e41678f5a212423a886081a748b4206409d831e48f203ac475035a1082004c00900ea17e4230848110621e8443087c724021ed43fc407590c2213c004883100161e6401e807501361e843e387cb24021da43da881b10d621dc424816710d9026e00584e709023c2406a4075801220c400585550aae01d44d889d913b60a3443588770982135a03ac0091062012c42780ab013a078c36a809b267601d4146826b15e9026e2ac8b2118e209b4904800d10a900260558799013a078c36a81150532002430e88611cf2169442788470b6200f413080d3135201d459040098f3202ac08a829903aa026c2f18861254a0024006885510da213c17d892683ab027436d855903aa078c36a89d50e72335214cd3a9022a02ac04e86db0ab215540ea81e30daa0c942fc848124120a644e98739199d0c969d4870d0c3a0a5c4308e790b4a213c42385b1007a0984069883b02621dac42a42999be61afc08a930b2a024b420edc0ed03b636aa13dc07b10f5023e42c8051011e4c841ae408f84f60cd4088800b0a9e12142f08298800b023404780048647085408b431d8852125412140d38d1a511c4444075842255c2034c21300a2499c03a807b01a601a2039c97f032601ca18dc00108490bae0aa923e85cf0a3c41642e585ca001c175806a85cb0bb447e41d385ca225202ec6c900ba074a172c25d04d63e520d0c1a1128d027e0d0809e8057068401542e183420d12092c1a1024901c60d0807085b706842e040d38342034a0e5c1a103950b1e0d0862c837706840dd41db8342076a161c1a107990b060d085e4857306843d342af83421a5214fc1a11a310a6e0d08ce4850b0684517428383422b62140c1a109bd09fe0d08a3484e30684585426f8342165a134c1a112d9099e0d087f68003068400042638342137212fc1a1097d096e0d084ac84ab0684246424b8342110a124c1a107e1090e0d08810847b068412d40fb834203ea118c2a72a810896386853f0acd07be0d08b00839f4e84260953e8383015472c414f953e039c087c23d039d011e023919a820f1ba408340e99102002c6f540998342084c492408b887e507c3ac40798342043a034c2130461013607483ce808f442c8cb917b009a4632021c043008e3cac8238069001a090a034d04700863de4238904c8087010c7bc806900f2411c123808b144654e4147824b0ac901e6034905504d6091c81a4069808e3cac0218f79006a41542d1806904d6098481a901100a6020c00780111842411c80f8407051e02343df84211b9a1cbc16f807906e203e41048a3b056e0684029896b097e2e6c35483a716fd01a603480431ef2415407c81152a22407a045d04700863de401a90550c3a41344a08a2316c216bc1479011209212ac80f406980d2010c7bc94c1071901a60349035048e010c7bc905516522e34130804b051e404414f901e80d3411c82a826b00863de45119539051e1c8c80f85e31d01010e0d080471e56415401f800d209a010c24180990e7e07bc04580ff00d240d207fc1a1044901a6825901f0bb607e4826826b00d2411c828803d0972070424385ad0b62368c684901080d3413482590490936122459c4043808e3cac006904b022200fc82a85a3208e00f420387b523f248040348043203e437c24494412091010e0238f2b022241546f9809b1cf24ea43c59011052e1f54130804323fd01a682a80471e56168c823803d080e1edc38a87bf0ed21ed490091f9001a00fc123903504d63bcc16f872305c216ac813863b00d239e49d487ff20220a5c2d68ef509c101a68258145203e038c86f85071a3a122490e8d8f2092107420d8757029d011e031802101fe3de4826904720aa092480880690d660a5c9d4901f00c62024123804715de118c13a904b162e352c273424980c603fc7bc880920aa411c2d08e79092e091c12a8b29049212049c988df0092412212acaef203e) (q (ReplayFast.packedGroup 6 0x5b44ad407f80fe020a02dc05b1661027e12d92a5013e122c1518d2706a502d605a81e2833712ec7fd40318062075c15b40318e26125c7a881a71f8600fc018861d229a066c8b787f91b261ed484a92010366076421685bf259236a427f8627025d076624b80851ea1069e30e914d033645bc2d08d93212a0634868828f011a069c10d913c8337075c8b184971ea211842c1847103363f0a0ebd16f22c6125c7a880f902223f0c2d1811521a20a3c046914d08e211ca0d3d163229a011c0d387448367456c243920921be4ea486840378a7a00da0d6c23501d104f607d83850495043608683870a6a14cc649410d991a08ac6534075848a0432026c03310c610dc02681ad0f9215aca50870d0c4a085c00d842d00ea01542df802b02260924266873310e501d603a804a8227159418684c508f101d60d6856b03ce1894386804d006610dca50854d03d60aa4245813d0036218c2f18931042e1f240d986330ffe3a0403a81b50aca044c27a41b38a924eea0d6c033056d057e2fc8d3f12521c42026c437009a006ca508d68809b00cc431815f0bf24eec2b581e7042e0f4c0d685ab19ee01320d6c15f0bf215ac10b83cf07a603cc0f587ef277610b4a6884d509da0c241c2825e82bf1524019838a812b0ca42f58a6480f707cc1ea407580ea0084230854d0e7e0adc2ca8081008e1c4c2bd879d0a1501d601084610a9a1cfc04385810afe15f4186830900f60b2c03a8289056e07ac093842d064e076412f80130d6221ca03dc309061a0084230854d0e7e33f42c0857d25120b741c0804b024e172405086a3107101d6184830d004211842a6873f010e16042be82cb056e15ac35181d900ea004c1e7947702be015c0dd407592861954aa64047804206cc04a804708c201d2023d03d031a407403d8f77051e02540238027206e40fc0d681d6808f2e340239036812b012c11880950c4e063480e8221054a01ec7bb820d041e17bc498420f851e0834230828505be373481b420d8b562eec81e903b0fde119c107903680f740f40c6901d001a01ec6844095a086063480e821f041a0ada03dd03b00f602542ed9039091212e481b420d804e0444106421f858616ac02982b90e160e5c2fa85e1207a0e0c037420f851e083c5ce877709120b9c5b19038841f16a43de853a836708b40d9903c80eb063480e80751eee00346849037207a40ec03d80950bb61b6481c4075a086168c1079041051e023481b8075206a086e147808d1b9a108416f87a2841f0a3c04685a308fa40dc81e903b048237343da874505be15948fd81a51dc609420ebd043000e1a8c345818d0d9e2e920d6c46108e2118c7bb819b207501ee81b84ab203a095ca1c829723e216fc56a8051207a011c0d6807b247e0adc31381d71eee351c06a85290be204ba0ebc7f90f6a47ec14782771b9a0de41d083cf206906b6255901d2872014402c81ad0436075c7bb420d9eee0a3c41541b3841a407481b80470ff2288c3da87bb051e48043f88f77022200fc6a3903b21be122481c81b3201e40fc684852902c611aa106c18d201e40dc0d9d043207a00f42d88047129654e49a7861d207e1a1416f868b1baa001a023c46308e240ec0068f76805b0f4c25d815b01aa3f64023802c81df14dc0d9927c808f018c25d80d507a6056c0778aef163a269459b8b2914de1c049958537008d03be043816300320ff413580531f760dc4024cfcb0086157c7d5402d81aa0f4c0ad84bb1fb23f5430e8f2100420cd407780491f9a09b42d783d302b62c7459b8b29160e29bc016868f0e6903be1e9815b00960a5c06a84bb1e423f640778f89163a2cdc5948b0714de1dac2cf873480930f4c0ad83350976035492e8fab04da2c7459b8b29160e29bc1768734805b01244098725005907de159927e805b00b402141f5822a1d6a0f6c5bf00be099a0ecc63301e506e668a825e821b043406b412da45e10ac2dd812c83130aec0fa40d78372083c06b800b133e06244f3820d03b22b1427e8a7100ca4ca43a387ab0fd22aaa06bc1d9158a06e406b84fd13ce2b245678aab2b5614bc29e81ed0d5e2b1a06bc1b90d0a29c43738acb041e0764562866b0d2e20d43d88aab041e214406b81f7133d083e555892d0371076655b8ac9159e076407341f780a2279a0fac04b2412178449841b9959207d407381b9159d07d65668181159107b60f689e700a2267c108809101cd07b6107835b019e039a0ecc1ed159606e600594a10f9206e4555852f0a7a0ef40ec41ed896e2b0c555818913ce083c1de828b133e4cf4297853d03b335145634189959252840c441d583ce187a0e7c0e127f5072602881f506d902f607c8005017904ee16c821f02760d4a0d6c03f2881063e1e481cc82d7002c43183cb020e49b20b4c00b10c6226a0b3c36d049e1712004c00926f10476004811c82c309bc12c415980e20dd2092c2cf07a503ce2f08e8109b2178474082b3085a04942f0854509aa35dc20b80f2824b002c2f0842d1d02000c35181251c06097c0e48d9b02c104962f082b31d02189428b87d307c6127c20b80f309a9034e0ad800b02b213ec65689cd157a317c5ca8c8f01661c0499d80db01be4b3c64c408b995a273455e8c5f172a1c0433f804783b20afa00ec08b01a634d40058863126217bc0b4809d0bc203542f186771866) (ReplayFast.packedGroup 6 0x12c05995a501820c6402c81d10bc24d1c00a40c1801612749c795308167002c08a8033012217140258051018e0dd412680c105be02cc02c801b01f203240d38c8515420eaa064c319028a04540058d4b072a06743ab85f90192217a063c0c10166002c08a80330122171411d8051066a0d9c69f833b1a26056c8f08c5f04f20f92060c00b022a02440258059028a01441bb8167055e01443ba8033076502ce02580eb00a2006c0b888588123012c07580510036002c04881710bf1024604880590066012c1538051003602cc43e8f34816754bc371804b01d6014400d80b281231b8c02580eb00a2006c00580910bf102ce0058033030a2cc4048c21d2a164bd202cc059022a002c04880b30196030410a80c7036e512c02581470b8902ce048853108a60f4a048c03300a2006c08b8115042a08741028d17066a02cc2978cc50d520f6c656809118bd02ce028801b022e07ac02c800b022a171422981c880b3014400d81150dd601640598d17198902ce02c805100360c8a02cc00b25a61bc41e7805900960a9c19980dd2922197a02cc6eb022a331200ad3ad022a055c02f8297002a01640ed92090bf2118498a84811a2e02cc27d82c905f218d2051c2110e0e1ce2000d4a1250e02249dd82b300a200044319331011603a43f78733050d0226028800111fe022c044836b0765022e069808a8113189431380cd11fe00040ad85f10bde014443180890eaa03841b78f35139a2e54051854308a5028e0ad84fb1e764b443e883df020212cc6508d45006d0226998800102b601440448127030e3cd2044c6a901121894313800102b617c42f78335031a028c6aa84fb18be32ac09b87a9101a1b2c65640a382b6053414284450145053604486a9066a0144431836523e2080c62f8cab026e1ea440681610c8e05320b0c6c71959053637a830a81c306343128627009617c42f781ef01c22d04662819f053e18ca066c00100a229bc58e8b37071a0c44597822516610006109814d0002033494393bb035a012c09a82a50dca0582066d28700a2084c431933102a20d4a000c213000217bc0258625019a4cc4109824302ea0c6a066c1f30326065406681ec82eb1fbc1a9847d09023afa000c04b277600046d192668003084c90485e123ca000418e41098a9e071c99194c081fb0c0c0e181f680cb0adc2fc8527169500de5cd8037129a4e2c6564037806e019459b403798c61c145cd95730f5e1d440ba8a4b06b60f046568c9f0e1a4b8c01b885d158204349a680fd021101960328a4b02eb5284656414f8afe163c2f082ee818711842c940b584d602c2059c14f0d8a030a03ac1cd00e9016e5d881b3034a05d40c489b30166035402d8bad016a28340c08bb709fa2e8c5dc8537200a14f45d78311170d06265dc81b3172e4cf45c3853d175e0c4405581888367039c98d8bb082eb2ec45dc8175176e23e4abe80e703f62e1c29f81bd175d05d65c3805b175a02d450681b302e906f638080b5141a081c1f587a9101a1ebc3d286dd18aa191c25a8cb8816b2e1c5d88bb9029a039c02889b30f8a56ac059853d0451016e05a8a0d00a226cc5d8814d01ce082401b8bb9175e14d45c381fb0622016c05981b38c8e158205acbb12636039c1038bb9170e07ec5d8874f006e2eba059c0b501662e8a0d4d0cf0f01001e00382e48027118406a8012800f0bd400341a78846149499e4189804e108a0bec83906ea00c20a3c2a504de099a078c1bd01e2051c010416d8606135a083c6df020d043e622810e820b0b04082414b8d460d2a050c461014103f610480fc828f04441404079822201e207fc08110720b2c19540ef87a603bc1e740f5886a006401f93a3072211942db40ef870a0c22035c04704d6097480b4007800e01ac17182e481bb01441ba40d784921cca058c0b101ae4c6c5a640b1969a02c453a8b53270e2cfc592800b1356084457b83bd276a3c245a440b195ee2c945a9800b13562d34058885d167d02c610888030f5220343d787cd0ea202cc18883bb01de14dc9ae8591249e02c43ef86ad0d560bec252875f29de4804223847a81af2cd415b8051169a2d445a98b2514ea0efc10580dd0a4e035c59f40dd964a49f43d7875113fa0efc10580dd1356355c2538b3f168612dc5ed8b471692052c29a80fd0629037659283bf24fa1ea4406933d0a4e2cfc2e9853d1691035e29b86d7260d02de1a680308153247407f896b1e6d02960e680d6800718740548bfb016e240c3128be9042230441598803077a1c043d787a9276a1cdc3bd8c09052a09cc0a380031782037413a816d037e2f643f78063261632cc6a581eb03f203d4a2a82d705a2010405240038c3a02a45fd80b717d230441de8701028e0acc9dd800b120648243998bf5000603cc0c484f4828f30043b6814682db10e430e80a917f602dc06e82110ef236045ec8c0917ea03cc6a540f1818a21ea01ec03d006a3f7a052c0f10052029490141238fb201ba052c0a506a5035e1e280d6817751dc0be94a8800b03e400280ba819b0334020405b8e0235741f44049aa920a341498fa68087136402d804300922cc4091953508ea323a024cfd907fa2cc2021c235039a13242428087003210d40b18043078a427c537404380861d8c2d585e1028a2cc49f581230c4e189416d8abd0cf606a432480488107)))) (q (q (ReplayFast.packedGroup 6 0x347b2802f000245248df826b04661d8438a87670e4a1d7c03091bb086e1a440b780af0c12235c027806d046e0f0c02280a2801b00048a482f1237e09ac14682330ebe48048fd839f028a044401f800d236205cc128911706f2416401c801b237a25846ac801d08c2031407185070a1246e4a158d8f0d0202ea00ec39f028a17e448e801d17fa026418b401b800245248df8037003500e607392d1035646f201bd05910f21d9c3a082f300723c0c8dd402d8df246ea00dc4cd2371005e26684f6802b178c4988132801f0084000c015056e005c007870d048e00540168625009604c40009209275a03dc04d93bb006e06348f893fb064204141a982171aaa006c08684bb0126008c35b4037801e1c34098802d002e091c00a8563004600da000c247001e1c340988001005a005c31280fd002a054c971920f0ac6008c3ba81e705fa0f3c01b818d073a1f4c25d8943138e3c9201bc70d241e07ac971815300960a5c30e8253024e02e467b8f931e4a401c2ce876a805b00b400b800f0e1a091c00a81310ac65284971802325a206341178ad109763c92016c017001e1c3412380150262158c971802325a2094c05c950d1fa9005e0078549002d006e5378b2f163a2cdc1c68310802f1f24007c015056e003c00a802d0086005c01b8f36802f091c007818d0092006c3ad804b002e17c42f780410c4a00b4313801510c6121404580591996005443180d7049e368202ccdcf0f19006e00780430036018c02c8017005a0074240928d11be3c5c1ba401b8092003c0c680170be217bc0218625005a189c00a8863048e021c02c8f4303060a3400e80e5251a006c0d74049848e2e5200dc04b054a00b400a801d02760c7c1ba40178096003c021801b0092189c79b84370082189400a93ad00ee03ec03882710152005c0618c8e80ef003c021801b00b2012479b8437031a189401686e900ee4eec0854077972a4a3400e873101fa1d6a02ccf6923ad0126007801b00863cdc21b802d00b25692020c625001e00540168247010e04d4007818d048e010400e801500ee15f402b93fb009101de123800f0082189c00a807704d2153c0454077801e063400a801d0c4e1ba433981cf00ae01265ca808b03761d6a020c247002a00b4043800f026a005401680870092218c18f80770a62012c02082a5049a06ec174828280ef189c024832104b600b400a886306ee257c025829f0b561af2024c02d06e9010e1238b30803700b400d403789a6021a016c2470c4e0054016800f011600040bc8043006e00040bc80850211010e00a802d001e022c312804b0be217bc0008179006e01f415582a50b1205ec04440378116189402585ef01ea0654a35402d800200540b1800f005a0b7c1b28627006e1ba4090806101162cc40d290ad0e76057201bc62700960d9400a800102f205dc00c825f04b6027c2e493bb0bf64fe42d5837e805b003c016800102f205dc00a8019006e1ba4056800f002a022c02182f717e9010e93683cb0bc64a940fe40378c4e000412d82b3277617ec04593f90b5613a2016c015000210d4025920901ee35bc0d081970059003e123804b00ee005462f804303222e540248037012217c42f78335056a01ec0078017003e113c05385b712d65694313825f0d5232b405980cf03c213ec124864111b101ee00a80771662010c0438b95006e012404885f10bde117c060807b098e14743198b4106ea4a34127825280f701240488037172a010c03b8015166217bc22f85f1056a021c23e8481059a189c03d886301661d5412788ec818317bc22f85f1056a0054043847d0902218c2f584c1059a097c476807b2b4a093c0ef837480f70aa4148807b02da0d5203bc03700921124048860f002a010c23e85f10bde218c313804b00ee03dc665866101ae0db46bc824f0932134203bc627002a021c226860f08fa12042f885ef10c6012c1bb83750eaa03040ab8c1f2732063c03b4043812200040bb8015003210d4024803708fa218c4b88043089207fc6b540438092024401b847d09020ecc00a8001086a182c18194c105fe13442f7886308be1304721851f0a3a35cc55080e1008503069d685f10bde183c3aa8d39049e0c7c31986410d6900de09f8091006e00043128627009217c42f78015172a32b406088df0096317c0c883bd016601c40f086a904921904a69935c816732b462f83bd0322218c1ba88cb16821aa405940c1876603040488cad172a00dc0008b3118be0dd41de8f3505fa314412940c1802a01240488cad172a00dc00086270be217bc43188cb04be1aa462f8191077a02ce49083ee806f2e5462f8cad077a0054048813f066a317c5ca8049195a16d43d4880d018202cc01b40c18e0214bc9578543194102ce00e8484806f317c65581370f5e1cdc03189cd042200dc0598c9901be040c0558484816714bc2a18d45194102260d080888123005415b404981d2005471193bb0092016400a8863009604fc0ab80a712e1016631393bb0566183c00a886307064fec02b85e10e66127c2fd805f1a7250e44b588d506ee0564082835312be24543909276809300544318001086a25c409f401580a2006c005804b01d60054024821d0921012600a800b022a00cc02c8051003617e42418b95009208e415040158066014400d8091001604542e280c706ea) (ReplayFast.packedGroup 6 0x1c000800f001a0044159841d083633dc2fd816900fe189c025803f025e07141d74015801a106c00088910022001c005924309820acc02688630002135426885ab03ee1ccc2a28cf71a2a246c32c8304801b001c0058001004210040e080190d26003444881130b56529c93f8305002a490c32c949f0b761ffa00ac00b000e00040108401001a07043498891022633c421a80150b0e17843f79374802b16ac0aa800b10c617ac2fd82d5002e1f72006c001001610040108cf10032330c6b98afb277604fc8f7847d1ad5001e0058001004200a4003802f086a182a003c01f0c4e000401080550016001c2008cf10fde09fc6b986e9002a4a12003c0112776007c01486270c4a00040108055001604fc2159477000e097c27684d4800f00043518021001a012c026800100420f2c1a18265053a04a409380070e7e02845fd401f8c4e1894000802100aa002c2df9289003e00bc43983830a5200ac09684ed189604f200fc0210b7e4a242008cdd003d00be00880f2805716fc0008021251200a4439852909da523412f86b109b100a631386250002008402a800b10c600a411d85bf287200ac44580d724120362014c001004201540058863005234d44988c15005b178409f40298c4e189412485ab000200840058863050a35ec16f802908021534008804d01e61cfc9dd8e8119ee345412d80d101b607cc0fc832b058e068c20b852d09a215441a481a503221fd40238ba1035217f41008c2f023a050a014c6250c4e16ac6bd82490002002c43194a1257a075401485bb03461a0c06b86330a5a134417585508053000467886270b560084005825f1a2a004421a82e1024d007e01085bf0a2a4a2200ac001004213b400a841f277600040058401086a01e42ee8213003e133444b401f800203bc12f40158002002c4318401004217749ba81eb04261fbc1e783d30c7206d409340118c4e18942f785f10016218c000842d002a00a41428011095616fc02f81e523e2015c3a981070a1a04b43f7816b00ce020424091e307ba1caa008c5ef0016218c00a80290c4e18941428011047a18cc19486f4802317bc2f8800b10c6005401486270c4a0a140088095055a06ba008c001009a17bc0058863002a00a43138625050a1184003847900223614584816305361dc402e823f00d5005631386250002005411e82490611005600585f10bde1894313802d00020084216802f00aa18cc131800d003e072c00a87e30cb100562f880010bde002c216802d00421894313804d005e18cc1948263003e072c35489871b1e1344297860d000217bc00588631262189415481f919e203fc0be8015282e064406793e8803f002c2168001005a00842f788631262189431385f1009a00bc319832904c61aa42dd8419060a0e7c00f923b07120f240258127025207e467893490fba03fc0be8015032214bc1e893e8803f10b4000802d004217bc31286270c66098c360854302921344289803f003e1f8c2db401f800217c40168021001610b42f78863126218943138055009a00bc319832904c6003418286c10a86134428980ab096a0e7c32386a90812007c30b80b115ea2d3c37e86c71082210c3f3877d09c60a541b18b18803f00040168021085a0154313863304c617bc0058863126218942f8804d005e0ca4006854309a2144c01f807f02c60c1407884b50a0e0e7c32386a90832018c16f840908c2007c53980b113522bd45a786fd0d8e211439b8bcb10d1007e000805d033201ac01d87b30f7e1eec3a187f11002050428285010a72046c33684eb0dfa39fc3f24011858a185ca9c400d90c60c24186838504aa004400f800d19f900be43180010cf60af4281832d03f21534165848b024d00b621686270c4a17bc2f8800b10c600042df805f03ca47c42cd8057020e1d4c09694af0c6e1fbc0f881e908fa12040e383cf060d000e001821880530004498401d911a4dd200dd28d006100563108a60801b09ec0928028801346fc0009149005e003400490e70002088c00d91c10b56005200dc00105610026000801b0d4600248bd8001229246fc135806120b200d488b8301005a0c3ca768119003900b60009149237e416443c87650f2e0bcc00d868504d600b41b04035a0b2047c0009149237e09ac030801d810646ea00dc001229246fc13580b10002452401791be801b00048a480b5237d00260048fdf001a00048a482f1073e1bec00d84610bf202741868478803700048a482f1237e09ac14682330eca202c00686fb00123f7c8e0801b09060d3c8de401b8bf202745d24009801a47042d3800122920bc41468e8b006a02343c8875f0ece1d943b091fb0e5a202c3cb871500364a3c12882770ae615e42eb85d9237e1bec135864d0b961bfc36180090c46207c40c87cd0efe11dc05f943d077e20f4189835e80370de400d800d23821e443b3872d011a00d414685f908c2043c05f401b801a47043c887610e2a00048a4861d237e1bec135856c801b00048a482f1051a46fc030826b04661d7c3b091fb0e2a00347ef801b251e15cc00e861d0b9600be34891ba803b0a340068fdf003600048a482f1237e09ac119875f23f64a3c2ea827d236200f43b3872d0b5617cc5ac84611cf646f200dc00d051a00041bc9059073e089c073869323761be4095400d851a00048a482f10156)) (q (ReplayFast.packedGroup 4 0x360068f7d1fbe31241358ffe801b00047e04003804a014400182b6800f0034001c00b10c618943138013002a000449880030be22e546558cad0dfa0044240847d002e003c47b89cd157a1f3c650800700a61fec0f740118002002c20080030016004c656800110c600544988cab0dfa2e5400789cd0032084c0084019957a1f3c6508543090a10d49d14007972a100459888f70316074a001c007002603a40018625093e00046788017800206c200ac0070006002c43185ef029e03a2009c0010c4e4aec0d84007800e000c11a4007800610b400980071959004e313800b0f921524971802325a2066a003c00f00c6002c4e68b9518be001c64c401182a205fa006c0030859001e1088853260248e2001c013000e003400580110c4a005400b801900e64eec0008003009a218c31381c50fde178406b8931061a159436880b68033025c9c24017886e003200ac00d00224eec00080030029004e001800d002200049dd8013002b10ac02a80208027001c00588630002004c2bf85ab1262044a009c00d002200b42fd4003801a105c0008891009a0044003800b002a35dc001815500d203542a8801300ea04e40524003801a004400a804d0006154419884d10b5613b40dc4003801a105c000804d0022001c00b85ab061a1594001814a802f) (q (ReplayFast.packedGroup 3 0x3c001800b022a1a8c61985f90246118423e8009001a018401e84070f7e1cbc05e80050eb60694483401180061a8c02880272aa60444005815e801f3434001c00310b24cf42a48003804e0144001835d0035000e001806f01da35e4028804b241254bc0139553001617e4494888d0cc9000e013801100c6003c65585c70006459a007c009001e002c0ee87d6801f003c028803308b200047a7400f804e1324088800f00a22c1caaa845915de10fc3ac8165219d003e0078027022207d457740118002002c032847f02220044005805b0d4604540fa90cf011e241a008c00b00b6014403286ed00020454867811108fd) (ReplayFast.packedGroup 1 0xe0adc00080210992000c013800500a2554c088800b0d4630cc2fc815f1a7e0072002c0110222)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34481 : (runProg 6 (evenMask 217) (s34481,get4 s34481 0) p34481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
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
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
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
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h18 h36 h48 h74 h84 h86 h88 h96 h98 h104 h106 h108 h116 h118 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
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
  have u82 := (R u18 Z864 18)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s34481 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3746,(R Z7021 u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z755 79),(R Z4939 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5562 u48 48),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u63 Z2808 63),(R Z6312 u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z189,Z4116,(R Z7304 u116 116),Z189⟩,⟨Z1063,(R Z5079 u86 86),Z1063,Z1063⟩,⟨(R u118 Z1960 118),(R (R (R Z5749 u48 48) u96 96) u126 126),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u127 Z3063 127),(R Z6535 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z368,Z4404,(R Z7571 u104 104),Z368⟩,⟨Z1321,(R Z5222 u84 84),Z1321,Z1321⟩,⟨(R (R (R Z2264 u36 36) u42 42) u48 48),(R Z5958 u74 74),(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z2264 u36 36) u42 42) u48 48)⟩,⟨(R u63 Z3268 63),(R (R Z6679 u108 108) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4696 u48 48),(R Z7693 u98 98),(R (R Z615 u74 74) u108 108)⟩,⟨Z1478,(R (R Z5364 u86 86) u96 96),Z1478,Z1478⟩,⟨(R u113 Z2527 113),Z6100,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3538,(R Z6900 u74 74),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3832,(R Z7074 u74 74),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4981 u36 36),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1809,(R (R Z5607 u96 96) u126 126),Z1809,Z1809⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z6410 u98 98),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z233 65),Z4178,Z7347,(R u65 Z233 65)⟩,⟨(R u88 Z1158 88),(R Z5134 u48 48),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2029,(R (R Z5779 u36 36) u48 48),Z2029,Z2029⟩,⟨(R Z3120 u108 108),(R Z6556 u98 98),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4470 u96 96),Z7597,(R u1 Z415 1)⟩,⟨Z1376,(R (R (R Z5264 u48 48) u84 84) u96 96),Z1376,Z1376⟩,⟨Z2340,Z5998,Z2340,Z2340⟩,⟨Z3352,Z6720,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z660 79),(R Z4767 u126 126),(R Z7718 u108 108),(R u79 Z660 79)⟩,⟨Z1501,(R (R Z5386 u48 48) u86 86),Z1501,Z1501⟩,⟨(R u49 Z2544 49),(R Z6139 u74 74),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3595,Z6940,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z3876,(R Z7114 u74 74),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨Z925,(R Z5012 u36 36),Z925,Z925⟩,⟨Z1893,(R (R Z5662 u96 96) u126 126),Z1893,Z1893⟩,⟨(R u113 Z2955 113),(R Z6454 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z275,(R Z4246 u84 84),(R Z7413 u98 98),Z275⟩,⟨(R Z1256 u17 17),(R (R Z5156 u36 36) u126 126),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u106 Z2110 106),(R (R Z5813 u48 48) u126 126),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3175 u126 126),(R Z6602 u104 104),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4542 u96 96),(R Z7640 u116 116),(R Z483 u42 42)⟩,⟨Z1400,(R (R Z5288 u48 48) u84 84),Z1400,Z1400⟩,⟨Z2378,Z6039,Z2378,Z2378⟩,⟨Z3418,Z6785,Z3418,Z3418⟩⟩,⟨⟨Z713,(R (R Z4855 u48 48) u96 96),(R (R Z7753 u98 98) u104 104),Z713⟩,⟨Z1517,(R Z5427 u48 48),Z1517,Z1517⟩,⟨(R Z2645 u116 116),Z6234,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3642,(R Z6975 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z139,(R Z4046 u126 126),(R (R Z7140 u74 74) u108 108),Z139⟩,⟨(R u18 Z974 18),(R (R Z5053 u48 48) u126 126),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1924,(R (R Z5715 u36 36) u96 96),Z1924,Z1924⟩,⟨(R u106 Z3007 106),(R Z6495 u98 98),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4298 u48 48) u86 86),Z7440,(R u15 Z314 15)⟩,⟨(R u18 Z1290 18),(R Z5188 u48 48),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2204,(R Z5856 u126 126),Z2204,Z2204⟩,⟨(R u127 Z3249 127),(R Z6640 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z562,(R Z4606 u48 48),Z7666,Z562⟩,⟨Z1418,(R Z5327 u86 86),Z1418,Z1418⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6071,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3489,(R Z6836 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z738 15),(R Z4905 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5533 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6272,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3703,(R Z6995 u98 98),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3771,(R Z7031 u116 116),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),(R Z4943 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,(R Z5577 u48 48),Z1765,Z1765⟩,⟨(R u63 Z2826 63),(R Z6322 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z193 u84 84),Z4130,Z7323,(R Z193 u84 84)⟩,⟨(R Z1074 u86 86),(R (R Z5084 u48 48) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1978,(R Z5753 u36 36),Z1978,Z1978⟩,⟨Z3083,(R Z6540 u98 98),Z3083,Z3083⟩⟩,⟨⟨(R Z379 u24 24),(R Z4420 u126 126),Z7577,(R Z379 u24 24)⟩,⟨(R (R Z1338 u74 74) u82 82),(R (R Z5231 u48 48) u84 84),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2300,Z5968,Z2300,Z2300⟩,⟨(R u127 Z3295 127),(R Z6688 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4718 u48 48) u126 126),(R Z7700 u108 108),(R u15 Z620 15)⟩,⟨Z1482,(R (R Z5371 u86 86) u96 96),Z1482,Z1482⟩,⟨(R u113 Z2531 113),(R Z6112 u74 74),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3555,Z6921,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3848,(R (R Z7097 u74 74) u98 98),(R u65 Z34 65)⟩,⟨(R u18 Z876 18),Z4989,(R u18 Z876 18),(R u18 Z876 18)⟩,⟨Z1815,(R (R Z5613 u36 36) u48 48),Z1815,Z1815⟩,⟨Z2912,Z6420,Z2912,Z2912⟩⟩,⟨⟨Z244,(R (R Z4191 u84 84) u86 86),Z7352,Z244⟩,⟨Z1181,(R (R Z5138 u36 36) u96 96),Z1181,Z1181⟩,⟨Z2046,(R (R Z5783 u36 36) u48 48),Z2046,Z2046⟩,⟨Z3124,(R Z6566 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),Z4494,(R Z7617 u104 104),(R u65 Z447 65)⟩,⟨Z1383,(R (R Z5268 u36 36) u84 84),Z1383,Z1383⟩,⟨Z2344,Z6008,Z2344,Z2344⟩,⟨Z3372,(R Z6728 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z689,(R (R Z4780 u48 48) u84 84),(R Z7727 u116 116),Z689⟩,⟨Z1505,(R (R Z5396 u86 86) u126 126),Z1505,Z1505⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R Z6144 u74 74) u104 104),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3615,Z6959,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R Z7119 u74 74),(R u1 Z92 1)⟩,⟨(R Z940 u17 17),(R Z5019 u36 36),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1899,(R Z5683 u48 48),Z1899,Z1899⟩,⟨Z2976,Z6464,Z2976,Z2976⟩⟩,⟨⟨Z286,(R Z4255 u86 86),Z7423,Z286⟩,⟨(R Z1261 u17 17),(R Z5161 u48 48),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R u106 Z2116 106),Z5826,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3200,(R Z6612 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4551 u96 96) u126 126),(R (R Z7645 u98 98) u104 104),(R u15 Z518 15)⟩,⟨Z1404,(R Z5305 u84 84),Z1404,Z1404⟩,⟨(R u106 Z2385 106),Z6044,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3437,Z6812,Z3437,Z3437⟩⟩,⟨⟨(R Z720 u74 74),(R Z4862 u36 36),(R (R Z7767 u98 98) u116 116),(R Z720 u74 74)⟩,⟨Z1532,(R (R Z5472 u36 36) u126 126),Z1532,Z1532⟩,⟨(R Z2668 u36 36),Z6246,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3668,Z6981,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4056 u84 84),(R (R (R Z7155 u74 74) u104 104) u116 116),(R Z164 u36 36)⟩,⟨(R u18 Z984 18),(R Z5059 u84 84),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1929,(R Z5723 u96 96),Z1929,Z1929⟩,⟨(R u63 Z3019 63),Z6504,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4326 u96 96),(R (R Z7448 u98 98) u108 108),(R u79 Z331 79)⟩,⟨Z1294,(R (R Z5194 u84 84) u86 86),Z1294,Z1294⟩,⟨Z2214,(R Z5862 u126 126),Z2214,Z2214⟩,⟨(R u127 Z3253 127),(R Z6651 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z579,Z4626,(R Z7672 u104 104),Z579⟩,⟨Z1430,(R (R Z5336 u48 48) u86 86),Z1430,Z1430⟩,⟨(R Z2504 u104 104),Z6078,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3496,(R (R Z6864 u104 104) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z743 79),(R Z4917 u48 48),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1629,(R (R Z5538 u48 48) u96 96),Z1629,Z1629⟩,⟨(R u113 Z2743 113),Z6280,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3724,(R Z7000 u98 98),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R Z7057 u74 74),(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R (R Z4951 u86 86) u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1788 u36 36),(R (R Z5583 u48 48) u126 126),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2841 127),(R Z6338 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4146 u96 96),(R Z7333 u98 98),(R u1 Z206 1)⟩,⟨Z1084,Z5102,Z1084,Z1084⟩,⟨Z2001,(R Z5759 u36 36),Z2001,Z2001⟩,⟨Z3091,(R (R Z6544 u98 98) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u88 Z391 88),Z4448,(R Z7585 u116 116),(R u88 Z391 88)⟩,⟨Z1343,(R (R Z5237 u36 36) u84 84),Z1343,Z1343⟩,⟨Z2326,Z5984,Z2326,Z2326⟩,⟨Z3317,Z6700,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z645 79),(R Z4740 u96 96),(R Z7707 u108 108),(R u79 Z645 79)⟩,⟨Z1492,(R (R Z5376 u36 36) u86 86),Z1492,Z1492⟩,⟨(R u113 Z2535 113),(R Z6124 u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3577,Z6926,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R (R Z7104 u74 74) u116 116),(R u1 Z39 1)⟩,⟨(R u18 (R Z885 u17 17) 18),(R Z5001 u126 126),(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z5628 u48 48),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u49 Z2930 49),(R Z6432 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z256,(R Z4204 u84 84),(R (R Z7359 u98 98) u116 116),Z256⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5145 u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R Z2055 u36 36) u48 48),Z5791,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u63 Z3128 63),(R Z6575 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4516 u36 36) u96 96),(R Z7631 u116 116),(R Z455 u74 74)⟩,⟨Z1392,(R (R (R Z5273 u36 36) u48 48) u84 84),Z1392,Z1392⟩,⟨Z2356,(R Z6019 u116 116),Z2356,Z2356⟩,⟨Z3392,Z6764,Z3392,Z3392⟩⟩,⟨⟨Z695,(R (R Z4795 u48 48) u86 86),(R (R Z7741 u98 98) u104 104),Z695⟩,⟨Z1509,(R (R Z5412 u48 48) u86 86),Z1509,Z1509⟩,⟨(R u49 Z2598 49),(R (R Z6152 u74 74) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3619,(R Z6964 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3980,(R (R Z7123 u74 74) u108 108),(R u65 Z116 65)⟩,⟨Z962,Z5030,Z962,Z962⟩,⟨Z1911,(R Z5703 u48 48),Z1911,Z1911⟩,⟨(R Z2989 u42 42),(R Z6474 u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z295,(R Z4266 u86 86),(R Z7429 u108 108),Z295⟩,⟨Z1273,Z5166,Z1273,Z1273⟩,⟨(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108),Z5830,(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108),(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108)⟩,⟨(R u63 Z3232 63),(R Z6620 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4568 u36 36),(R (R Z7649 u98 98) u116 116),(R u79 Z543 79)⟩,⟨Z1408,(R Z5310 u84 84),Z1408,Z1408⟩,⟨(R Z2398 u126 126),Z6056,(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨Z3456,(R Z6824 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4867 u36 36) u126 126),(R (R Z7800 u104 104) u116 116),(R u15 Z726 15)⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z5511 u36 36),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R Z2672 u36 36),(R Z6254 u98 98),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3684,(R Z6985 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z172,(R Z4084 u36 36),(R Z7169 u74 74),Z172⟩,⟨(R Z995 u24 24),(R Z5064 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1937,(R (R Z5728 u48 48) u96 96),Z1937,Z1937⟩,⟨(R u127 Z3045 127),Z6519,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4354 u48 48),(R Z7465 u116 116),(R u79 Z341 79)⟩,⟨(R u18 Z1299 18),(R (R Z5199 u84 84) u86 86),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2235,Z5879,Z2235,Z2235⟩,⟨(R u127 Z3257 127),(R Z6663 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z586,Z4674,(R Z7681 u108 108),Z586⟩,⟨(R Z1443 u96 96),(R (R Z5341 u86 86) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2511 49),(R Z6084 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3512,(R Z6878 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4926 u84 84) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5543 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 Z2791 118),Z6290,(R u118 Z2791 118),(R u118 Z2791 118)⟩,⟨Z3729,Z7010,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R Z7067 u74 74),(R u65 Z25 65)⟩,⟨(R u79 Z789 79),Z4970,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1797,(R (R Z5598 u36 36) u96 96),Z1797,Z1797⟩,⟨(R u127 Z2850 127),Z6402,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4168,(R Z7340 u116 116),(R u65 Z225 65)⟩,⟨(R Z1150 u24 24),(R Z5111 u48 48),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2024 u104 104),(R (R Z5764 u36 36) u48 48),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3101,(R (R Z6550 u98 98) u108 108),Z3101,Z3101⟩⟩,⟨⟨Z406,Z4460,(R Z7591 u98 98),Z406⟩,⟨Z1369,(R Z5252 u84 84),Z1369,Z1369⟩,⟨Z2330,(R Z5991 u98 98),Z2330,Z2330⟩,⟨Z3325,(R Z6713 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z656 79),(R Z4752 u86 86),(R (R Z7713 u104 104) u108 108),(R u79 Z656 79)⟩,⟨Z1496,(R (R Z5380 u36 36) u86 86),Z1496,Z1496⟩,⟨(R u113 Z2539 113),(R (R Z6131 u74 74) u98 98),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3589,Z6935,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3868,(R Z7109 u74 74),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 (R Z889 u17 17) 18),(R (R Z5008 u48 48) u96 96),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1871,(R (R Z5653 u36 36) u96 96),Z1871,Z1871⟩,⟨(R u113 Z2946 113),(R Z6440 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z267,(R (R Z4216 u36 36) u84 84),(R (R Z7389 u108 108) u116 116),Z267⟩,⟨Z1235,(R Z5149 u36 36),Z1235,Z1235⟩,⟨(R Z2104 u42 42),(R Z5806 u126 126),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3163 127),Z6588,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z471,(R Z4534 u96 96),(R Z7636 u104 104),Z471⟩,⟨Z1396,(R Z5277 u84 84),Z1396,Z1396⟩,⟨(R (R Z2369 u42 42) u48 48),(R Z6030 u74 74),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨Z3399,(R Z6774 u108 108),Z3399,Z3399⟩⟩,⟨⟨Z706,Z4824,(R (R Z7748 u98 98) u104 104),Z706⟩,⟨Z1513,(R (R Z5416 u86 86) u126 126),Z1513,Z1513⟩,⟨(R u113 Z2633 113),(R (R Z6160 u74 74) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3635,Z6970,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4012 u36 36),(R (R (R Z7130 u74 74) u98 98) u104 104),(R u65 Z127 65)⟩,⟨(R Z967 u84 84),(R Z5043 u48 48),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1919,(R (R Z5709 u36 36) u96 96),Z1919,Z1919⟩,⟨Z2995,Z6490,Z2995,Z2995⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4276 u36 36) u86 86),Z7435,(R Z299 u86 86)⟩,⟨Z1285,Z5178,Z1285,Z1285⟩,⟨(R (R u106 (R (R Z2188 u74 74) u98 98) 106) u108 108),(R (R Z5834 u48 48) u126 126),(R (R u106 (R (R Z2188 u74 74) u98 98) 106) u108 108),(R (R u106 (R (R Z2188 u74 74) u98 98) 106) u108 108)⟩,⟨(R u63 Z3239 63),(R Z6632 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4576 u36 36) u48 48),(R Z7660 u104 104),(R u79 Z551 79)⟩,⟨Z1412,(R Z5315 u86 86),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6063 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3463,Z6830,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z732 15),(R Z4890 u48 48),(R (R Z7826 u104 104) u108 108),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5528 u48 48),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2718 49),Z6264,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3691,(R Z6989 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z180,Z4098,Z7296,Z180⟩,⟨(R Z1045 u17 17),(R Z5073 u86 86),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R Z1948 u54 54),(R (R Z5739 u48 48) u96 96),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u127 Z3056 127),(R Z6524 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z353,(R Z4384 u36 36),(R Z7482 u108 108),Z353⟩,⟨(R u18 Z1306 18),(R (R (R Z5207 u84 84) u86 86) u126 126),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z2240 u108 108),Z5911,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3263 127),Z6672,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z608,Z4684,(R Z7689 u98 98),Z608⟩,⟨Z1447,(R Z5360 u86 86),Z1447,Z1447⟩,⟨(R u49 Z2518 49),(R Z6091 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3527,(R Z6890 u74 74),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4933 u48 48) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5550 u36 36) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),Z6302,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩,⟨Z3737,Z7015,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R Z7024 u116 116),(R u1 Z5 1)⟩,⟨(R u79 Z757 79),(R Z4940 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1735 u36 36),Z5564,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u63 Z2811 63),Z6316,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4120 u126 126),Z7306,(R Z190 u84 84)⟩,⟨(R Z1070 u86 86),(R Z5080 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u118 Z1970 118),(R Z5750 u96 96),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z3068,(R Z6536 u98 98),Z3068,Z3068⟩⟩,⟨⟨(R Z374 u24 24),(R Z4406 u48 48),Z7572,(R Z374 u24 24)⟩,⟨Z1327,(R Z5223 u84 84),Z1327,Z1327⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5959 u74 74),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3269 63),(R (R Z6680 u108 108) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4712 u48 48),(R (R Z7694 u98 98) u116 116),(R Z616 u108 108)⟩,⟨Z1479,(R (R Z5365 u86 86) u96 96),Z1479,Z1479⟩,⟨(R u113 Z2528 113),(R Z6106 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3539,Z6917,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3842,(R Z7081 u74 74),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4982,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1812,(R Z5608 u36 36),Z1812,Z1812⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z6411 u98 98),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z237 65),Z4184,(R Z7348 u108 108),(R u65 Z237 65)⟩,⟨(R u88 Z1159 88),Z5135,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2033,(R Z5780 u36 36),Z2033,Z2033⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z6558 u98 98) u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4472 u96 96),(R Z7602 u116 116),(R u1 Z423 1)⟩,⟨Z1377,(R (R Z5265 u84 84) u96 96),Z1377,Z1377⟩,⟨Z2341,(R Z6002 u104 104),Z2341,Z2341⟩,⟨Z3355,(R Z6724 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z669,(R (R Z4768 u84 84) u86 86),(R Z7720 u116 116),Z669⟩,⟨Z1502,(R Z5387 u86 86),Z1502,Z1502⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6140 u74 74),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3596,(R Z6941 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3877,(R (R Z7115 u74 74) u116 116),Z88⟩,⟨Z934,(R Z5015 u36 36),Z934,Z934⟩,⟨Z1894,(R (R Z5668 u36 36) u48 48),Z1894,Z1894⟩,⟨(R u113 Z2956 113),(R Z6455 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z277,(R Z4248 u84 84),(R Z7416 u104 104),Z277⟩,⟨(R Z1257 u17 17),Z5157,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u106 Z2112 106),Z5823,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3196,(R Z6603 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R Z484 u42 42),(R Z4544 u96 96),Z7642,(R Z484 u42 42)⟩,⟨Z1401,(R Z5290 u84 84),Z1401,Z1401⟩,⟨(R u106 Z2379 106),Z6040,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3420,(R Z6786 u104 104),Z3420,Z3420⟩⟩,⟨⟨Z717,(R Z4857 u96 96),(R (R Z7754 u98 98) u108 108),Z717⟩,⟨Z1518,Z5429,Z1518,Z1518⟩,⟨Z2654,Z6236,Z2654,Z2654⟩,⟨Z3647,(R Z6977 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,(R Z4048 u126 126),(R Z7144 u74 74),Z141⟩,⟨Z978,Z5054,Z978,Z978⟩,⟨Z1925,(R (R (R Z5716 u36 36) u96 96) u126 126),Z1925,Z1925⟩,⟨(R u106 Z3011 106),(R Z6496 u98 98),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4300 u48 48) u86 86),(R Z7441 u116 116),(R u15 Z317 15)⟩,⟨Z1291,(R (R Z5189 u48 48) u126 126),Z1291,Z1291⟩,⟨Z2210,(R Z5857 u48 48),Z2210,Z2210⟩,⟨(R u127 Z3250 127),(R (R Z6642 u104 104) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z565,(R Z4608 u48 48),(R (R Z7668 u104 104) u108 108),Z565⟩,⟨Z1420,(R Z5328 u86 86),Z1420,Z1420⟩,⟨(R (R Z2501 u104 104) u108 108),Z6072,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3491,(R Z6840 u98 98),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z739 15),(R Z4910 u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5534 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6274 u108 108),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3716,(R (R Z6996 u98 98) u108 108),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3773,(R Z7053 u74 74),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z761 15),(R (R Z4948 u48 48) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1782,Z5579,Z1782,Z1782⟩,⟨(R u127 Z2834 127),(R Z6323 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z194,Z4138,Z7326,Z194⟩,⟨Z1075,(R Z5085 u86 86),Z1075,Z1075⟩,⟨Z1980,(R Z5755 u36 36),Z1980,Z1980⟩,⟨Z3085,(R (R Z6541 u98 98) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u88 Z382 88),(R Z4428 u96 96),(R Z7581 u104 104),(R u88 Z382 88)⟩,⟨(R (R Z1339 u74 74) u82 82),(R Z5233 u84 84),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2318,Z5970,Z2318,Z2318⟩,⟨(R u127 Z3296 127),(R Z6691 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4720 u48 48) u126 126),(R Z7702 u116 116),(R u15 Z621 15)⟩,⟨Z1483,(R (R (R Z5372 u86 86) u96 96) u126 126),Z1483,Z1483⟩,⟨(R u113 Z2532 113),(R Z6118 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3557,(R Z6922 u98 98),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z35,Z3849,(R Z7098 u74 74),Z35⟩,⟨(R u18 Z877 18),(R Z4991 u96 96),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨Z1817,(R Z5615 u36 36),Z1817,Z1817⟩,⟨(R u49 Z2917 49),(R Z6422 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z247,(R Z4194 u84 84),(R Z7354 u98 98),Z247⟩,⟨(R u88 Z1218 88),(R Z5139 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2051 u36 36) u48 48),(R (R Z5784 u36 36) u48 48),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R u63 Z3125 63),(R Z6567 u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4498 u48 48),(R Z7620 u116 116),(R u65 Z449 65)⟩,⟨Z1388,(R (R Z5269 u36 36) u84 84),Z1388,Z1388⟩,⟨Z2345,(R Z6012 u108 108),Z2345,Z2345⟩,⟨Z3375,(R Z6737 u74 74),Z3375,Z3375⟩⟩,⟨⟨Z690,(R Z4782 u84 84),Z7729,Z690⟩,⟨Z1506,(R (R Z5404 u48 48) u86 86),Z1506,Z1506⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6147 u74 74),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3616,Z6960,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R Z7120 u74 74),(R u1 Z100 1)⟩,⟨(R Z941 u17 17),(R (R Z5020 u36 36) u126 126),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1900,Z5693,Z1900,Z1900⟩,⟨Z2978,(R Z6467 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z288,(R Z4258 u86 86),(R Z7424 u98 98),Z288⟩,⟨Z1262,Z5162,Z1262,Z1262⟩,⟨Z2135,(R Z5827 u126 126),Z2135,Z2135⟩,⟨(R Z3201 u54 54),Z6616,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4552 u96 96) u126 126),(R Z7646 u98 98),(R u15 Z519 15)⟩,⟨Z1405,(R (R Z5307 u48 48) u84 84),Z1405,Z1405⟩,⟨(R u106 Z2387 106),Z6050,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3451,Z6817,Z3451,Z3451⟩⟩,⟨⟨Z721,(R Z4863 u36 36),(R Z7790 u108 108),Z721⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R Z5484 u48 48),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨Z2669,Z6248,Z2669,Z2669⟩,⟨Z3670,(R Z6982 u98 98),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4068,(R (R Z7157 u74 74) u104 104),(R Z165 u36 36)⟩,⟨(R u18 Z985 18),(R Z5061 u84 84),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1931,(R (R Z5724 u96 96) u126 126),Z1931,Z1931⟩,⟨(R u63 Z3024 63),(R Z6507 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4328 u96 96),Z7453,(R u79 Z334 79)⟩,⟨(R u18 Z1296 18),(R (R Z5195 u84 84) u86 86),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2215,(R Z5864 u48 48),Z2215,Z2215⟩,⟨(R u127 Z3254 127),(R Z6652 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z580,Z4628,(R Z7673 u108 108),Z580⟩,⟨Z1436,(R Z5338 u86 86),Z1436,Z1436⟩,⟨(R (R Z2505 u104 104) u108 108),Z6080,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3498,(R (R Z6866 u104 104) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4921 u84 84) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1630 u24 24),(R Z5539 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2744 113),(R Z6282 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3725,Z7001,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R (R Z7058 u74 74) u98 98),(R u65 Z22 65)⟩,⟨(R u79 Z785 79),Z4966,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1789 u36 36),Z5584,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2846 127),(R Z6339 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4148 u96 96),(R Z7336 u104 104),(R u1 Z207 1)⟩,⟨(R u18 Z1093 18),Z5103,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2015,(R (R Z5760 u36 36) u126 126),Z2015,Z2015⟩,⟨Z3093,(R Z6546 u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u88 Z393 88),Z4450,Z7587,(R u88 Z393 88)⟩,⟨Z1350,(R Z5245 u84 84),Z1350,Z1350⟩,⟨Z2327,Z5986,Z2327,Z2327⟩,⟨Z3318,(R Z6706 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z646 79),(R Z4741 u36 36),Z7708,(R u79 Z646 79)⟩,⟨Z1493,(R (R Z5377 u36 36) u86 86),Z1493,Z1493⟩,⟨(R u113 Z2536 113),(R Z6126 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3578,(R Z6927 u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R Z7106 u74 74),(R u1 Z40 1)⟩,⟨(R u18 (R Z886 u17 17) 18),(R (R Z5002 u36 36) u96 96),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),Z5638,(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,⟨(R u49 Z2932 49),Z6436,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z261,(R (R Z4210 u84 84) u96 96),(R Z7361 u98 98),Z261⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5146 u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R (R Z2056 u36 36) u48 48),(R Z5792 u48 48),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u63 Z3136 63),(R Z6576 u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z460,(R Z4520 u96 96),(R Z7633 u98 98),Z460⟩,⟨Z1393,(R (R Z5274 u36 36) u84 84),Z1393,Z1393⟩,⟨Z2357,(R Z6020 u116 116),Z2357,Z2357⟩,⟨Z3394,Z6767,Z3394,Z3394⟩⟩,⟨⟨Z696,(R Z4796 u86 86),(R (R Z7743 u98 98) u108 108),Z696⟩,⟨Z1510,(R (R Z5413 u48 48) u86 86),Z1510,Z1510⟩,⟨(R u49 Z2607 49),(R Z6156 u74 74),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3620,Z6965,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4000,(R Z7124 u74 74),(R u65 Z117 65)⟩,⟨(R Z964 u84 84),Z5031,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1912,(R (R Z5704 u48 48) u126 126),Z1912,Z1912⟩,⟨(R Z2990 u42 42),(R Z6476 u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4267 u86 86),(R Z7431 u116 116),(R Z296 u86 86)⟩,⟨Z1274,Z5167,Z1274,Z1274⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R Z5831 u126 126),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u63 Z3234 63),Z6627,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4570 u36 36),(R Z7651 u98 98),(R u79 Z544 79)⟩,⟨Z1409,(R (R Z5312 u84 84) u126 126),Z1409,Z1409⟩,⟨Z2401,Z6058,Z2401,Z2401⟩,⟨Z3458,Z6825,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z728 15),Z4878,(R Z7802 u104 104),(R u15 Z728 15)⟩,⟨(R (R (R Z1552 u86 86) u96 96) u126 126),Z5519,(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R (R Z1552 u86 86) u96 96) u126 126)⟩,⟨(R Z2673 u36 36),(R Z6255 u98 98),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3686,Z6986,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z174,Z4086,(R (R Z7171 u74 74) u116 116),Z174⟩,⟨Z1023,(R (R Z5069 u48 48) u84 84),Z1023,Z1023⟩,⟨Z1939,(R Z5730 u96 96),Z1939,Z1939⟩,⟨(R u127 Z3049 127),Z6520,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4356 u48 48),Z7467,(R u79 Z343 79)⟩,⟨(R u18 Z1302 18),(R (R Z5200 u84 84) u86 86),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R Z2236 u108 108),(R Z5882 u74 74),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3258 127),(R Z6664 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z588,Z4676,(R Z7682 u116 116),Z588⟩,⟨(R Z1444 u84 84),(R Z5343 u86 86),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2514 49),Z6086,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3517,(R Z6885 u74 74),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4927 u36 36) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5545 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R u118 Z2800 118) u126 126),Z6292,(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩,⟨Z3730,(R Z7011 u108 108),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R Z7069 u74 74),(R u65 Z26 65)⟩,⟨(R u79 Z791 79),(R Z4975 u48 48),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1799,(R Z5603 u96 96),Z1799,Z1799⟩,⟨(R u127 Z2852 127),Z6404,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4170,Z7342,(R u65 Z226 65)⟩,⟨(R Z1153 u24 24),Z5113,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2025 u104 104),(R Z5774 u36 36),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3110,(R (R Z6551 u98 98) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z408 1),Z4464,(R (R Z7592 u98 98) u108 108),(R u1 Z408 1)⟩,⟨Z1370,(R (R Z5257 u84 84) u126 126),Z1370,Z1370⟩,⟨Z2331,(R Z5992 u98 98),Z2331,Z2331⟩,⟨Z3326,Z6715,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z657 79),(R Z4757 u96 96),(R Z7714 u104 104),(R u79 Z657 79)⟩,⟨Z1497,(R (R (R Z5381 u36 36) u86 86) u126 126),Z1497,Z1497⟩,⟨(R u113 Z2540 113),(R (R Z6132 u74 74) u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3591,Z6937,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R Z7110 u74 74),(R u1 Z44 1)⟩,⟨Z917,(R Z5009 u96 96),Z917,Z917⟩,⟨Z1873,(R (R Z5659 u48 48) u96 96),Z1873,Z1873⟩,⟨(R u113 Z2947 113),Z6446,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z269,(R Z4224 u84 84),(R Z7391 u108 108),Z269⟩,⟨Z1236,(R Z5152 u36 36),Z1236,Z1236⟩,⟨(R Z2105 u42 42),(R Z5807 u48 48),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3164 127),(R Z6590 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z480,(R Z4536 u96 96),Z7637,Z480⟩,⟨Z1397,(R Z5279 u84 84),Z1397,Z1397⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z6031 u74 74),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3412,Z6775,Z3412,Z3412⟩⟩,⟨⟨Z707,(R (R Z4849 u36 36) u96 96),(R (R (R Z7749 u98 98) u104 104) u108 108),Z707⟩,⟨Z1514,Z5418,Z1514,Z1514⟩,⟨(R u113 Z2634 113),(R Z6166 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3637,Z6971,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4028,(R (R (R Z7132 u74 74) u98 98) u108 108),(R u65 Z128 65)⟩,⟨Z969,Z5045,Z969,Z969⟩,⟨Z1920,(R (R Z5711 u36 36) u96 96),Z1920,Z1920⟩,⟨(R u106 Z3001 106),Z6491,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z300,(R Z4280 u86 86),Z7436,Z300⟩,⟨Z1286,(R Z5179 u48 48),Z1286,Z1286⟩,⟨Z2189,(R Z5853 u48 48),Z2189,Z2189⟩,⟨(R u63 Z3244 63),(R (R Z6635 u104 104) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4584 u36 36),(R Z7662 u108 108),(R u79 Z555 79)⟩,⟨Z1413,(R (R Z5317 u36 36) u86 86),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6064 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3465,Z6831,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z734 15),(R Z4894 u48 48),(R (R Z7831 u104 104) u116 116),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5530,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2719 49),(R Z6267 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3694,(R Z6992 u98 98),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z182,Z4100,Z7299,Z182⟩,⟨(R Z1046 u17 17),(R Z5074 u86 86),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z1949 u54 54),(R (R Z5743 u48 48) u96 96),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u127 Z3057 127),Z6530,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z354,Z4388,Z7567,Z354⟩,⟨(R u18 Z1308 18),(R (R Z5211 u84 84) u96 96),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2241,(R Z5915 u98 98),Z2241,Z2241⟩,⟨Z3264,(R Z6675 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R Z612 u74 74),Z4688,(R (R Z7690 u98 98) u104 104),(R Z612 u74 74)⟩,⟨Z1452,(R Z5361 u86 86),Z1452,Z1452⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6092 u116 116),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3528,(R (R Z6891 u74 74) u98 98),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z752 79),(R Z4934 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5555 u48 48),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),Z6306,(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩,⟨Z3738,(R (R Z7017 u104 104) u108 108),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R Z7027 u108 108),(R u1 Z8 1)⟩,⟨Z758,(R (R Z4941 u86 86) u96 96),Z758,Z758⟩,⟨(R (R Z1736 u36 36) u42 42),Z5572,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u63 Z2814 63),Z6318,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4122 u84 84),Z7320,(R Z191 u84 84)⟩,⟨(R Z1071 u86 86),(R Z5082 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5751 u96 96) u126 126),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z3071,(R Z6538 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R Z377 u24 24),(R Z4408 u48 48),(R Z7573 u108 108),(R Z377 u24 24)⟩,⟨(R (R Z1335 u74 74) u82 82),(R (R Z5224 u84 84) u96 96),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨(R (R (R Z2268 u36 36) u42 42) u48 48),(R Z5960 u74 74),(R (R (R Z2268 u36 36) u42 42) u48 48),(R (R (R Z2268 u36 36) u42 42) u48 48)⟩,⟨(R u63 Z3271 63),(R Z6686 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4715 u48 48),Z7697,(R (R Z617 u74 74) u108 108)⟩,⟨Z1480,(R (R (R Z5369 u48 48) u86 86) u96 96),Z1480,Z1480⟩,⟨(R u113 Z2529 113),(R Z6108 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3540,Z6919,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3843,(R Z7095 u74 74),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4986,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1813,(R Z5611 u36 36),Z1813,Z1813⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z6412 u98 98),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4186 u126 126),Z7349,(R u65 Z238 65)⟩,⟨(R u88 Z1161 88),Z5136,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2034,(R Z5781 u36 36),Z2034,Z2034⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z6559 u98 98) u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z426 1),Z4482,Z7604,(R u1 Z426 1)⟩,⟨Z1381,(R (R Z5266 u84 84) u96 96),Z1381,Z1381⟩,⟨Z2342,(R Z6003 u104 104),Z2342,Z2342⟩,⟨Z3357,(R Z6726 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z671,(R (R Z4774 u36 36) u84 84),(R (R Z7724 u108 108) u116 116),Z671⟩,⟨Z1503,(R Z5388 u86 86),Z1503,Z1503⟩,⟨(R u49 Z2549 49),(R (R Z6142 u74 74) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3613,Z6942,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3878,(R Z7117 u74 74),(R u1 Z89 1)⟩,⟨Z935,(R Z5016 u36 36),Z935,Z935⟩,⟨Z1896,(R (R Z5671 u36 36) u126 126),Z1896,Z1896⟩,⟨(R u113 Z2958 113),(R Z6456 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z282,(R (R Z4250 u84 84) u126 126),Z7417,Z282⟩,⟨(R Z1259 u17 17),Z5159,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u106 Z2113 106),(R Z5824 u48 48),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3198 u54 54),(R Z6604 u104 104),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4548 u96 96),(R Z7643 u98 98),(R Z485 u42 42)⟩,⟨Z1402,(R (R Z5299 u48 48) u84 84),Z1402,Z1402⟩,⟨(R u106 Z2381 106),Z6042,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3432,(R Z6790 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4858 u96 96) u126 126),(R (R (R Z7760 u98 98) u108 108) u116 116),(R Z718 u74 74)⟩,⟨Z1519,(R (R Z5463 u96 96) u126 126),Z1519,Z1519⟩,⟨Z2656,Z6242,Z2656,Z2656⟩,⟨Z3661,Z6978,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z158,Z4052,(R Z7151 u74 74),Z158⟩,⟨Z979,(R Z5056 u126 126),Z979,Z979⟩,⟨Z1926,(R Z5720 u96 96),Z1926,Z1926⟩,⟨(R Z3013 u126 126),Z6498,(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4310 u86 86) u126 126),(R Z7445 u98 98),(R u15 Z320 15)⟩,⟨Z1292,(R Z5192 u126 126),Z1292,Z1292⟩,⟨Z2211,(R Z5858 u48 48),Z2211,Z2211⟩,⟨(R u127 Z3251 127),(R (R Z6643 u104 104) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z569,Z4616,(R Z7669 u104 104),Z569⟩,⟨Z1423,(R (R Z5329 u86 86) u96 96),Z1423,Z1423⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6074 u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3493,(R (R Z6841 u98 98) u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z741 15),(R Z4911 u36 36),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1627 u24 24),(R Z5536 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2738 113),(R Z6276 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3718,(R Z6997 u98 98),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R Z7055 u74 74),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),(R Z4949 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1786 u36 36),(R Z5581 u48 48),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2837 127),(R Z6332 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4140,Z7331,(R u1 Z200 1)⟩,⟨(R u18 Z1081 18),(R Z5086 u86 86),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1989,(R Z5756 u36 36),Z1989,Z1989⟩,⟨Z3086,(R (R Z6542 u98 98) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u88 Z385 88),(R Z4430 u36 36),Z7582,(R u88 Z385 88)⟩,⟨(R (R Z1340 u74 74) u82 82),(R (R Z5234 u84 84) u126 126),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨Z2319,Z5978,Z2319,Z2319⟩,⟨(R u127 Z3298 127),(R Z6692 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4732 u126 126),(R Z7705 u104 104),(R u15 Z622 15)⟩,⟨Z1490,(R (R Z5373 u36 36) u86 86),Z1490,Z1490⟩,⟨(R u113 Z2533 113),(R Z6120 u74 74),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3572,Z6924,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R (R Z7100 u74 74) u104 104),(R u1 Z37 1)⟩,⟨(R u18 Z881 18),(R Z4998 u48 48),(R u18 Z881 18),(R u18 Z881 18)⟩,⟨(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R (R Z5616 u36 36) u126 126),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2920 49),(R Z6424 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z250,(R Z4200 u84 84),(R (R Z7355 u98 98) u104 104),Z250⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5140 u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R Z2052 u36 36) u48 48),(R (R (R Z5785 u36 36) u48 48) u126 126),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u63 Z3126 63),(R Z6568 u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4500 u48 48),(R Z7626 u108 108),(R u65 Z450 65)⟩,⟨Z1389,(R (R Z5271 u36 36) u84 84),Z1389,Z1389⟩,⟨Z2347,Z6016,Z2347,Z2347⟩,⟨Z3378,(R (R Z6745 u74 74) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z691,(R (R Z4788 u86 86) u96 96),(R Z7731 u116 116),Z691⟩,⟨Z1507,(R Z5405 u86 86),Z1507,Z1507⟩,⟨Z2594,(R Z6148 u74 74),Z2594,Z2594⟩,⟨Z3617,(R Z6961 u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R (R Z7121 u74 74) u104 104),(R u1 Z104 1)⟩,⟨Z960,(R Z5025 u48 48),Z960,Z960⟩,⟨Z1901,(R Z5694 u48 48),Z1901,Z1901⟩,⟨Z2987,Z6470,Z2987,Z2987⟩⟩,⟨⟨Z291,(R Z4259 u86 86),Z7426,Z291⟩,⟨Z1265,Z5163,Z1265,Z1265⟩,⟨(R u106 Z2168 106),(R Z5828 u48 48),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z3202 u54 54),(R Z6618 u116 116),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4556 u36 36),(R (R Z7647 u98 98) u108 108),(R u15 Z531 15)⟩,⟨Z1406,(R (R Z5308 u48 48) u84 84),Z1406,Z1406⟩,⟨Z2389,Z6052,Z2389,Z2389⟩,⟨Z3452,Z6818,Z3452,Z3452⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4864 u36 36) u48 48),(R (R Z7798 u104 104) u108 108),(R Z722 u74 74)⟩,⟨(R (R Z1549 u96 96) u126 126),Z5509,(R (R Z1549 u96 96) u126 126),(R (R Z1549 u96 96) u126 126)⟩,⟨(R Z2670 u36 36),Z6250,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3677,Z6983,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4072,(R (R (R Z7164 u74 74) u108 108) u116 116),(R Z166 u36 36)⟩,⟨(R u18 Z986 18),(R (R Z5062 u84 84) u96 96),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1933,(R Z5726 u96 96),Z1933,Z1933⟩,⟨(R u63 Z3025 63),Z6512,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4348,(R Z7461 u104 104),(R u79 Z335 79)⟩,⟨(R u18 Z1297 18),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2229,(R (R Z5871 u48 48) u126 126),Z2229,Z2229⟩,⟨(R u127 Z3255 127),(R Z6656 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z581,(R Z4634 u48 48),(R Z7675 u116 116),Z581⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R Z5339 u86 86) u126 126),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u49 Z2509 49),(R Z6082 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3500,(R Z6869 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z745 79),(R Z4923 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1631 u24 24),(R Z5540 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2745 113),(R Z6283 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3726,(R Z7004 u108 108),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R (R Z7061 u74 74) u104 104),(R u65 Z23 65)⟩,⟨(R u79 Z786 79),(R Z4968 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1791,(R Z5586 u126 126),Z1791,Z1791⟩,⟨(R u127 Z2847 127),(R Z6340 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4152 u36 36),(R Z7338 u108 108),(R u1 Z213 1)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5104 u96 96),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2016,(R Z5762 u36 36),Z2016,Z2016⟩,⟨Z3094,(R Z6547 u98 98),Z3094,Z3094⟩⟩,⟨⟨(R u88 Z396 88),(R Z4454 u48 48),(R Z7588 u98 98),(R u88 Z396 88)⟩,⟨Z1364,(R (R Z5247 u84 84) u96 96),Z1364,Z1364⟩,⟨Z2328,Z5988,Z2328,Z2328⟩,⟨Z3320,(R Z6707 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z647 79),(R Z4747 u48 48),(R Z7709 u116 116),(R u79 Z647 79)⟩,⟨Z1494,(R (R (R Z5378 u36 36) u48 48) u86 86),Z1494,Z1494⟩,⟨(R u113 Z2537 113),(R Z6128 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3582,(R Z6929 u116 116),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3864,(R Z7107 u74 74),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 (R Z887 u17 17) 18),(R Z5003 u96 96),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z5639 u48 48),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2940 113),(R Z6438 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z262,(R (R Z4212 u84 84) u96 96),(R (R Z7380 u104 104) u116 116),Z262⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5147 u96 96) u126 126),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2083,Z5802,Z2083,Z2083⟩,⟨(R u63 Z3140 63),Z6580,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z462,(R Z4522 u96 96),Z7634,Z462⟩,⟨Z1394,(R (R Z5275 u36 36) u84 84),Z1394,Z1394⟩,⟨Z2358,Z6026,Z2358,Z2358⟩,⟨Z3395,Z6768,Z3395,Z3395⟩⟩,⟨⟨Z697,(R (R Z4798 u86 86) u126 126),(R Z7744 u98 98),Z697⟩,⟨Z1511,(R (R (R Z5414 u48 48) u86 86) u126 126),Z1511,Z1511⟩,⟨(R u49 Z2610 49),(R (R Z6158 u74 74) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3632,(R Z6966 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4006 u96 96),(R (R Z7125 u74 74) u116 116),(R u65 Z118 65)⟩,⟨(R Z965 u84 84),(R Z5032 u48 48),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1913,(R Z5707 u126 126),Z1913,Z1913⟩,⟨(R Z2991 u42 42),(R Z6482 u116 116),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4270 u86 86) u96 96),Z7433,(R Z297 u86 86)⟩,⟨Z1282,(R Z5168 u48 48),Z1282,Z1282⟩,⟨(R (R u106 (R (R Z2186 u74 74) u98 98) 106) u108 108),(R Z5832 u48 48),(R (R u106 (R (R Z2186 u74 74) u98 98) 106) u108 108),(R (R u106 (R (R Z2186 u74 74) u98 98) 106) u108 108)⟩,⟨(R u63 Z3235 63),Z6628,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4572 u36 36),(R Z7655 u108 108),(R u79 Z545 79)⟩,⟨Z1410,(R Z5313 u86 86),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6060,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3460,(R Z6826 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z730 15),(R Z4879 u48 48),(R Z7811 u108 108),(R u15 Z730 15)⟩,⟨Z1553,(R Z5520 u126 126),Z1553,Z1553⟩,⟨Z2700,(R Z6256 u98 98),Z2700,Z2700⟩,⟨Z3689,(R Z6987 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z176,Z4088,Z7294,Z176⟩,⟨Z1025,(R Z5071 u84 84),Z1025,Z1025⟩,⟨Z1942,(R (R Z5731 u96 96) u126 126),Z1942,Z1942⟩,⟨(R u127 Z3050 127),(R Z6522 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4366 u126 126),(R (R Z7471 u104 104) u116 116),(R u79 Z344 79)⟩,⟨(R u18 Z1303 18),(R (R (R Z5204 u48 48) u84 84) u86 86),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z2237 u108 108),Z5891,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3259 127),Z6670,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z590,(R Z4678 u48 48),(R Z7686 u116 116),Z590⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5348 u48 48) u86 86),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u49 Z2515 49),Z6088,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3521,(R Z6888 u74 74),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z749 79),(R Z4928 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5547 u36 36) u48 48),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),Z6298,(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩,⟨Z3732,Z7012,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R Z7070 u74 74),(R u65 Z27 65)⟩,⟨(R u79 Z793 79),Z4977,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1800,(R (R Z5604 u48 48) u96 96),Z1800,Z1800⟩,⟨Z2859,Z6406,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z227 65),(R Z4174 u48 48),(R Z7343 u98 98),(R u65 Z227 65)⟩,⟨(R Z1154 u24 24),(R Z5114 u126 126),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2027 u104 104),(R (R Z5775 u36 36) u48 48),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z6552 u98 98) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4466 u126 126),(R (R Z7594 u98 98) u116 116),(R u1 Z411 1)⟩,⟨Z1371,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1371,Z1371⟩,⟨Z2338,Z5994,Z2338,Z2338⟩,⟨Z3327,Z6716,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z658 79),(R Z4758 u36 36),(R (R Z7715 u104 104) u116 116),(R u79 Z658 79)⟩,⟨Z1499,(R Z5382 u86 86),Z1499,Z1499⟩,⟨Z2541,(R Z6136 u74 74),Z2541,Z2541⟩,⟨Z3593,Z6938,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3874,(R (R Z7111 u74 74) u104 104),(R u18 (R u1 Z45 1) 18)⟩,⟨Z922,(R Z5010 u96 96),Z922,Z922⟩,⟨Z1885,(R Z5660 u96 96),Z1885,Z1885⟩,⟨(R u113 Z2952 113),Z6448,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z270,(R Z4230 u84 84),(R Z7392 u116 116),Z270⟩,⟨Z1247,(R (R Z5153 u36 36) u48 48),Z1247,Z1247⟩,⟨(R Z2107 u42 42),(R Z5810 u126 126),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3165 127),(R Z6592 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4538 u48 48) u96 96),(R Z7638 u108 108),(R Z481 u42 42)⟩,⟨Z1398,(R (R Z5281 u48 48) u84 84),Z1398,Z1398⟩,⟨(R u106 Z2375 106),(R Z6032 u74 74),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3413,(R Z6776 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z711,(R Z4850 u96 96),(R (R Z7750 u98 98) u104 104),Z711⟩,⟨Z1515,Z5419,Z1515,Z1515⟩,⟨(R u113 Z2635 113),(R Z6167 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3639,(R Z6972 u98 98),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4034 u48 48),(R (R (R Z7134 u74 74) u98 98) u116 116),(R u65 Z129 65)⟩,⟨(R u18 Z972 18),(R Z5047 u48 48),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1922,(R (R Z5712 u36 36) u96 96),Z1922,Z1922⟩,⟨(R u106 Z3005 106),Z6492,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4292 u86 86),(R Z7437 u104 104),(R u15 Z308 15)⟩,⟨Z1287,(R Z5183 u48 48),Z1287,Z1287⟩,⟨Z2191,Z5854,Z2191,Z2191⟩,⟨(R u63 Z3247 63),(R (R Z6636 u104 104) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4600,Z7663,(R u79 Z556 79)⟩,⟨Z1414,(R Z5318 u86 86),Z1414,Z1414⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6068,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3467,(R Z6832 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z735 15),(R Z4897 u126 126),(R (R Z7834 u108 108) u116 116),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5531 u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6268 u104 104),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3696,(R Z6993 u98 98),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z185,(R Z4106 u48 48),(R Z7300 u104 104),Z185⟩,⟨(R Z1048 u17 17),(R (R Z5077 u86 86) u96 96),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u118 Z1958 118),(R (R Z5747 u48 48) u96 96),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u127 Z3061 127),Z6532,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z357,Z4392,(R Z7568 u98 98),Z357⟩,⟨Z1315,(R (R Z5212 u36 36) u84 84),Z1315,Z1315⟩,⟨Z2252,(R Z5942 u116 116),Z2252,Z2252⟩,⟨(R u63 Z3265 63),(R Z6676 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4692 u126 126),(R Z7691 u98 98),(R (R Z613 u74 74) u108 108)⟩,⟨Z1470,(R (R Z5362 u86 86) u126 126),Z1470,Z1470⟩,⟨(R u113 Z2525 113),Z6098,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3531,(R (R Z6894 u74 74) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z753 79),(R Z4935 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5557,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),(R Z6310 u98 98),(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩,⟨Z3739,(R Z7018 u104 104),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3765,(R (R Z7028 u108 108) u116 116),(R u1 Z9 1)⟩,⟨(R u15 Z759 15),(R (R Z4942 u36 36) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1737 u42 42),(R Z5573 u48 48),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u63 Z2815 63),Z6320,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4126 u86 86),Z7321,(R Z192 u84 84)⟩,⟨(R Z1072 u86 86),(R Z5083 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1977,(R (R Z5752 u96 96) u126 126),Z1977,Z1977⟩,⟨Z3074,(R Z6539 u98 98),Z3074,Z3074⟩⟩,⟨⟨(R Z378 u24 24),Z4415,(R Z7575 u116 116),(R Z378 u24 24)⟩,⟨(R Z1336 u82 82),(R (R Z5225 u36 36) u84 84),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2295,Z5966,Z2295,Z2295⟩,⟨(R u63 Z3273 63),(R Z6687 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z618,(R Z4716 u48 48),(R Z7698 u104 104),Z618⟩,⟨Z1481,(R (R Z5370 u86 86) u96 96),Z1481,Z1481⟩,⟨(R u113 Z2530 113),(R Z6110 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3553,Z6920,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3847,(R Z7096 u74 74),(R u65 Z32 65)⟩,⟨(R u18 Z875 18),(R Z4987 u48 48),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1814,(R Z5612 u36 36),Z1814,Z1814⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6416,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4190 u84 84) u86 86),(R Z7350 u116 116),(R u65 Z239 65)⟩,⟨(R u88 Z1162 88),(R Z5137 u126 126),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2040,(R (R Z5782 u36 36) u126 126),Z2040,Z2040⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z6560 u98 98) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z446 65),Z4492,Z7611,(R u65 Z446 65)⟩,⟨Z1382,(R (R (R Z5267 u84 84) u96 96) u126 126),Z1382,Z1382⟩,⟨Z2343,Z6006,Z2343,Z2343⟩,⟨Z3359,Z6727,Z3359,Z3359⟩⟩,⟨⟨Z688,(R Z4775 u84 84),(R Z7726 u108 108),Z688⟩,⟨Z1504,(R (R Z5393 u48 48) u86 86),Z1504,Z1504⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z6143 u74 74) u104 104),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3614,(R Z6943 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R (R Z7118 u74 74) u98 98),(R u1 Z91 1)⟩,⟨(R Z939 u17 17),(R (R Z5017 u36 36) u48 48),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1897,(R Z5676 u48 48),Z1897,Z1897⟩,⟨Z2965,Z6460,Z2965,Z2965⟩⟩,⟨⟨Z284,(R Z4254 u86 86),Z7422,Z284⟩,⟨(R Z1260 u17 17),Z5160,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u106 Z2115 106),Z5825,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3199 u54 54),(R Z6611 u108 108),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z512,(R (R Z4550 u96 96) u126 126),(R Z7644 u98 98),Z512⟩,⟨Z1403,(R Z5301 u84 84),Z1403,Z1403⟩,⟨Z2383,Z6043,Z2383,Z2383⟩,⟨Z3434,Z6809,Z3434,Z3434⟩⟩,⟨⟨(R Z719 u74 74),(R Z4859 u36 36),(R (R Z7762 u98 98) u108 108),(R Z719 u74 74)⟩,⟨Z1520,(R Z5464 u36 36),Z1520,Z1520⟩,⟨Z2665,Z6244,Z2665,Z2665⟩,⟨Z3663,(R Z6979 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z162,(R Z4054 u84 84),(R (R Z7154 u74 74) u104 104),Z162⟩,⟨Z980,(R (R Z5057 u84 84) u86 86),Z980,Z980⟩,⟨Z1928,(R (R Z5721 u48 48) u96 96),Z1928,Z1928⟩,⟨Z3018,Z6500,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z328 79),Z4320,(R (R Z7446 u98 98) u104 104),(R u79 Z328 79)⟩,⟨(R u18 Z1293 18),(R (R Z5193 u84 84) u86 86),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2212,(R (R Z5859 u48 48) u126 126),Z2212,Z2212⟩,⟨(R u127 Z3252 127),(R (R Z6644 u104 104) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z577,(R Z4620 u126 126),(R (R Z7670 u104 104) u116 116),Z577⟩,⟨Z1424,(R (R Z5330 u36 36) u86 86),Z1424,Z1424⟩,⟨(R Z2503 u108 108),(R Z6075 u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3495,(R Z6851 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z742 79),Z4912,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1628 u24 24),(R Z5537 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2739 113),Z6278,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3719,(R (R Z6998 u98 98) u116 116),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R Z7056 u74 74),(R u65 Z20 65)⟩,⟨(R u15 Z764 15),(R Z4950 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1787 u36 36),(R Z5582 u48 48),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2840 127),Z6336,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4142,Z7332,(R u1 Z201 1)⟩,⟨(R u18 Z1082 18),(R (R Z5087 u86 86) u126 126),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1990,(R (R Z5757 u36 36) u48 48),Z1990,Z1990⟩,⟨Z3087,(R (R Z6543 u98 98) u104 104),Z3087,Z3087⟩⟩,⟨⟨Z390,Z4436,Z7584,Z390⟩,⟨Z1341,(R (R Z5236 u84 84) u96 96),Z1341,Z1341⟩,⟨Z2321,Z5980,Z2321,Z2321⟩,⟨(R (R Z3316 u96 96) u126 126),Z6699,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨(R u15 Z634 15),Z4733,Z7706,(R u15 Z634 15)⟩,⟨Z1491,(R (R Z5374 u36 36) u86 86),Z1491,Z1491⟩,⟨(R u113 Z2534 113),(R Z6122 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3575,(R Z6925 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3860,(R Z7101 u74 74),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z882 18),Z5000,(R u18 Z882 18),(R u18 Z882 18)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5621 u48 48),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u49 Z2921 49),Z6428,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z255,(R Z4202 u84 84),(R (R Z7357 u98 98) u108 108),Z255⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5144 u48 48) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2053 u36 36),(R (R Z5788 u36 36) u126 126),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 Z3127 63),Z6572,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4510 u126 126),Z7629,(R u65 Z452 65)⟩,⟨Z1390,(R (R Z5272 u36 36) u84 84),Z1390,Z1390⟩,⟨Z2348,(R Z6018 u116 116),Z2348,Z2348⟩,⟨Z3380,(R Z6747 u74 74),Z3380,Z3380⟩⟩,⟨⟨Z694,(R (R Z4789 u36 36) u86 86),(R (R Z7736 u98 98) u108 108),Z694⟩,⟨Z1508,(R Z5409 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2597 49),(R (R Z6151 u74 74) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3618,Z6962,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3978,(R Z7122 u74 74),(R u65 Z115 65)⟩,⟨Z961,Z5027,Z961,Z961⟩,⟨Z1906,Z5696,Z1906,Z1906⟩,⟨(R Z2988 u42 42),Z6472,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4263 u86 86),(R Z7427 u104 104),(R Z294 u86 86)⟩,⟨Z1267,(R Z5164 u126 126),Z1267,Z1267⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z5829,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R Z3203 u54 54),(R Z6619 u116 116),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4560 u36 36),(R Z7648 u98 98),(R u79 Z539 79)⟩,⟨Z1407,(R (R (R Z5309 u48 48) u84 84) u126 126),Z1407,Z1407⟩,⟨(R u106 Z2392 106),Z6054,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3455,(R Z6822 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R Z723 u74 74),(R Z4866 u36 36),(R Z7799 u104 104),(R Z723 u74 74)⟩,⟨(R (R (R Z1550 u86 86) u96 96) u126 126),(R Z5510 u96 96),(R (R (R Z1550 u86 86) u96 96) u126 126),(R (R (R Z1550 u86 86) u96 96) u126 126)⟩,⟨(R Z2671 u36 36),Z6252,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3680,Z6984,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4080 u96 96),(R (R Z7166 u74 74) u108 108),(R Z167 u36 36)⟩,⟨Z990,(R (R Z5063 u36 36) u84 84),Z990,Z990⟩,⟨Z1935,(R Z5727 u96 96),Z1935,Z1935⟩,⟨(R u63 Z3037 63),(R Z6516 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4350,(R Z7463 u108 108),(R u79 Z340 79)⟩,⟨Z1298,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1298,Z1298⟩,⟨Z2230,Z5874,Z2230,Z2230⟩,⟨(R u127 Z3256 127),Z6660,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z585,(R Z4636 u48 48),(R (R Z7679 u108 108) u116 116),Z585⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5340 u86 86),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u49 Z2510 49),(R Z6083 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3505,(R (R Z6875 u108 108) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z746 79),(R Z4924 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1659,(R (R Z5541 u96 96) u126 126),Z1659,Z1659⟩,⟨(R u118 Z2782 118),(R Z6284 u116 116),(R u118 Z2782 118),(R u118 Z2782 118)⟩,⟨Z3727,(R Z7009 u104 104),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R (R Z7065 u74 74) u116 116),(R u65 Z24 65)⟩,⟨(R u79 Z788 79),(R Z4969 u36 36),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1796,(R Z5587 u96 96),Z1796,Z1796⟩,⟨(R u127 Z2849 127),Z6346,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4158,Z7339,(R u65 Z221 65)⟩,⟨Z1129,Z5106,Z1129,Z1129⟩,⟨Z2019,(R Z5763 u36 36),Z2019,Z2019⟩,⟨Z3096,(R Z6548 u98 98),Z3096,Z3096⟩⟩,⟨⟨(R Z401 u104 104),(R Z4456 u48 48),(R (R Z7590 u98 98) u104 104),(R Z401 u104 104)⟩,⟨Z1366,(R (R Z5248 u36 36) u84 84),Z1366,Z1366⟩,⟨Z2329,(R Z5990 u98 98),Z2329,Z2329⟩,⟨Z3324,(R Z6708 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z648 79),(R Z4751 u84 84),(R Z7712 u104 104),(R u79 Z648 79)⟩,⟨Z1495,(R (R Z5379 u36 36) u86 86),Z1495,Z1495⟩,⟨(R u113 Z2538 113),(R (R Z6130 u74 74) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3585,Z6931,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R (R Z7108 u74 74) u98 98),(R u1 Z42 1)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z5007 u96 96),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),(R Z5648 u48 48),(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2943 113),(R Z6439 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z263,(R (R Z4214 u36 36) u84 84),(R Z7383 u108 108),Z263⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5148 u36 36),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2095,(R Z5803 u48 48),Z2095,Z2095⟩,⟨(R u127 Z3162 127),(R Z6584 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z465,(R Z4524 u96 96),Z7635,Z465⟩,⟨Z1395,(R (R (R Z5276 u36 36) u84 84) u126 126),Z1395,Z1395⟩,⟨Z2368,Z6028,Z2368,Z2368⟩,⟨Z3397,(R Z6772 u104 104),Z3397,Z3397⟩⟩,⟨⟨Z705,(R Z4822 u48 48),(R (R Z7745 u98 98) u116 116),Z705⟩,⟨Z1512,(R Z5415 u86 86),Z1512,Z1512⟩,⟨(R u113 Z2632 113),(R (R Z6159 u74 74) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3633,(R Z6968 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4008 u96 96),(R Z7127 u74 74),(R u65 Z126 65)⟩,⟨(R Z966 u84 84),Z5042,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1918,(R (R Z5708 u36 36) u96 96),Z1918,Z1918⟩,⟨(R u106 Z2994 106),(R Z6484 u116 116),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4275 u36 36) u86 86),(R Z7434 u98 98),(R Z298 u86 86)⟩,⟨Z1283,(R Z5171 u126 126),Z1283,Z1283⟩,⟨(R u106 (R (R Z2187 u74 74) u98 98) 106),(R Z5833 u48 48),(R u106 (R (R Z2187 u74 74) u98 98) 106),(R u106 (R (R Z2187 u74 74) u98 98) 106)⟩,⟨(R u63 Z3238 63),(R Z6631 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4574 u36 36) u48 48),(R Z7657 u116 116),(R u79 Z550 79)⟩,⟨Z1411,(R Z5314 u86 86),Z1411,Z1411⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6062 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3462,(R Z6829 u98 98),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z731 15),Z4889,(R (R (R Z7824 u104 104) u108 108) u116 116),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5521 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2713 49),Z6260,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3690,Z6988,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z178,Z4092,Z7295,Z178⟩,⟨(R Z1044 u17 17),(R (R Z5072 u84 84) u126 126),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R Z1945 u54 54),(R Z5738 u96 96),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u127 Z3051 127),(R Z6523 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4374,(R (R Z7480 u108 108) u116 116),(R u79 Z346 79)⟩,⟨(R u18 Z1305 18),(R (R Z5206 u84 84) u86 86),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R Z2238 u108 108),Z5907,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3261 127),Z6671,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z599,(R Z4680 u48 48),(R Z7688 u98 98),Z599⟩,⟨(R (R Z1446 u84 84) u96 96),(R (R Z5352 u86 86) u96 96),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u49 Z2516 49),(R Z6090 u116 116),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3524,(R Z6889 u74 74),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z750 79),(R Z4929 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5548 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6300,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩,⟨Z3735,(R Z7013 u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3831,(R Z7071 u74 74),(R u65 Z28 65)⟩,⟨(R Z810 u96 96),(R Z4980 u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1808,(R Z5606 u96 96),Z1808,Z1808⟩,⟨(R Z2880 u54 54),Z6408,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4176 u48 48),(R Z7346 u104 104),(R u65 Z232 65)⟩,⟨(R u88 Z1156 88),(R Z5127 u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2028 u104 104),(R (R Z5778 u36 36) u126 126),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3119 u116 116),(R Z6554 u98 98),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4468 u126 126),(R Z7596 u98 98),(R u1 Z414 1)⟩,⟨Z1375,(R (R Z5259 u84 84) u96 96),Z1375,Z1375⟩,⟨Z2339,Z5996,Z2339,Z2339⟩,⟨Z3351,Z6719,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z659 79),Z4759,(R Z7717 u104 104),(R u79 Z659 79)⟩,⟨Z1500,(R Z5384 u86 86),Z1500,Z1500⟩,⟨(R u49 Z2543 49),(R Z6138 u74 74),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3594,(R Z6939 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R (R Z7113 u74 74) u108 108),(R u65 Z62 65)⟩,⟨Z923,(R (R Z5011 u96 96) u126 126),Z923,Z923⟩,⟨Z1892,(R Z5661 u96 96),Z1892,Z1892⟩,⟨(R u113 Z2953 113),Z6450,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z272,(R (R Z4238 u48 48) u84 84),Z7411,Z272⟩,⟨Z1248,(R Z5155 u36 36),Z1248,Z1248⟩,⟨(R Z2108 u42 42),(R Z5812 u48 48),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3166 127),Z6600,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4540 u48 48) u96 96),Z7639,(R Z482 u42 42)⟩,⟨Z1399,(R Z5283 u84 84),Z1399,Z1399⟩,⟨Z2376,Z6038,Z2376,Z2376⟩,⟨Z3417,Z6782,Z3417,Z3417⟩⟩,⟨⟨Z712,(R Z4854 u96 96),(R (R (R Z7751 u98 98) u104 104) u116 116),Z712⟩,⟨Z1516,(R Z5420 u96 96),Z1516,Z1516⟩,⟨(R u113 Z2636 113),(R Z6168 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3641,Z6974,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4036 u48 48),(R (R Z7136 u74 74) u98 98),(R u65 Z130 65)⟩,⟨(R u18 Z973 18),(R Z5052 u48 48),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1923,(R (R (R Z5713 u36 36) u48 48) u96 96),Z1923,Z1923⟩,⟨Z3006,(R Z6494 u98 98),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z309 15),(R Z4294 u86 86),(R Z7439 u108 108),(R u15 Z309 15)⟩,⟨Z1288,(R Z5186 u126 126),Z1288,Z1288⟩,⟨Z2192,Z5855,Z2192,Z2192⟩,⟨(R u127 Z3248 127),(R Z6639 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4604,(R Z7664 u116 116),(R u79 Z557 79)⟩,⟨Z1416,(R (R Z5323 u48 48) u86 86),Z1416,Z1416⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6070,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3488,(R Z6834 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z737 15),(R Z4899 u48 48),(R Z7836 u108 108),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5532 u36 36) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6270,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3697,(R (R Z6994 u98 98) u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4108 u48 48),(R Z7302 u108 108),(R Z188 u84 84)⟩,⟨(R Z1049 u17 17),(R (R Z5078 u36 36) u86 86),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z1959,(R (R Z5748 u48 48) u96 96),Z1959,Z1959⟩,⟨(R u127 Z3062 127),(R Z6534 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z366,Z4400,Z7569,Z366⟩,⟨Z1318,(R (R Z5218 u48 48) u84 84),Z1318,Z1318⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),Z5954,(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩,⟨(R u63 Z3266 63),(R (R Z6678 u108 108) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4694 u48 48),(R (R Z7692 u98 98) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1471,(R (R (R Z5363 u36 36) u86 86) u96 96),Z1471,Z1471⟩,⟨(R u113 Z2526 113),Z6099,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3536,(R (R Z6896 u74 74) u108 108),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z754 79),(R Z4938 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5558 u126 126),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2806,(R Z6311 u98 98),Z2806,Z2806⟩,⟨Z3741,(R (R Z7019 u104 104) u116 116),Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34481 ok34481)
