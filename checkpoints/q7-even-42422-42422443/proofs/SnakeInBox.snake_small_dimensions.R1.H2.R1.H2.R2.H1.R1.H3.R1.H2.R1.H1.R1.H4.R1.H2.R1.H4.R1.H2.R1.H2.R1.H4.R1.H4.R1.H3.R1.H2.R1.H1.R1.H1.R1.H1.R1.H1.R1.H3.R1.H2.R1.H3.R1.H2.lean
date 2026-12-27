import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s28848 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 7453367414664683094076) (lf 57349)) (node (lf 2214830105) (lf 8265069165716397735952) (lf 2214830105) (lf 2214830105)) (node (lf 138551150198956) (lf 102259682181178) (lf 138551150198956) (lf 138551150198956)) (node (lf 16577781959) (lf 91268592222216) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731907719) (lf 3416479) (lf 9731907719) (lf 9731907719)) (node (lf 1400875) (lf 136347495530520) (lf 1400875) (lf 1400875)) (node (lf 50033081294923) (lf 963886876006727764) (lf 50033081294923) (lf 50033081294923)) (node (lf 111225898279995991999184976) (lf 111060070252556) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 82209907356971112272592904) (lf 94568939356204) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 7583670289) (lf 774711497971826728) (lf 7583670289) (lf 7583670289)) (node (lf 50033618231379) (lf 1044940126843371540) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846250171) (lf 1062940778772611108) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428896601853558792) (lf 123156241973344) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524816023607) (lf 927836086473326636) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553499222172) (lf 1062952873400983612) (lf 138553499222172) (lf 138553499222172)) (node (lf 3293443) (lf 127554489745446) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3293521) (lf 7674755369545411149892) (lf 1335435)) (node (lf 352291) (lf 85764994203672) (lf 352291) (lf 352291)) (node (lf 581699) (lf 963883575726948416) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 127552476479496) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 79169334018064) (lf 11476770955) (lf 11476770955)) (node (lf 4094009387) (lf 756690506821730332) (lf 4094009387) (lf 4094009387)) (node (lf 44535388921925) (lf 105015977697340) (lf 44535388921925) (lf 44535388921925)) (node (lf 16711983317) (lf 7453232284685629177876) (lf 16711983317) (lf 16711983317))) (node (node (lf 5570207763) (lf 136352529055790) (lf 5570207763) (lf 5570207763)) (node (lf 102816619585683) (lf 819747495453573160) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206032956583854226) (lf 1564708) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 17249050861) (lf 882808885621522468) (lf 17249050861) (lf 17249050861))) (node (node (lf 8043618171440365453450) (lf 702640711002193936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136351858475176) (lf 981879284283686956) (lf 136351858475176) (lf 136351858475176)) (node (lf 17248821457) (lf 1062957271447494724) (lf 17248821457) (lf 17248821457)) (node (lf 3490073) (lf 8707800044979138199594) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 127556637229126) (lf 9463472261)) (node (lf 8486322021408760414342) (lf 1134999473395925016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026937276495052932) (lf 981897974504865868) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941613) (lf 909804095509135372) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017453136196747268) (lf 123156241842200) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59927477723173) (lf 9150404801462079504412) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405666967755) (lf 12818907144) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712130743) (lf 101165002326036) (lf 16712130743) (lf 16712130743))) (node (node (lf 46731190542357) (lf 116561319460928) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825508373) (lf 1008898681950797864) (lf 3825508373) (lf 3825508373)) (node (lf 12618104422856248573974) (lf 882798991828877354) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2105583) (lf 13959299108) (lf 2105583) (lf 2105583))) (node (node (lf 10805813389) (lf 819734300642885648) (lf 10805813389) (lf 10805813389)) (node (lf 7010609527555859234970) (lf 123151745286190) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 13959422032) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 111062620389426) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 981884780365135896) (lf 31338833158153) (lf 31338833158153)) (node (lf 15637995717) (lf 1135030259721961548) (lf 15637995717) (lf 15637995717)) (node (lf 130307833233580) (lf 7231952416195958210572) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3154255887) (lf 107213658374184) (lf 3154255887) (lf 3154255887)) (node (lf 7449468967) (lf 85769423781916) (lf 7449468967) (lf 7449468967)) (node (lf 44535523155985) (lf 1044912086343999500) (lf 44535523155985) (lf 44535523155985)) (node (lf 136905775456441) (lf 111060607123476) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1677910023) (lf 123156241842252) (lf 1677910023) (lf 1677910023)) (node (lf 135802102669491) (lf 94563100639276) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 1062954527366152242) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658034801) (lf 8560136018197622521894) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 837748703044780048) (lf 1319067) (lf 1319067)) (node (lf 4362575917) (lf 1135023662652096558) (lf 4362575917) (lf 4362575917)) (node (lf 1908965) (lf 6789032397843495747592) (lf 1908965) (lf 1908965)) (node (lf 3440955) (lf 107764488110136) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 90119) (lf 3342663) (lf 108864268189756) (lf 90119)) (node (lf 2214797329) (lf 8043744265628499492880) (lf 2214797329) (lf 2214797329)) (node (lf 1564735) (lf 1116994970222854202) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 7674674271766769500168) (lf 1908841) (lf 1908841))) (node (node (lf 11342520453) (lf 3359103) (lf 11342520453) (lf 11342520453)) (node (lf 90068884478223274941366282) (lf 116555749425176) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385855918146) (lf 9150566962934502342742) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2056435) (lf 8707800028486463782924) (lf 2056435) (lf 2056435))) (node (node (lf 88520417976457) (lf 94565516541987) (lf 88520417976457) (lf 88520417976457)) (node (lf 7583834129) (lf 774711502401011752) (lf 7583834129) (lf 7583834129)) (node (lf 102157552558725185994768402) (lf 105014769303588) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 14020102025499227553852) (lf 11408850980) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1946378259) (lf 136352529055856) (lf 1946378259) (lf 1946378259)) (node (lf 4362543129) (lf 1008900880973955116) (lf 4362543129) (lf 4362543129)) (node (lf 778327) (lf 909834883244310596) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 6936804527508742930474) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 114362363281476) (lf 7158066364012550996100)) (node (lf 1466531) (lf 963856087935844376) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 116555749425216) (lf 1630403) (lf 1630403)) (node (lf 7449960491) (lf 6567707499954620760076) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476885643) (lf 89619862257680) (lf 11476885643) (lf 11476885643)) (node (lf 24741897609229) (lf 774704902110019612) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 666607518017028104) (lf 42336231399437) (lf 42336231399437)) (node (lf 138555110080724) (lf 6936741465019331723284) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 12013707411) (lf 1008906383028650038) (lf 12013707411) (lf 12013707411)) (node (lf 837769598262853778) (lf 9297978760649094119464) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 186922681532436) (lf 127550328922148) (lf 186922681532436) (lf 186922681532436)) (node (lf 16980484285) (lf 1044938474622779428) (lf 16980484285) (lf 16980484285))) (node (node (lf 10477894764999764770828) (lf 702640714223419408) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 33539064487979) (lf 1135001672419770412) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 14966898758) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 101167015591986) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 8707800062571324244042) (lf 13221601413)) (node (lf 31338833174565) (lf 954857684640038936) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027664488512300269574) (lf 1135020364117164108) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129722466349) (lf 1062926485121433612) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 95118293049483) (lf 774708756574732316) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304812884139) (lf 837755300114546716) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405666967695) (lf 860268902083624972) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577781943) (lf 103364025614356) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704491029) (lf 119859854393408) (lf 5704491029) (lf 5704491029)) (node (lf 1387139474911428628) (lf 927833889731887144) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 999917328870719638) (lf 14966669354) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056431) (lf 15570108452) (lf 2056431) (lf 2056431))) (node (node (lf 12684861581) (lf 954842291477266448) (lf 12684861581) (lf 12684861581)) (node (lf 9224227823600260169882) (lf 113254932774958) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 14966997074) (lf 1925283) (lf 1925283)) (node (lf 3326247) (lf 8707800049377184710706) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 7046897705) (lf 5100797976) (lf 7046897705) (lf 7046897705)) (node (lf 15637995657) (lf 8265096221399022469198) (lf 15637995657) (lf 15637995657)) (node (lf 1957999) (lf 101164465455116) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 107213658521640) (lf 9731956871) (lf 9731956871)) (node (lf 3154485265) (lf 8265069172313467502620) (lf 3154485265) (lf 3154485265)) (node (lf 62128917192781) (lf 1004393986301149204) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303956185273) (lf 8707800032884510294036) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12282159251) (lf 954876381639639118) (lf 12282159251) (lf 12282159251)) (node (lf 135801968418983) (lf 94565516558380) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980336853) (lf 882806688410271800) (lf 16980336853) (lf 16980336853)) (node (lf 8657969217) (lf 107763280150566) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826977) (lf 963849490866372624) (lf 1826977) (lf 1826977)) (node (lf 68723839311917) (lf 1117015860944044078) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876165) (lf 7231790284410349322248) (lf 1876165) (lf 1876165)) (node (lf 3408193) (lf 108863999754296) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 114361826410556) (lf 1204357)) (node (lf 6509830161) (lf 8265123208911926280208) (lf 6509830161) (lf 6509830161)) (node (lf 516143) (lf 113254932774976) (lf 516143) (lf 516143)) (node (lf 13282196226605860028456) (lf 103363220307976) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1006739467) (lf 734172510832263184) (lf 1006739467) (lf 1006739467)) (node (lf 129204227498123) (lf 123152819290136) (lf 129204227498123) (lf 129204227498123)) (node (lf 129207314800843) (lf 9298167937122211463254) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880243) (lf 828743699055018004) (lf 16577880243) (lf 16577880243))) (node (node (lf 720655664502898824) (lf 102265520603182) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1466419) (lf 92364077383720) (lf 1466419) (lf 1466419)) (node (lf 133605092925651) (lf 122608163455012) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980599021) (lf 1044932977064558628) (lf 16980599021) (lf 16980599021))) (node (node (lf 10537361555) (lf 79167924404240) (lf 10537361555) (lf 10537361555)) (node (lf 8120639513) (lf 927836086473424940) (lf 8120639513) (lf 8120639513)) (node (lf 1827031) (lf 945863680263340100) (lf 1827031) (lf 1827031)) (node (lf 3244301) (lf 7453367404769078444074) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 129755526299716) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 92362064068632) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 46734412128261) (lf 119854284357696) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906726091) (lf 81373255860236) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 10939121688) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 85766202310684) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162573) (lf 860285394489851912) (lf 59928820162573) (lf 59928820162573)) (node (lf 2023543) (lf 6789203541226405904404) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 107214866579514) (lf 12013756563) (lf 12013756563)) (node (lf 8929061901273685835922) (lf 927833887450071080) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14295916741) (lf 882796792805621798) (lf 14295916741) (lf 14295916741)) (node (lf 1056887) (lf 13153894436) (lf 1056887) (lf 1056887))) (node (node (lf 10478020867438799912972) (lf 756683906530738192) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 103916399648939) (lf 1116992771199516718) (lf 103916399648939) (lf 103916399648939)) (node (lf 106994141370981130044981282) (lf 13556768842) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440927) (lf 103366038880306) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 3309923) (lf 127557308317776) (lf 1006706695)) (node (lf 2751782921) (lf 4295344152) (lf 2751782921) (lf 2751782921)) (node (lf 14430101703) (lf 981902372551442508) (lf 14430101703) (lf 14430101703)) (node (lf 110016382146554406048989228) (lf 8707610877302113878028) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 95118293049477) (lf 107212853215260) (lf 95118293049477) (lf 95118293049477)) (node (lf 129754989961386) (lf 954848888547180572) (lf 129754989961386) (lf 129754989961386)) (node (lf 8781650092566125297862) (lf 860280996711710732) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1693423836756623464) (lf 7674728321559367811092) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 85771907383428) (lf 10939662400) (lf 85771907383428) (lf 85771907383428)) (node (lf 31339772698647) (lf 963862686750916648) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 882810542271004722) (lf 1794139) (lf 1794139)) (node (lf 1958111) (lf 7231925408891845099558) (lf 1958111) (lf 1958111))) (node (node (lf 778273) (lf 79172353769488) (lf 778273) (lf 778273)) (node (lf 35738222026781) (lf 123151745384494) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 15570108511) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 8707908135768241799218) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 123151745286168) (lf 128105521160359) (lf 128105521160359)) (node (lf 15638077577) (lf 8265123242996786741326) (lf 15638077577) (lf 15638077577)) (node (lf 16040943823) (lf 103363488743436) (lf 16040943823) (lf 16040943823))) (node (node (lf 927820697673220230) (lf 107213658914856) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7583686697) (lf 8043744272225569259548) (lf 7583686697) (lf 7583686697)) (node (lf 12396716473473078771788) (lf 882810540257738772) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 8255135803) (lf 8707908119275567382548) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 1117005970372755534) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 7600878308063751618604) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101239453) (lf 12348809272) (lf 15101239453) (lf 15101239453)) (node (lf 17249018081) (lf 108862791794726) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826971) (lf 1116971880478670864) (lf 1826971) (lf 1826971)) (node (lf 8389107741) (lf 100060658925622) (lf 8389107741) (lf 8389107741)) (node (lf 7986798631) (lf 828737101985251336) (lf 7986798631) (lf 7986798631)) (node (lf 3547567) (lf 114361557975096) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3539279) (lf 127555966140476) (lf 1204359)) (node (lf 15100813457) (lf 1116971880479064080) (lf 15100813457) (lf 15100813457)) (node (lf 8657575993) (lf 123151745384512) (lf 8657575993) (lf 8657575993)) (node (lf 136904835899561) (lf 114358336749576) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5033385995) (lf 107212047761424) (lf 5033385995) (lf 5033385995)) (node (lf 8633913990596238000266) (lf 756690502392545308) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 981897982089117834) (lf 1117015860944175200) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712098005) (lf 1044916484390027284) (lf 16712098005) (lf 16712098005))) (node (node (lf 936836693155233928) (lf 119857706909742) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 7718002739) (lf 1008898681950552104) (lf 7718002739) (lf 7718002739)) (node (lf 133605092909203) (lf 111063492804644) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980598973) (lf 936849882931986468) (lf 16980598973) (lf 16980598973))) (node (node (lf 12550627475) (lf 1008885487810838544) (lf 12550627475) (lf 12550627475)) (node (lf 66524279021593) (lf 927836088755142700) (lf 66524279021593) (lf 66524279021593)) (node (lf 1585320401457250336) (lf 1044942872669356095) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326229) (lf 7453376411968333201450) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 8707773038774536716358) (lf 4630618117)) (node (lf 127005875314855) (lf 927833887449874456) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953940565910645915652) (lf 136347495825472) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250187) (lf 765688905285795852) (lf 16846250187) (lf 16846250187))) (node (node (lf 42334217805837) (lf 13086851096) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094009357) (lf 85769423536156) (lf 4094009357) (lf 4094009357)) (node (lf 100949364644900102929465358) (lf 891787499385962504) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986667575) (lf 8560090972305744085012) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 10939367488) (lf 1220629) (lf 1220629)) (node (lf 4094058533) (lf 92366493450280) (lf 4094058533) (lf 4094058533)) (node (lf 1745045) (lf 860285396771553322) (lf 1745045) (lf 1745045)) (node (lf 974943) (lf 936859778536783908) (lf 974943) (lf 974943))) (node (node (lf 10537361549) (lf 6715389541134645952528) (lf 10537361549) (lf 10537361549)) (node (lf 138001394393259) (lf 113254932676654) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876163) (lf 1062960569982378058) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 8560172053591711318066) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3228009) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241161) (lf 7516569624) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430036103) (lf 1008926169741606988) (lf 14430036103) (lf 14430036103)) (node (lf 139104127639725) (lf 8707628891700623392780) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 774704907479523466) (lf 89620667564060) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 129754989961356) (lf 1116978477548437532) (lf 129754989961356) (lf 129754989961356)) (node (lf 8781650092016033906830) (lf 909832137485139980) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070710259417144) (lf 7453376399873705295892) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 954848892909928580) (lf 138549404860480) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93696104730989123407855638) (lf 1134999473396514856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698569931) (lf 12819251250) (lf 14698569931) (lf 14698569931)) (node (lf 8658067577) (lf 7674674288259443916838) (lf 8658067577) (lf 8658067577))) (node (node (lf 778267) (lf 7896026197850478526480) (lf 778267) (lf 778267)) (node (lf 8389107771) (lf 113257214492718) (lf 8389107771) (lf 8389107771)) (node (lf 7315693637) (lf 15839518828) (lf 7315693637) (lf 7315693637)) (node (lf 3424567) (lf 103366441533496) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740061028098481635332) (lf 3187075) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 127555698237606) (lf 113254932774936) (lf 127555698237606) (lf 127555698237606)) (node (lf 127556637982856) (lf 9150593980134220103758) (lf 127556637982856) (lf 127556637982856)) (node (lf 7584194665) (lf 107761535320076) (lf 7584194665) (lf 7584194665))) (node (node (lf 1140957193) (lf 94562295316515) (lf 1140957193) (lf 1140957193)) (node (lf 4362444841) (lf 1008892085954936860) (lf 4362444841) (lf 4362444841)) (node (lf 123709085573265) (lf 945860935041040404) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980598971) (lf 909818389160312868) (lf 16980598971) (lf 16980598971))) (node (node (lf 31337759285257) (lf 1008923975214694486) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655849) (lf 837764092986343468) (lf 3825655849) (lf 3825655849)) (node (lf 123159933780124) (lf 882808887433527356) (lf 123159933780124) (lf 123159933780124)) (node (lf 3195139) (lf 8707773021182350671910) (lf 3195139) (lf 3195139))) (node (node (lf 1564815) (lf 79172354015248) (lf 1564815) (lf 1564815)) (node (lf 139100906021037) (lf 1135007169977516086) (lf 139100906021037) (lf 139100906021037)) (node (lf 15638257863) (lf 1044909887320260616) (lf 15638257863) (lf 15638257863)) (node (lf 3260741) (lf 127555697705016) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 7674728343549600366652) (lf 90117)) (node (lf 2214830097) (lf 927820695592353808) (lf 2214830097) (lf 2214830097)) (node (lf 138551150198940) (lf 981886979388473402) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781927) (lf 8560036922513145774088) (lf 16577781927) (lf 16577781927))) (node (node (lf 11342520455) (lf 3441021) (lf 11342520455) (lf 11342520455)) (node (lf 32438747504683) (lf 963883575726948376) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979623499) (lf 8265123246295321624660) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986896947) (lf 8707773006888699510796) (lf 7986896947) (lf 7986896947))) (node (node (lf 79724190736521) (lf 107213927055404) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362412049) (lf 6862963506918730334248) (lf 4362412049) (lf 4362412049)) (node (lf 63227757764691) (lf 1044916484390510612) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846119099) (lf 846770192460890148) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428900450345598984) (lf 123158389456992) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 31339772715033) (lf 954857684640202796) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826911) (lf 891820491177246788) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 129753513033766) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3162451) (lf 111063828348996) (lf 1597579)) (node (lf 417827) (lf 819740897712504856) (lf 417827) (lf 417827)) (node (lf 614467) (lf 981897974504865856) (lf 614467) (lf 614467)) (node (lf 8255283307) (lf 129751499767816) (lf 8255283307) (lf 8255283307))) (node (node (lf 13624254603) (lf 107212047908880) (lf 13624254603) (lf 13624254603)) (node (lf 3020251149) (lf 9297915703657241051164) (lf 3020251149) (lf 3020251149)) (node (lf 59928820162635) (lf 107764958093380) (lf 59928820162635) (lf 59928820162635)) (node (lf 16980418773) (lf 91269397528596) (lf 16980418773) (lf 16980418773))) (node (node (lf 5570453523) (lf 138549404860462) (lf 5570453523) (lf 5570453523)) (node (lf 133603213631667) (lf 7600878305864728363048) (lf 133603213631667) (lf 133603213631667)) (node (lf 1744981) (lf 778276) (lf 1744981) (lf 1744981)) (node (lf 141304224653501) (lf 909830483788398628) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1286173) (lf 7600761199080276983824) (lf 1286173) (lf 1286173)) (node (lf 136351858475176) (lf 1008900882047959084) (lf 136351858475176) (lf 136351858475176)) (node (lf 15101206689) (lf 1062972120760156228) (lf 15101206689) (lf 15101206689)) (node (lf 3375389) (lf 129753781469226) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 129755660517446) (lf 10000343173)) (node (lf 1035927981061849222) (lf 94561087356952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 1008919572671742028) (lf 1630279) (lf 1630279)) (node (lf 62129722662989) (lf 936825693676011532) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 81000834017453136398098436) (lf 10939662360) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59926403915789) (lf 837755296893321244) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858300559) (lf 9127583752) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880279) (lf 8560117993903508357140) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677893637) (lf 117658683621440) (lf 1677893637) (lf 1677893637)) (node (lf 4093943829) (lf 92366493548584) (lf 4093943829) (lf 4093943829)) (node (lf 135804116164807) (lf 945849386612178986) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105567) (lf 1044949469739221028) (lf 2105567) (lf 2105567))) (node (node (lf 103914386137229) (lf 837748699420803088) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150620029098) (lf 7516717102) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 1062963868517261392) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 8707773027779420438578) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999397) (lf 100063074762776) (lf 57728185999397) (lf 57728185999397)) (node (lf 13356277897) (lf 136347495825484) (lf 13356277897) (lf 13356277897)) (node (lf 138554371817644) (lf 7305739392490930634764) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 5301739535) (lf 819747502097350696) (lf 5301739535) (lf 5301739535)) (node (lf 91277957943849737030778894) (lf 1134992876326453276) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192783) (lf 1062954524816015372) (lf 62128917192783) (lf 62128917192783)) (node (lf 17249018089) (lf 8707773011286746021908) (lf 17249018089) (lf 17249018089))) (node (node (lf 3691192343) (lf 123158389325900) (lf 3691192343) (lf 3691192343)) (node (lf 101717107859607) (lf 954857684640055340) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101288661) (lf 846777891391242296) (lf 15101288661) (lf 15101288661)) (node (lf 8658034785) (lf 8707709970787567370278) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 79169937997840) (lf 1319063) (lf 1319063)) (node (lf 4362575901) (lf 117655261069358) (lf 4362575901) (lf 4362575901)) (node (lf 15638241477) (lf 666607514057605128) (lf 15638241477) (lf 15638241477)) (node (lf 3244349) (lf 8560172056890246201400) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 7674755365147364638780) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 8265105194513416765456) (lf 4362346521) (lf 4362346521)) (node (lf 532543) (lf 1135009369000771642) (lf 532543) (lf 532543)) (node (lf 13282160193960349040680) (lf 101164197019656) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11342585993) (lf 3383707) (lf 11342585993) (lf 11342585993)) (node (lf 90068884532266470469812234) (lf 981902372551442456) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99739700883462732043010058) (lf 9298140915524447191126) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1990867) (lf 127552744914956) (lf 1990867) (lf 1990867))) (node (node (lf 114908697043081) (lf 94568939651116) (lf 114908697043081) (lf 114908697043081)) (node (lf 11215908652483279650832) (lf 819747494782418984) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 102158438002440724053245970) (lf 105015306240036) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1711438235534573628) (lf 1062942977795899428) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 3959660571) (lf 1135043458626453624) (lf 3959660571) (lf 3959660571)) (node (lf 8120705081) (lf 94565516705836) (lf 8120705081) (lf 8120705081)) (node (lf 778319) (lf 936856487451033668) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 101166478721066) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3424597) (lf 8560226106682844512324) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 1008892084880637976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 981902372551442496) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 7231790286609372577804) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624369291) (lf 107212048302096) (lf 13624369291) (lf 13624369291)) (node (lf 59926403964965) (lf 7822194192156302082076) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710733) (lf 105012487553032) (lf 59928551710733) (lf 59928551710733)) (node (lf 136355684057300) (lf 7231889370199221420052) (lf 136355684057300) (lf 136355684057300))) (node (node (lf 14161191059) (lf 100066497790006) (lf 14161191059) (lf 14161191059)) (node (lf 1089973376620322978) (lf 837761893963087912) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14295916741) (lf 129755190755364) (lf 14295916741) (lf 14295916741)) (node (lf 2072765) (lf 1062952873400696868) (lf 2072765) (lf 2072765))) (node (node (lf 10478020867438799962132) (lf 9150287701274697891856) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 32439015923739) (lf 100059853537326) (lf 32439015923739) (lf 32439015923739)) (node (lf 876645) (lf 1062958370959122502) (lf 876645) (lf 876645)) (node (lf 3522845) (lf 8560118010396182773810) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 127556905664586) (lf 13221666949)) (node (lf 22542605918217) (lf 94565516541976) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736546106338197510) (lf 963886874261880908) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68726792233005) (lf 7231871351402665394188) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86321394720901) (lf 89620667023388) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739125901) (lf 9297996768450533867548) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405532717255) (lf 666609717040283660) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577650871) (lf 8560136008302017871892) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980732527781374738436) (lf 123156241842240) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1387141674337337364) (lf 954855487496159272) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 1108007568553951382) (lf 1004403883919212594) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023663) (lf 15838576676) (lf 2023663) (lf 2023663))) (node (node (lf 6936696433977169445004) (lf 963849490866225168) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1548349) (lf 116553870311470) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 1062964973599031378) (lf 1990851) (lf 1990851)) (node (lf 3162411) (lf 115460666966066) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (node (lf 7046766601) (lf 116553870213144) (lf 7046766601) (lf 7046766601)) (node (lf 15638077637) (lf 8043744299713359953998) (lf 15638077637) (lf 15638077637)) (node (lf 7584211023) (lf 8707691942095406694412) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892722831) (lf 981877088682983464) (lf 13892722831) (lf 13892722831)) (node (lf 7583686701) (lf 927827292662120476) (lf 7583686701) (lf 7583686701)) (node (lf 53331750395921) (lf 860280997248581652) (lf 53331750395921) (lf 53331750395921)) (node (lf 1153058410315186360) (lf 115458653700116) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429642899) (lf 963883580894396494) (lf 14429642899) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 1116987273641312300) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698586269) (lf 891817741928415288) (lf 14698586269) (lf 14698586269)) (node (lf 8657838145) (lf 8560172046994641551398) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269911) (lf 981863889644290064) (lf 1269911) (lf 1269911)) (node (lf 68723839311901) (lf 136347495825454) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 81372987424776) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 7674755362948341383224) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 8560226102284798001212) (lf 1335429)) (node (lf 6510092321) (lf 981863891120898064) (lf 6510092321) (lf 6510092321)) (node (lf 1564859) (lf 116553870311488) (lf 1564859) (lf 1564859)) (node (lf 16712016103) (lf 8560136001704948105224) (lf 16712016103) (lf 16712016103))) (node (node (lf 1812045835) (lf 756694357259911184) (lf 1812045835) (lf 1812045835)) (node (lf 837764100167843978) (lf 1117015860944044056) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 129206509461643) (lf 1117010363386036310) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846315699) (lf 882786895388770324) (lf 16846315699) (lf 16846315699))) (node (node (lf 7674566190327676371080) (lf 10939269166) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3959873587) (lf 927833887449923624) (lf 3959873587) (lf 3959873587)) (node (lf 118211795902611) (lf 107764957872164) (lf 118211795902611) (lf 118211795902611)) (node (lf 2072827) (lf 1062947375842476068) (lf 2072827) (lf 2072827))) (node (node (lf 10537361547) (lf 819734300642705424) (lf 10537361547) (lf 10537361547)) (node (lf 35737953443865) (lf 1008900880974053420) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827023) (lf 13154902084) (lf 1827023) (lf 1827023)) (node (lf 3293453) (lf 7674728333653995716650) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 8707908145663846449220) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 837761893560287256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940565911115702338) (lf 123152819290176) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15906726059) (lf 8559955859918876213260) (lf 15906726059) (lf 15906726059))) (node (node (lf 42332338626571) (lf 10939269144) (lf 42332338626571) (lf 42332338626571)) (node (lf 4094009381) (lf 85767007617052) (lf 4094009381) (lf 4094009381)) (node (lf 59928551661581) (lf 882810539452432392) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121147495) (lf 7231925398996240449556) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 102265521045562) (lf 14161240211) (lf 14161240211)) (node (lf 4094107699) (lf 954855485616947240) (lf 4094107699) (lf 4094107699)) (node (lf 14295916693) (lf 12819152934) (lf 14295916693) (lf 14295916693)) (node (lf 1056863) (lf 1044942872669356068) (lf 1056863) (lf 1056863))) (node (node (lf 86322065875085) (lf 756683909751963664) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399648923) (lf 102258876825646) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 14966931530) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 8560136024794692288562) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543577607) (lf 3342691) (lf 129756331606096) (lf 1543577607)) (node (lf 7046766631) (lf 5100650520) (lf 7046766631) (lf 7046766631)) (node (lf 15503843527) (lf 1008923970718318668) (lf 15503843527) (lf 15503843527)) (node (lf 110016824881924623630434348) (lf 6936741460621285212172) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 6346382602072256233604) (lf 107212853313564) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129753983303820) (lf 963856087936139292) (lf 129753983303820) (lf 129753983303820)) (node (lf 8191291231262545068174) (lf 860285394758287372) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13872528070710259417144) (lf 107762072190996) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 954848892909928580) (lf 7516741696) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 65424767508519) (lf 1008898683024703528) (lf 65424767508519) (lf 65424767508519)) (node (lf 67626072694859) (lf 882803389875388466) (lf 67626072694859) (lf 67626072694859)) (node (lf 1958079) (lf 7305712385186817523750) (lf 1958079) (lf 1958079))) (node (node (lf 221207) (lf 1116971880478523408) (lf 221207) (lf 221207)) (node (lf 68723839311931) (lf 7516815406) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315726437) (lf 15571083368) (lf 7315726437) (lf 7315726437)) (node (lf 3244337) (lf 7231970454783723536440) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13745036271621) (lf 3449251) (lf 13745036271621) (lf 13745036271621)) (node (lf 128104447402121) (lf 7516717080) (lf 128104447402121) (lf 128104447402121)) (node (lf 127557309087940) (lf 9150566958536455831630) (lf 127557309087940) (lf 127557309087940)) (node (lf 16040911055) (lf 8707709956493916209164) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 1134999476013858856) (lf 1187857) (lf 1187857)) (node (lf 4362461201) (lf 8265105201110486532124) (lf 4362461201) (lf 4362461201)) (node (lf 12396716465226540220432) (lf 882786897200971796) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16980599027) (lf 828753594659684388) (lf 16980599027) (lf 16980599027))) (node (node (lf 963870385950048390) (lf 1135020366734786638) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 8264961094718503436332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980385949) (lf 14966784056) (lf 16980385949) (lf 16980385949)) (node (lf 141304157634784) (lf 8707755006783841157158) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1237135) (lf 1134986279256588304) (lf 1237135) (lf 1237135)) (node (lf 68723570745373) (lf 981884780365217846) (lf 68723570745373) (lf 68723570745373)) (node (lf 6912794663) (lf 846751500763168776) (lf 6912794663) (lf 6912794663)) (node (lf 3178821) (lf 8560226100085774745656) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 129754989428796) (lf 1335431)) (node (lf 123156108116112) (lf 1134986279256981520) (lf 123156108116112) (lf 123156108116112)) (node (lf 96718788228421268288241696) (lf 7516815424) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638241449) (lf 8560226073697495678984) (lf 15638241449) (lf 15638241449))) (node (node (lf 5033517067) (lf 819744752043212816) (lf 5033517067) (lf 5033517067)) (node (lf 1053944578863022218) (lf 6862945485923151052828) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1053955576127045770) (lf 1135030259722092640) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16980533461) (lf 1062930883167944724) (lf 16980533461) (lf 16980533461))) (node (node (lf 936836693155217544) (lf 123156241842222) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 63225878470707) (lf 92366493302824) (lf 63225878470707) (lf 63225878470707)) (node (lf 8929206034056162730178) (lf 111057050353700) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 17249050861) (lf 12348489764) (lf 17249050861) (lf 17249050861))) (node (node (lf 14698111123) (lf 79172353589264) (lf 14698111123) (lf 14698111123)) (node (lf 136901614297257) (lf 9150512896649229615148) (lf 136901614297257) (lf 136901614297257)) (node (lf 1585337444088922144) (lf 1044942878508122180) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3375385) (lf 7674755355251759988778) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 114362497499206) (lf 2483200005)) (node (lf 819747502366670982) (lf 1008898681950502936) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 97926681115943859833552900) (lf 138546787516480) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16846250155) (lf 828739301008506892) (lf 16846250155) (lf 16846250155))) (node (node (lf 80999653353768227677749252) (lf 113260637044760) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7315365933) (lf 1116978477548290076) (lf 7315365933) (lf 7315365933)) (node (lf 100949364644900102929432590) (lf 909832137216704520) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712130803) (lf 8707664924895688933396) (lf 16712130803) (lf 16712130803))) (node (node (lf 1677893651) (lf 13086851136) (lf 1677893651) (lf 1677893651)) (node (lf 4094058517) (lf 1116985074618204200) (lf 4094058517) (lf 4094058517)) (node (lf 14295802005) (lf 860288695306485802) (lf 14295802005) (lf 14295802005)) (node (lf 115457138689183988937637950) (lf 13556596772) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 88521223348365) (lf 6862963493724590800912) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816351084699) (lf 116553870213166) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 1062972121162809418) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 8707746006181656166450) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617434119) (lf 3309929) (lf 2617434119) (lf 2617434119)) (node (lf 3825541157) (lf 136347495284760) (lf 3825541157) (lf 3825541157)) (node (lf 127008023109831) (lf 119854284357708) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104127590573) (lf 8560090967907697573900) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 774704907278172292) (lf 1116999920441557020) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3154468903) (lf 1134992876326354972) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 12818939916) (lf 1712209) (lf 1712209)) (node (lf 1693423836756508728) (lf 7674737328758622568468) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 116558702747780) (lf 138551552344128) (lf 116558702747780) (lf 116558702747780)) (node (lf 93696104730989123407757334) (lf 819749693805674540) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16846119115) (lf 11946156082) (lf 16846119115) (lf 16846119115)) (node (lf 8658067569) (lf 101166210285606) (lf 8658067569) (lf 8658067569))) (node (node (lf 188431) (lf 819734304535265296) (lf 188431) (lf 188431)) (node (lf 33539064438813) (lf 981901273039798318) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315693605) (lf 1062977062656868447) (lf 7315693605) (lf 7315693605)) (node (lf 3506487) (lf 8560136028093227171896) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740061028098951421958) (lf 3219847) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 127554691580040) (lf 117653516156952) (lf 127554691580040) (lf 127554691580040)) (node (lf 127557309087880) (lf 9298167932724164952142) (lf 127557309087880) (lf 127557309087880)) (node (lf 7584194641) (lf 8560172032700990390284) (lf 7584194641) (lf 7584194641))) (node (node (lf 44531361882121) (lf 94568939257900) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583670313) (lf 9298167905236374257692) (lf 7583670313) (lf 7583670313)) (node (lf 15101206673) (lf 12819005460) (lf 15101206673) (lf 15101206673)) (node (lf 16846315739) (lf 936839987327189028) (lf 16846315739) (lf 16846315739))) (node (node (lf 84626873552489231146975240) (lf 1008923977362178134) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3825655833) (lf 837764096207568940) (lf 3825655833) (lf 3825655833)) (node (lf 1135030266031145116) (lf 12819333180) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 3219847) (lf 114360350015526) (lf 3219847) (lf 3219847))) (node (node (lf 1826959) (lf 1116971880478769168) (lf 1826959) (lf 1826959)) (node (lf 139100906021021) (lf 1008906378532192310) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638257831) (lf 1062924286098178056) (lf 15638257831) (lf 15638257831)) (node (lf 3293509) (lf 129754720993336) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 107764756545596) (lf 155653)) (node (lf 4362346525) (lf 7896161305839299887120) (lf 4362346525) (lf 4362346525)) (node (lf 1135011022429847708) (lf 1008908577555349562) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 15503777959) (lf 97865662087176) (lf 15503777959) (lf 15503777959))) (node (node (lf 92918464454789) (lf 3506557) (lf 92918464454789) (lf 92918464454789)) (node (lf 90067113590792198824411146) (lf 1008919572671741976) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 50032947060747) (lf 8265123247394833252438) (lf 50032947060747) (lf 50032947060747)) (node (lf 7718199347) (lf 114358605185036) (lf 7718199347) (lf 7718199347))) (node (node (lf 114908697059469) (lf 927836092177694764) (lf 114908697059469) (lf 114908697059469)) (node (lf 7583834153) (lf 774711499179786280) (lf 7583834153) (lf 7583834153)) (node (lf 63228026216531) (lf 1062930883168428052) (lf 63228026216531) (lf 63228026216531)) (node (lf 2072701) (lf 882798990016725028) (lf 2072701) (lf 2072701))) (node (node (lf 10330428900450345582600) (lf 1117015865977405536) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524279136281) (lf 963864884029161516) (lf 66524279136281) (lf 66524279136281)) (node (lf 794719) (lf 891820484734795844) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 8707908129171172032550) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3195219) (lf 8560199085085080240196) (lf 1335443)) (node (lf 1368227) (lf 85766202163224) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 1008919572671742016) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 8707908112678497615880) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476787339) (lf 107212048007184) (lf 11476787339) (lf 11476787339)) (node (lf 7315234859) (lf 774704900902060060) (lf 7315234859) (lf 7315234859)) (node (lf 44535388921869) (lf 860264503768612872) (lf 44535388921869) (lf 44535388921869)) (node (lf 1135043461781422292) (lf 8707610881700160389140) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 10134659219) (lf 100066497396790) (lf 10134659219) (lf 10134659219)) (node (lf 133602945163411) (lf 819747498674798632) (lf 133602945163411) (lf 133602945163411)) (node (lf 46734814781461) (lf 1826852) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249050813) (lf 936852081955274788) (lf 17249050813) (lf 17249050813))) (node (node (lf 33537050976269) (lf 7822122127965194256400) (lf 33537050976269) (lf 33537050976269)) (node (lf 16644513960) (lf 9298167914032467279916) (lf 16644513960) (lf 16644513960)) (node (lf 17248821409) (lf 13289119814) (lf 17248821409) (lf 17248821409)) (node (lf 3391773) (lf 8707908131370195288106) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3473761) (lf 114362765934666) (lf 13221568645)) (node (lf 1384489) (lf 94562295316504) (lf 1384489) (lf 1384489)) (node (lf 47834057990151) (lf 113257214492748) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930637) (lf 9395535884) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 86321394720907) (lf 136352529055768) (lf 86321394720907) (lf 86321394720907)) (node (lf 59927477723149) (lf 837755297698627612) (lf 59927477723149) (lf 59927477723149)) (node (lf 131405666967751) (lf 1044909887320743944) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577880247) (lf 8707691946493453205524) (lf 16577880247) (lf 16577880247))) (node (node (lf 46730922074117) (lf 117660831105088) (lf 46730922074117) (lf 46730922074117)) (node (lf 1387141674337452068) (lf 1116985074618302504) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 135804116066455) (lf 12819185706) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105535) (lf 1062963868517138468) (lf 2105535) (lf 2105535))) (node (node (lf 10537312397) (lf 79169132544016) (lf 10537312397) (lf 10537312397)) (node (lf 9224227824150620029082) (lf 136347495432238) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 1062972121565462608) (lf 1990891) (lf 1990891)) (node (lf 3227943) (lf 114361155321906) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 1116992771199516696) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638077639) (lf 138546787516492) (lf 15638077639) (lf 15638077639)) (node (lf 1135037413930598572) (lf 7453313345080875483148) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5301985295) (lf 837761900606865448) (lf 5301985295) (lf 5301985295)) (node (lf 3154485289) (lf 7896134290838605381660) (lf 3154485289) (lf 3154485289)) (node (lf 53331750412305) (lf 1062926485121916940) (lf 53331750412305) (lf 53331750412305)) (node (lf 17249018041) (lf 114359142055956) (lf 17249018041) (lf 17249018041))) (node (node (lf 5838675991) (lf 136352529055820) (lf 5838675991) (lf 5838675991)) (node (lf 135802102669479) (lf 963864884029014060) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980386011) (lf 1004406083345154104) (lf 16980386011) (lf 16980386011)) (node (lf 8658034753) (lf 7453367402570055188518) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319055) (lf 927820693310537744) (lf 1319055) (lf 1319055)) (node (lf 8389140541) (lf 119854284357678) (lf 8389140541) (lf 8389140541)) (node (lf 1941733) (lf 6789068426640514777096) (lf 1941733) (lf 1941733)) (node (lf 3350935) (lf 8707746009480191049784) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 111063291478076) (lf 1106053)) (node (lf 6509830169) (lf 963849492611383312) (lf 6509830169) (lf 6509830169)) (node (lf 516155) (lf 927843783054819386) (lf 516155) (lf 516155)) (node (lf 13282196222757368004648) (lf 8560117987306438590472) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 756683911430455428) (lf 3441023) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102815948431499) (lf 1008923970718318616) (lf 102815948431499) (lf 102815948431499)) (node (lf 99740291179273090748661770) (lf 1008923971792142422) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1990835) (lf 129751768203276) (lf 1990835) (lf 1990835))) (node (node (lf 114909770817677) (lf 94565516730412) (lf 114909770817677) (lf 114909770817677)) (node (lf 11216124825265393434640) (lf 837761893560336424) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 102158438020456222074355730) (lf 122607492284452) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 14020102025499227553852) (lf 936846584397053988) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 6107144219) (lf 702640708586242064) (lf 6107144219) (lf 6107144219)) (node (lf 3825541145) (lf 1116987273641459756) (lf 3825541145) (lf 3825541145)) (node (lf 1843423) (lf 936856481008582724) (lf 1843423) (lf 1843423)) (node (lf 3326217) (lf 103365502009386) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3359063) (lf 8707800059272789360708) (lf 872488965)) (node (lf 1368103) (lf 85769423388696) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 1008923970718318656) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 7453151215494289850380) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 1116999919636250640) (lf 13624500363) (lf 13624500363)) (node (lf 33538124898317) (lf 8264916049926136627228) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928820162629) (lf 74773166325768) (lf 59928820162629) (lf 59928820162629)) (node (lf 138554707312852) (lf 7453250299084138692628) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 12013723795) (lf 102265520652346) (lf 12013723795) (lf 12013723795)) (node (lf 1089971177395601554) (lf 837761897184313384) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1745107) (lf 129749620613156) (lf 1745107) (lf 1745107)) (node (lf 16980484285) (lf 909834881834975268) (lf 16980484285) (lf 16980484285))) (node (node (lf 10478020867438799962124) (lf 756683905322778640) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 94905178124558541550665754) (lf 100060658843694) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 945866978798223434) (lf 942181) (lf 942181)) (node (lf 3359007) (lf 8707691962986127622194) (lf 3359007) (lf 3359007)))) (node (node (node (lf 882786900221427845) (lf 3162467) (lf 129755928952906) (lf 882786900221427845)) (node (lf 57727112241189) (lf 1116987273641295896) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504384708614) (lf 1008922871206674508) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 110016824881924623630630988) (lf 7674593209172499939340) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 95117487743109) (lf 837759151358033948) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812884109) (lf 85767007764508) (lf 130304812884109) (lf 130304812884109)) (node (lf 113813078204559) (lf 105012755988492) (lf 113813078204559) (lf 113813078204559)) (node (lf 9150697582724241866934) (lf 7305793440084505690132) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 117108525670547) (lf 123158389325888) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 8043744278822639026216) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 860290894866645042) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023647) (lf 1062977062656868388) (lf 2023647) (lf 2023647))) (node (node (lf 270363) (lf 981863889644142608) (lf 270363) (lf 270363)) (node (lf 4362575931) (lf 117653516156974) (lf 4362575931) (lf 4362575931)) (node (lf 1990819) (lf 1062964968028889170) (lf 1990819) (lf 1990819)) (node (lf 3195179) (lf 127555295051826) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13356032135) (lf 3375481) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999369) (lf 117653516058648) (lf 57728185999369) (lf 57728185999369)) (node (lf 14027366537) (lf 8265105228598277226574) (lf 14027366537) (lf 14027366537)) (node (lf 7584210991) (lf 7231970430594467725324) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706443) (lf 1008898686447255592) (lf 13892706443) (lf 13892706443)) (node (lf 4362461225) (lf 9150512887853136592924) (lf 4362461225) (lf 4362461225)) (node (lf 62127843418129) (lf 860285395295158292) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389615707) (lf 127553281785876) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159239) (lf 1008919577168183374) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 1135001672419229740) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980336797) (lf 936853738202202168) (lf 16980336797) (lf 16980336797)) (node (lf 17249050873) (lf 8707745999584586399782) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269903) (lf 1008885487811166224) (lf 1269903) (lf 1269903)) (node (lf 4094009373) (lf 138546787516462) (lf 4094009373) (lf 4094009373)) (node (lf 7047274567) (lf 8559955857719852957704) (lf 7047274567) (lf 7047274567)) (node (lf 3506497) (lf 111063023042616) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 8707800054874742849596) (lf 1597573)) (node (lf 10805813393) (lf 1008885488885170192) (lf 10805813393) (lf 10805813393)) (node (lf 1564855) (lf 117653516156992) (lf 1564855) (lf 1564855)) (node (lf 15638257833) (lf 107761266884616) (lf 15638257833) (lf 15638257833))) (node (node (lf 2885787659) (lf 774708755769425936) (lf 2885787659) (lf 2885787659)) (node (lf 1053944578930204834) (lf 136347495825432) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 129207314768011) (lf 1135024762163953750) (lf 129207314768011) (lf 129207314768011)) (node (lf 16309182643) (lf 909808493555646484) (lf 16309182643) (lf 16309182643))) (node (node (lf 936828446616682632) (lf 13086752814) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7717969971) (lf 954855485616799784) (lf 7717969971) (lf 7717969971)) (node (lf 133605361377491) (lf 107758515421220) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599021) (lf 846777889042399268) (lf 16980599021) (lf 16980599021))) (node (node (lf 12550643867) (lf 79169132363792) (lf 12550643867) (lf 12550643867)) (node (lf 66524816023593) (lf 94565516804140) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843297) (lf 13154115652) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 107763548586026) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 7674755370644922777670) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 92363272028184) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953868503918561476612) (lf 1117015860944044096) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040943819) (lf 8707529812508821061644) (lf 16040943819) (lf 16040943819))) (node (node (lf 42333143965709) (lf 13086752792) (lf 42333143965709) (lf 42333143965709)) (node (lf 3020201997) (lf 954848888547033116) (lf 3020201997) (lf 3020201997)) (node (lf 1695823) (lf 882780300131205128) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 7453286327881157722132) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161436819) (lf 1116999922454822970) (lf 14161436819) (lf 14161436819)) (node (lf 3825623077) (lf 963862685005905960) (lf 3825623077) (lf 3825623077)) (node (lf 1745093) (lf 11140849702) (lf 1745093) (lf 1745093)) (node (lf 1007735) (lf 1062957271447273508) (lf 1007735) (lf 1007735))) (node (node (lf 103914386186389) (lf 9297915697060171284496) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001394393267) (lf 102262098051118) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925349) (lf 1044946171204460618) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 8707709977384637136946) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 8707908152260916215888) (lf 2617319431)) (node (lf 31338833174537) (lf 116553870065688) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893165191) (lf 117655261069388) (lf 13893165191) (lf 13893165191)) (node (lf 110016824868412175078228012) (lf 7231889365801174908940) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 702640716170477700) (lf 927831143905607708) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1062952877763674252) (lf 1008892084880932892) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8781650092566125297806) (lf 882810539720867852) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1693423836756623416) (lf 8560172037099036901396) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 116558702747794) (lf 13087146048) (lf 116558702747794) (lf 116558702747794)) (node (lf 65424633258023) (lf 9150593959243499175976) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765696389844703002650) (lf 891817741525762098) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9445859000902036996286) (lf 6936804525309719674918) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221199) (lf 1134986279256440848) (lf 221199) (lf 221199)) (node (lf 4094124077) (lf 136347495530542) (lf 4094124077) (lf 4094124077)) (node (lf 7047258181) (lf 15839256684) (lf 7047258181) (lf 7047258181)) (node (lf 3424565) (lf 7305757431078695960632) (lf 3424565) (lf 3424565)))) (node (node (node (lf 22541666230281) (lf 3506553) (lf 22541666230281) (lf 22541666230281)) (node (lf 128105521160329) (lf 136347495432216) (lf 128105521160329) (lf 128105521160329)) (node (lf 114362498449544) (lf 9298140911126400680014) (lf 114362498449544) (lf 114362498449544)) (node (lf 131407344877774) (lf 7453367388276404027404) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1140973581) (lf 94568939110444) (lf 1140973581) (lf 1140973581)) (node (lf 7583834159) (lf 963856089681149980) (lf 7583834159) (lf 7583834159)) (node (lf 15101206735) (lf 1004411578487455764) (lf 15101206735) (lf 15101206735)) (node (lf 16980599019) (lf 846767993437601828) (lf 16980599019) (lf 16980599019))) (node (node (lf 13745439023113) (lf 1008922875703066708) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 819749697698054188) (lf 1515577) (lf 1515577)) (node (lf 16980287645) (lf 1044940129259290680) (lf 16980287645) (lf 16980287645)) (node (lf 3162371) (lf 7674755353052736733222) (lf 3162371) (lf 3162371))) (node (node (lf 1564823) (lf 927820693310636048) (lf 1564823) (lf 1564823)) (node (lf 95509714830349899919622172) (lf 100063074844726) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16040927463) (lf 882780298319003656) (lf 16040927463) (lf 16040927463)) (node (lf 3195205) (lf 8707800052675719594040) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 8707908141265799938108) (lf 1597575)) (node (lf 303139) (lf 756690501989793816) (lf 303139) (lf 303139)) (node (lf 1597507) (lf 136347495530560) (lf 1597507) (lf 1597507)) (node (lf 16712016041) (lf 8707800026287440527368) (lf 16712016041) (lf 16712016041))) (node (node (lf 9597722763) (lf 837759150552727568) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 756690503600504860) (lf 1417261) (lf 1417261)) (node (lf 1053962173196812426) (lf 105013293342740) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16980582629) (lf 6936723450620822208532) (lf 16980582629) (lf 16980582629))) (node (node (lf 1204243) (lf 10939662382) (lf 1204243) (lf 1204243)) (node (lf 63225610002451) (lf 1116985074618056744) (lf 63225610002451) (lf 63225610002451)) (node (lf 8043744303020015894674) (lf 114362027737124) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2105597) (lf 1044936275599491108) (lf 2105597) (lf 2105597))) (node (node (lf 12550627467) (lf 1116971880478343184) (lf 12550627467) (lf 12550627467)) (node (lf 12416630952) (lf 954857686519414828) (lf 12416630952) (lf 12416630952)) (node (lf 12987084341976450596896) (lf 1044942872669577284) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3408153) (lf 8707773023381373927466) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 8560226107782356140102) (lf 4630683653)) (node (lf 1035927981128999074) (lf 92366493253656) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15369674949) (lf 954876376337989708) (lf 15369674949) (lf 15369674949)) (node (lf 15772246187) (lf 846753699786424332) (lf 15772246187) (lf 15772246187))) (node (node (lf 81000834017446539126980612) (lf 117658683621400) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7315234829) (lf 1134992876326207516) (lf 7315234829) (lf 7315234829)) (node (lf 100949364644899552838074382) (lf 945860934235734024) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16712130791) (lf 6936804515414115024916) (lf 16712130791) (lf 16712130791))) (node (node (lf 46730922074131) (lf 113260637044800) (lf 46730922074131) (lf 46730922074131)) (node (lf 3422855189) (lf 1134999473396121640) (lf 3422855189) (lf 3422855189)) (node (lf 1761367) (lf 860290894329774122) (lf 1761367) (lf 1761367)) (node (lf 2105595) (lf 1044946171204288548) (lf 2105595) (lf 2105595))) (node (node (lf 103914654638229) (lf 774698305040252944) (lf 103914654638229) (lf 103914654638229)) (node (lf 138001260109995) (lf 117653516058670) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 945870277333106768) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 108863597101106) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3342697) (lf 4765048839) (lf 4765048839)) (node (lf 2751766537) (lf 100059853537304) (lf 2751766537) (lf 2751766537)) (node (lf 8486466157489704943750) (lf 123152819290188) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 138554371817700) (lf 8707664920497642422284) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 774704907479523460) (lf 774711505823563816) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3154468879) (lf 927827290380402716) (lf 3154468879) (lf 3154468879)) (node (lf 53331750412365) (lf 9396019212) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712130793) (lf 108861583835156) (lf 16712130793) (lf 16712130793))) (node (node (lf 1237015) (lf 117660831105100) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 837764092583591980) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698504347) (lf 14966734898) (lf 14698504347) (lf 14698504347)) (node (lf 8658067553) (lf 8560118003799113007142) (lf 8658067553) (lf 8658067553))) (node (node (lf 778263) (lf 9150404794865009737744) (lf 778263) (lf 778263)) (node (lf 68723570860077) (lf 1008922871206674478) (lf 68723570860077) (lf 68723570860077)) (node (lf 6778560549) (lf 5460866824533992112136) (lf 6778560549) (lf 6778560549)) (node (lf 3522871) (lf 7453367412465659838520) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740061028098951421956) (lf 3375485) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1044936279962468488) (lf 123151745384472) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 127557309071496) (lf 1117005965339525198) (lf 127557309071496) (lf 127557309071496)) (node (lf 8657969257) (lf 8707745985290935238668) (lf 8657969257) (lf 8657969257))) (node (node (lf 5435957261) (lf 94562496806956) (lf 5435957261) (lf 5435957261)) (node (lf 4362444817) (lf 1116978477548830748) (lf 4362444817) (lf 4362444817)) (node (lf 123159329751184) (lf 9932890132) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846315707) (lf 11140382756) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330320810210796666888) (lf 117660831318102) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8120639543) (lf 9297996777246626889772) (lf 8120639543) (lf 8120639543)) (node (lf 138553499271324) (lf 12617244732) (lf 138553499271324) (lf 138553499271324)) (node (lf 3260675) (lf 8560226090190170095654) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627507527822) (lf 7896134284241535614992) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 139100905906333) (lf 8265069186607118663734) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040911047) (lf 6789149491433807593480) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 8707908139066776682552) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 8707746011679214305340) (lf 286725)) (node (lf 6509830173) (lf 954842293356625936) (lf 6509830173) (lf 6509830173)) (node (lf 138551150084252) (lf 102262098100282) (lf 138551150084252) (lf 138551150084252)) (node (lf 9076870068535266164902) (lf 7231952413996934955016) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731907717) (lf 3539325) (lf 9731907717) (lf 9731907717)) (node (lf 90068884532267570048622626) (lf 113257214492696) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 58829979639883) (lf 981902374027870294) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023667) (lf 8560226075896518934540) (lf 2023667) (lf 2023667))) (node (node (lf 114908697059465) (lf 981879287706239020) (lf 114908697059465) (lf 114908697059465)) (node (lf 7583637521) (lf 774711499985092648) (lf 7583637521) (lf 7583637521)) (node (lf 102158438020456222141603906) (lf 1062972117538930708) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1711438235534573676) (lf 936842186350477348) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 1269787) (lf 1135030264486920288) (lf 1269787) (lf 1269787)) (node (lf 4362543145) (lf 981879282807078956) (lf 4362543145) (lf 4362543145)) (node (lf 778331) (lf 909834889686761540) (lf 778331) (lf 778331)) (node (lf 3178761) (lf 6936777505910978658346) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3277139) (lf 8707773037675025088580) (lf 1597587)) (node (lf 1400995) (lf 927827290380009496) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 113257214492736) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 666609713080860684) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624270987) (lf 1008895936393117712) (lf 13624270987) (lf 13624270987)) (node (lf 33538124898341) (lf 6862963500321660567580) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928551710789) (lf 860268901815189512) (lf 59928551710789) (lf 59928551710789)) (node (lf 138555110080740) (lf 6789167512429386874900) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 10403094675) (lf 107214598045750) (lf 10403094675) (lf 10403094675)) (node (lf 133603213598867) (lf 9150404808059149271080) (lf 133603213598867) (lf 133603213598867)) (node (lf 186922681647124) (lf 127556167467044) (lf 186922681647124) (lf 186922681647124)) (node (lf 2072813) (lf 12616957988) (lf 2072813) (lf 2072813))) (node (node (lf 85835946946058649289785356) (lf 8264843985735028801552) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1531963) (lf 1116987273641852972) (lf 1531963) (lf 1531963)) (node (lf 1153045214564843680) (lf 13288333382) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3440925) (lf 7674674294856513683506) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 8560226109981379395658) (lf 10000375941)) (node (lf 2751782949) (lf 927836086473162776) (lf 2751782949) (lf 2751782949)) (node (lf 12027736550504854511682) (lf 1117005965339246668) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727060930605) (lf 1044912086343516172) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95117487743115) (lf 756694358065217564) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915460059277) (lf 8264979100320919928860) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858267791) (lf 1062924286098661384) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577781975) (lf 7231970434992514236436) (lf 16577781975) (lf 16577781975))) (node (node (lf 5704458261) (lf 119857706909760) (lf 5704458261) (lf 5704458261)) (node (lf 1387141674337452052) (lf 8265069178910537269288) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 1108007568553951430) (lf 11409285162) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056439) (lf 14093533220) (lf 2056439) (lf 2056439))) (node (node (lf 12684861589) (lf 79169937850384) (lf 12684861589) (lf 12684861589)) (node (lf 9224227824150619963546) (lf 138546787123246) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 14093639762) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 8560226096787239862322) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (node (lf 3825541129) (lf 102258876825624) (lf 3825541129) (lf 3825541129)) (node (lf 14027382921) (lf 7896161339924160348238) (lf 14027382921) (lf 14027382921)) (node (lf 138554371768492) (lf 7674674273965792755724) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 9731956875) (lf 92369916002344) (lf 9731956875) (lf 9731956875)) (node (lf 4362461229) (lf 8043708243428550230044) (lf 4362461229) (lf 4362461229)) (node (lf 62127843434513) (lf 105013292859412) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712016057) (lf 8560226080294565445652) (lf 16712016057) (lf 16712016057))) (node (node (lf 5838921751) (lf 138551552344140) (lf 5838921751) (lf 5838921751)) (node (lf 100617327796375) (lf 1008900880973807660) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101288605) (lf 882810542673657912) (lf 15101288605) (lf 15101288605)) (node (lf 8657969249) (lf 7674728331454972461094) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564833) (lf 954842291477413904) (lf 1564833) (lf 1564833)) (node (lf 35738221912093) (lf 123152819290158) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906676933) (lf 6936642379230459625480) (lf 15906676933) (lf 15906676933)) (node (lf 3375425) (lf 7674737348549831868472) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 8707773033276978577468) (lf 1138821)) (node (lf 4362346513) (lf 9298122862643030704144) (lf 4362346513) (lf 4362346513)) (node (lf 516151) (lf 8265069188806141919290) (lf 516151) (lf 516151)) (node (lf 13282196226605860044840) (lf 8707691939896383438856) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 129205167038635) (lf 117655261069336) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291233317385788735498) (lf 9150593984532266614870) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880275) (lf 8707908114877520871436) (lf 16577880275) (lf 16577880275))) (node (node (lf 114909770817673) (lf 107213927350316) (lf 114909770817673) (lf 114909770817673)) (node (lf 11216124835160998084624) (lf 92363272077352) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 120410953392339) (lf 105015977410596) (lf 120410953392339) (lf 120410953392339)) (node (lf 1711438235534458940) (lf 11945787428) (lf 1711438235534458940) (lf 1711438235534458940))) (node (node (lf 6107389979) (lf 756683904919994384) (lf 6107389979) (lf 6107389979)) (node (lf 8120639529) (lf 1135001672419377196) (lf 8120639529) (lf 8120639529)) (node (lf 1827035) (lf 945863686705791044) (lf 1827035) (lf 1827035)) (node (lf 3178765) (lf 8707709972986590625834) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 127556503011396) (lf 1409359877)) (node (lf 30239724216359) (lf 1116978477548142616) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 117655261069376) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 7674512144379207122956) (lf 16846266603) (lf 16846266603))) (node (node (lf 7453250302387237781643) (lf 1135014318145765392) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59927477723179) (lf 774704905331245084) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535388872717) (lf 860280996443275272) (lf 44535388872717) (lf 44535388872717)) (node (lf 138555109966036) (lf 8707628896098669903892) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 14161207443) (lf 107214866481210) (lf 14161207443) (lf 14161207443)) (node (lf 1089973376418857106) (lf 92364077531176) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14295916693) (lf 828753597277077542) (lf 14295916693) (lf 14295916693)) (node (lf 1056891) (lf 936856480001851428) (lf 1056891) (lf 1056891))) (node (node (lf 10478020865789331144716) (lf 6715371526736136437776) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 94905178124558541550600218) (lf 100063074762798) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 13557555274) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 7674692309255023198258) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3195235) (lf 8707908148962381332554) (lf 1105927)) (node (lf 3825541159) (lf 100059182383128) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821735768159698950) (lf 116555749425228) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110016824881924623630630956) (lf 8560036924712169029644) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 95118293082253) (lf 89620667170844) (lf 95118293082253) (lf 95118293082253)) (node (lf 103365704237196) (lf 927827290380304412) (lf 103365704237196) (lf 103365704237196)) (node (lf 131405532684431) (lf 76972189581324) (lf 131405532684431) (lf 131405532684431)) (node (lf 2039929) (lf 7453367392674450538516) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670533) (lf 7516717091) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772796967) (lf 8265105207707556298792) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 1004406082942500914) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023615) (lf 6936777503711955402790) (lf 2023615) (lf 2023615))) (node (node (lf 270359) (lf 1008885487811018768) (lf 270359) (lf 270359)) (node (lf 35738222026797) (lf 119852807847982) (lf 35738222026797) (lf 35738222026797)) (node (lf 8929278100447367282850) (lf 15570821224) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309867) (lf 129754318340146) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7305658333200028598407) (lf 3408249) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 119852807749656) (lf 101716168335497) (lf 101716168335497)) (node (lf 15637979273) (lf 9298122896727891165262) (lf 15637979273) (lf 15637979273)) (node (lf 7449731119) (lf 7453331359479384997900) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706439) (lf 92369916395560) (lf 13892706439) (lf 13892706439)) (node (lf 3154452497) (lf 954848890426392604) (lf 3154452497) (lf 3154452497)) (node (lf 62128917192721) (lf 828743701672427540) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389615675) (lf 129752305074196) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 1008919579315667022) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651925142) (lf 819749694476828716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980386005) (lf 12819300408) (lf 16980386005) (lf 16980386005)) (node (lf 17249050849) (lf 7453376409769309945894) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564827) (lf 79172353916944) (lf 1564827) (lf 1564827)) (node (lf 8389107757) (lf 837769591349788726) (lf 8389107757) (lf 8389107757)) (node (lf 7047274535) (lf 747672307484622856) (lf 7047274535) (lf 7047274535)) (node (lf 3522881) (lf 8707773031077955321912) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 115461338054716) (lf 1138823)) (node (lf 15100813469) (lf 9150593946049359642640) (lf 15100813469) (lf 15100813469)) (node (lf 4362575929) (lf 119852807848000) (lf 4362575929) (lf 4362575929)) (node (lf 16712016101) (lf 111059801817096) (lf 16712016101) (lf 16712016101))) (node (node (lf 5033271307) (lf 89619861717008) (lf 5033271307) (lf 5033271307)) (node (lf 1053936882281627786) (lf 6346436651858344083484) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1053962173398212802) (lf 9150593986731289870426) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16980582643) (lf 9932406804) (lf 16980582643) (lf 16980582643))) (node (node (lf 936836693155233932) (lf 10939367470) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 3959840787) (lf 963862685005758504) (lf 3959840787) (lf 3959840787)) (node (lf 120410953375891) (lf 108864469516324) (lf 120410953375891) (lf 120410953375891)) (node (lf 139105067180221) (lf 882806686598234148) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698127515) (lf 963849490866044944) (lf 14698127515) (lf 14698127515)) (node (lf 66524816023577) (lf 8265069181109560524844) (lf 66524816023577) (lf 66524816023577)) (node (lf 1585337444088922192) (lf 14966882372) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3457297) (lf 8560172049193664806954) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 111063962566726) (lf 2483134469)) (node (lf 100616656707719) (lf 92364077334552) (lf 100616656707719) (lf 100616656707719)) (node (lf 11953940561512599404548) (lf 1135030259721961536) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943787) (lf 747674506507878412) (lf 16040943787) (lf 16040943787))) (node (node (lf 42334217707533) (lf 10939367448) (lf 42334217707533) (lf 42334217707533)) (node (lf 7315234853) (lf 1008892084880785436) (lf 7315234853) (lf 7315234853)) (node (lf 44535523139655) (lf 891817738707189768) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147447) (lf 97866467393556) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 5100797987) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825623061) (lf 1008898681950699560) (lf 3825623061) (lf 3825623061)) (node (lf 14295802005) (lf 14966636582) (lf 14295802005) (lf 14295802005)) (node (lf 1007711) (lf 13288128548) (lf 1007711) (lf 1007711))) (node (node (lf 103914386186381) (lf 774698303832293392) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399583387) (lf 5100797998) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990885) (lf 1062960575552520266) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 107764085456946) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764803079) (lf 3211625) (lf 129757942218856) (lf 4764803079)) (node (lf 57728185999399) (lf 123151745138712) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503909063) (lf 1135024762163740748) (lf 15503909063) (lf 15503909063)) (node (lf 110016824881924623227781164) (lf 93467883945996) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 774698310208405636) (lf 1008892084880695324) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062952877763674252) (lf 85769423683612) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8781650092566125265038) (lf 882782499154460684) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1693419988264484920) (lf 8707745989688981749780) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 116558232961156) (lf 136352529055808) (lf 116558232961156) (lf 116558232961156)) (node (lf 93694038668630720082395158) (lf 1116985074618597416) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12765696389844702937114) (lf 945860937054306354) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2105473) (lf 7231952430489609371686) (lf 2105473) (lf 2105473))) (node (node (lf 516123) (lf 819734301314039824) (lf 516123) (lf 516123)) (node (lf 4094124061) (lf 138546787221550) (lf 4094124061) (lf 4094124061)) (node (lf 7047258149) (lf 15838576735) (lf 7047258149) (lf 7047258149)) (node (lf 3359031) (lf 7674692312553558081592) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740061023700435124228) (lf 3539321) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101166412513416) (lf 138546787123224) (lf 101166412513416) (lf 101166412513416)) (node (lf 1044949476048404616) (lf 1008919573745631310) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 62129722695761) (lf 7674728317161321299980) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140973577) (lf 837764099630121004) (lf 1140973577) (lf 1140973577)) (node (lf 7583686673) (lf 8265123215508996046876) (lf 7583686673) (lf 7583686673)) (node (lf 14027448465) (lf 909808494965243924) (lf 14027448465) (lf 14027448465)) (node (lf 16980599003) (lf 882796790993436708) (lf 16980599003) (lf 16980599003))) (node (node (lf 31338296188949) (lf 1117009268907638868) (lf 31338296188949) (lf 31338296188949)) (node (lf 4362543159) (lf 9150404810258172526636) (lf 4362543159) (lf 4362543159)) (node (lf 138553499271380) (lf 882810542942093372) (lf 138553499271380) (lf 138553499271380)) (node (lf 3187075) (lf 8560199068592405823526) (lf 3187075) (lf 3187075))) (node (node (lf 1826967) (lf 1008885487811264528) (lf 1826967) (lf 1826967)) (node (lf 103916399599773) (lf 1116992771199598646) (lf 103916399599773) (lf 103916399599773)) (node (lf 16577798375) (lf 9127100424) (lf 16577798375) (lf 16577798375)) (node (lf 3227973) (lf 115461069619256) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204363) (lf 3244369) (lf 108864805060676) (lf 1204363)) (node (lf 319523) (lf 774704900767711256) (lf 319523) (lf 319523)) (node (lf 565315) (lf 138546787221568) (lf 565315) (lf 565315)) (node (lf 1117020816129425576) (lf 115457848393736) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10403029131) (lf 89619861864464) (lf 10403029131) (lf 10403029131)) (node (lf 3020251173) (lf 8264898035527627112476) (lf 3020251173) (lf 3020251173)) (node (lf 8634058124478159274122) (lf 105015709261880) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980582613) (lf 7231871355800711905300) (lf 16980582613) (lf 16980582613))) (node (node (lf 3422724115) (lf 13087146030) (lf 3422724115) (lf 3422724115)) (node (lf 63225878437907) (lf 1134999473395974184) (lf 63225878437907) (lf 63225878437907)) (node (lf 8929188018558074372242) (lf 115461539381284) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17249050813) (lf 1062950674377408548) (lf 17249050813) (lf 17249050813))) (node (node (lf 14698373275) (lf 702640709794234384) (lf 14698373275) (lf 14698373275)) (node (lf 16644513974) (lf 963864885774172204) (lf 16644513974) (lf 16644513974)) (node (lf 12987084341976450596896) (lf 1062957277017636932) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3424537) (lf 114360618450986) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 8707800060372300988486) (lf 4630814725)) (node (lf 1035920284480454790) (lf 1116985074618007576) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14295801989) (lf 963883575726948428) (lf 14295801989) (lf 14295801989)) (node (lf 9224444023324234301610) (lf 882782497342259212) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000834017453136398098442) (lf 117660831105048) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 33538124849165) (lf 6863008536317934354460) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858300615) (lf 945830694914506760) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712130775) (lf 7674674278363839266836) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946361877) (lf 113262784528448) (lf 1946361877) (lf 1946361877)) (node (lf 4094107685) (lf 927833887450169384) (lf 4094107685) (lf 4094107685)) (node (lf 12618104422856248672278) (lf 882810541734133802) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105591) (lf 1062960569982205988) (lf 2105591) (lf 2105591))) (node (node (lf 103914654638221) (lf 774698308261478416) (lf 103914654638221) (lf 103914654638221)) (node (lf 138001260109979) (lf 119852807749678) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 13960208464) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 8707755013380910923826) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3178861) (lf 9597689991) (lf 9597689991)) (node (lf 7046766629) (lf 100060658843672) (lf 7046766629) (lf 7046766629)) (node (lf 14027382981) (lf 1117015860944044108) (lf 14027382981) (lf 14027382981)) (node (lf 1135037413930598572) (lf 6936804511016068513804) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1171471) (lf 92369915854888) (lf 1171471) (lf 1171471)) (node (lf 3154436111) (lf 1008892084881031196) (lf 3154436111) (lf 3154436111)) (node (lf 62127843434573) (lf 14966423564) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712130745) (lf 8707754996888236507156) (lf 16712130745) (lf 16712130745))) (node (node (lf 1677910035) (lf 119859854393420) (lf 1677910035) (lf 1677910035)) (node (lf 101717107957911) (lf 94562295332908) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855819) (lf 1044940128856637490) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067521) (lf 103365233573926) (lf 8658067521) (lf 8658067521))) (node (node (lf 86441664369572614215221262) (lf 837748699823554576) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723570860061) (lf 116555749425198) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906709733) (lf 630578717038575624) (lf 15906709733) (lf 15906709733)) (node (lf 3359035) (lf 7674728341350577111096) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92918464454791) (lf 3391869) (lf 92918464454791) (lf 92918464454791)) (node (lf 127555698237576) (lf 7516815384) (lf 127555698237576) (lf 127555698237576)) (node (lf 1663051) (lf 8265105231896812109908) (lf 1663051) (lf 1663051)) (node (lf 7584161873) (lf 7674755338759085572108) (lf 7584161873) (lf 7584161873))) (node (node (lf 5435957257) (lf 107213926957100) (lf 5435957257) (lf 5435957257)) (node (lf 7583834157) (lf 1134992876326748188) (lf 7583834157) (lf 7583834157)) (node (lf 1728595) (lf 14966489108) (lf 1728595) (lf 1728595)) (node (lf 16846250203) (lf 1044926379994693668) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428900450345598996) (lf 1117012567442522202) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35737953558553) (lf 94563100786732) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553096568988) (lf 14966816828) (lf 138553096568988) (lf 138553096568988)) (node (lf 3285391) (lf 8707800042780114944038) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 8043708236831480463376) (lf 1318945) (lf 1318945)) (node (lf 103916332482716) (lf 1116992771199991862) (lf 103916332482716) (lf 103916332482716)) (node (lf 16040911015) (lf 6936723444023752441864) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 7305793462074738245692) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p28848 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x146e216851a8793104c1e443c388260f0a1e0c413078109061128240847b089411e4243844a090a14cc22705310ca61148328865b08a4196451d885a147211dc2250475153e2c8854e8a9b16442a6454b8b22152a1b5c41506d50dbe20a836e866308a4198432b84520caa197c229065d0a6e113829a88bb10a422e449b8856126a24ec42b0939148621685208a8f16442a345498b2215222b0c58f0ac144a62149128a20710b488150f9844e43e2843c591210d42fe11490bea11b10548464657844a195a839c04b20e544e62f086a6a26f0104046513582fe44ce421879f90e61e7a3d7c7af03bd44c601e8438a25f16fc3534833909220ca3ecc8730fb144b62f38440a257018c0368478a25301b4302845ca24f408488a4439883e10e2892c5c1003a08fa891c5850ed6166a4fac4e913e9147e216851ea24308141e8818b0355447e3b19115223b081c88dc84b03561eae3f887aaa2331be41e1459f8b0a167a88bc84310e321cc43851158b0a081c2cd5113985230bc2808c30a22317ec30f451f8d2a147a887c5910d8e115c2a6451f826a147a886c47908fa12fc22e510b885618f42e743c588260f12884c0630119441e0958520a20b005400e808ca207163c2c8851a8c07180c2ff8754a203149470a50ff85ee2f1287ec6f907891e2e216851e8f0b216c341c83d0f1517c611285fb04790d562f8868306aa16c411a878510a50f1e20983c6a1f7104c37c83c6a1f318f40568298a1ef1d6438550f5842a033c08b50f38baa1832142c221012a0a1221ac41f08690a2e1108095051543c62ea8438a1df03f407f8de0a1db1d1c39e86eaa1d71d6c38550e988261a2434683c8a1cf088404d828a8ff720f43fd50e58bca1ca435347998fca1e625fbc60517ed438e0a481aaa1c31d7c20d50df8b0a1d9c277859ca1bb1f2c3db4c618de61db43aa4ba58dc21ba43aa464781360a2208dc11b0c8e1924630411b972619145d241158236079408a50db85e20c144e250d98b9e1a5c32e4359881e0d6286bc7890fe943560198436a1a700a4836832506dd433681484b31d094126051849893eb13bc27189f48fa3222c3e8502d8b0a16740d4902190821e9644087a48de71bd437985ce81bb18d433a40d981b2003c06e423f844a08fa744c0a309352fde1128bf69cff39fc81690cd204139fe73f84a9094e3a2273fd049096639fa868c5e10dce187a867c18d0aad433625584a71ced432e051849ca193177c863c6310cc143163f688479092211a861c04720f200a2860c58f08261c0c3aa50bf8d2a04d419650bd8d0e173c35e86aaa17717cc02e844ca17302a42e185c10b7a0a6c0cc8028a16f092c85ac22b216701dc858c7b90f1321ec3c450af808e0542856c10b01a91dde3bb85e11ff142ae33c864ea15313ec2d350a7808e42960e18150a147182423c50a190c21eea84fc82d11161e6a84ec265045503ee01684b101f602f284dd0750fe5426612f829f0455425e12f8f1aa12b12a47f65093886e1954848c7f710c321ac430508b85b63e2a3ffd07d1fd91e0e33c860a8eef17947fd87830eee3c6c2f48fe1007e17448478f1b0bca0adc7fd47839e3617a47f0803f083e17947fd85d10ffe10dc78d85e51ff6422c2f48fe1007e17443fd87830f7a423e12f822a8fff129c2598fed014639a23bbc7bd0f061fec3db87770ffe3c6c2f48fe1007e107c2f08ff90ba216e42da908f1d8210dc25384b3095a3fb47348ff1038a011c06a810b1c16126c25a84bf1fd217b402b844aa11f1ef43c187fb1e3617a47f0803f083e17448478fed094e10da847c5e91fc216e42da9091211e1272848cf1b0bd23f8401f841f0ba210e2847c5250ab23fda846c6cb02e20dba405c80b10f21fca845c2ab05863e2c0508e68a11319e432850878d9605c42a5478f901621e43c750858dba1b8c3aa508382ca1ad4840c1830db2056e3d0884910e905560ad801102a9169e2c685a6a0fb10ac83e46578bf609c41b1806b0481194e32b85ab0ca541fe83c8150a0fb18f4056849aa0f716bc3055079824e04940fe5065854a209a3e4c22920c913562c984d48f0b1e143e44807907a201a83bc879101541d63bb87fe800f001c00085ef046541ce21390728f9721e43e54827800e000c31382888eff1dfc41348578bda112a3bdc77b10ad20063bd88008f8721ec3e150738bd214ec22050718f8621ec3e6506f8ec21b523e0c8790f811e5e43487968ccf05ac0b780288cc7199c2da8662a0db05b40b4802897ef01b412046af80fe021401446a98d5e16dc3544b2797ee0e2c1bb8387164d2fde8368bf706f22cea836c37d071e2c82532ca6520da0e441be8a5ca0db29945fb837b14e929961c5837707122992835c2b7056a0a7c72c50699e960af472250678cfe19ec7fe506582521a341965063a0c63fbc2598fdca0c712ac2548fe4a0c312cc8004faf86ba0e7a115c21d04553e9e11285bf0646090a786cfa71f5e0ccc19f8f0c9f5f3ebc19a8f24a0bf22644aa88a305ee245244cc899123e0bcc45549c385ea0c244e1501d8cf619fc80e48c587120e2c4624fa79f4e3c6419c8fd691330bd41848898a0bb019c03581fc93a70bd418489d2a0b701242204ddf808e05626eecddf1bba00b40188e269bbb377c6f180371bb9377e01780350076377a82cc2130835) (q (ReplayFast.packedGroup 6 0x485c135825d1e39485e706825f1be11f762cf835b0fba212a90ac6670a99430e05082272185326e35b83850da5046e64d811b1745450e8a1913aa3ff0e148ff435b870a058c35b835aa4270af415b8e46a4230af415b8e3aa41f39ac15a8f1ea41b3d3415a8e8e9937046c64d864b18b9482e0b881fca0d341a415b82b51d1948260b8854ea40f08340c152058d6a1b528ffc16323fd04ce099812f03f9480e8268e8d095240c2900c50f0a8d47fe3b1917b841a45ea8fec00d002e036a8fdc20b07ca1d7c8fcc389083547de0ca83c6a33f3e9c8cf51bb852e19c48dd51f589d2138c6234c7d98fa32628f8c633052d46661fd919898fb318c26e8c7c93f747c450b8a1909d227ea8f9c19521f947c68f884eb09de318a8f8cc9909da317a8f7d0fd216f1a3435547ad8a1e152a07bc58502ca42dc2cf40f58316103410180f7034e03d407c87ad0f3e05ea07bc7a70f461e7c3c080f702f547b62f286a6a3d7015411a50dda1ba08aa8f4c63b0531479e0e9817aa3cb04fc10081aaa3c7081c2749180a3c31bb438647db8f421f6a8add15b0361477e0b4836aa3bb205442251db86260eb28ecc20d23a5475e0948328a3ab05c42a651d3a27643c6869870a903343c40d347b18f6220620cdc19b03f947463d481aaa39f1eac0d6515983161bbc8ac81aca39b1e7c3d651cb8f561c2a8e4c50f210d471e3bd87f4a38b01c4116860904f944b6024912ca3871c0414783c6a383426404651bfa1a644ea8dec1ed023142a610c876f215146ee31e84d4a37311542695133840e05048999114a36f04a40ab51b584321dbc2d351b38b6a46c62e286aaa34f0a348d351af88a211ca8d6c141035146ae3d487eca35307942d351a7864200a28d2c19103261aba1d7c28103160eba8d1c071030546860c8819300510ebe1ef83aea33f0d9c196519d845a0dc28cdc837102546660ca90faa32f167c899d133030946563ca8864a3271b0c3aa51918902463e33784b88d231a443aa518d8ef61ee28c5c0390181462631d829aa30f1c041e351858d0e1aaa8c1c797108a16628c0c75d0b3d0ebe37783aea2ff18cc14a517d90a61fa28bdc59f2266060a8bcc7bf0ff945de37884810aad45d604280cd022945ce20d90d9030545c68368370a2df022c08a516d81ca12ea8b5c7030ac145a60a0817ea2cf0b3408a5165819a031c0145163a0da0daa0b3c1670a8144fe335913ea2c3011c06a515d8dfa45728afc0e9023145760cc832707911f96322875b031a1bb4240870d0fca155a8adc7a70f3e05fa3d7c7a50f5d456638687ab8f56221a8abc0eb0231222e44581aca2ab114c2e7515380c608fa8a8c5fb047d453e0b28182a29b085c2d347e58fca22128a5c1410355452622884d7228f1d2c2a65145840e167a8a1d02103594506862859ea27f038c25c510d8146036a878c7a50f39438627d90db8432169a86cc7a10fd9155628085548ff31dfc3fc50d58dda1552869c8531081433e3fd87b2a16f1e0441f509980be01840fe473b8bbe187a0efc1df0e75424e00b808ca0b311442a648498dda2122816c1350d2a0cba447c8530e1d223626d888b81620452444c42b2219220620a90d290ff179486c487b883e424a1aac21f06a921e6103902c90e700c485b459b8ec6166a435c03321e121a618390da8817102c8704857883e4352323c62b0c8d21262c390ce907b108442b483b8bae4262143c221050d0a261108288891f108c24744478842111a226c42108990d6e207835a846b087c11a4233843e08ca118c21f04611236211848c86af103c1ab42e388220b8a3f8c40b20b1106e205841a886f107c21b4433883e10ca21dc41f0875142e212850a88931084224444b8842112a227c421089d141e21285068a1b10942864509884a14222abc5870aad12e62c584b88f631fc43d847ef8fe21fba3eec7f10fb9077e42481de8f5321243d448179092205a3f2c84910751e8642487a08f7f1f943df47958fca1e523c6c7e50f19002e41e800a904320f44104793907a1e4a433c86910cd20564348814905721cc41547d590e61f52418c8731061214e440887e906f220441b4829910220a2427c88b109d1e064458780906b222c41a482d911620b2408c88b10211f7e44587de8faf222c3eb481f90d6207a407c86b101d1f8e43587e28fa721ac3e9479190d61e4240ec87b1039213643c884c8eeb21e43ba482390f2208a39dc88f0e752146446873a909f222439d45b1909e16c2426c84d0b611ed642985b08f6721442d841df8f66077a3d8c7b503bd1eb63d881de8f031eb40ef400b8f02002a3bec77d00151de63bc800a8eeb1dd4005459d840e16142ce8841110221fc377870aa27b012c29b8440875b10341d643af881a0eba2aac5870aa914fe2c4853e8a8316242a044bd8b1612f225dc58b0975122e211848a8913108c244513b8b0a166a2cbc5850b2d16662c28598a25b109c89651238426448a88cc4132231416e213905aa217089c88550fd882643f2883c42d220d437e10890dea1cf18ac873504988564122865c42b21953a262158e88a177108485d44d98b261362149c22705250a5e1138296852b089c14a4441884e110224fc42b093d12662158498892f10ac24b44d38b26134a268c59309a1135e2c984d686db10541b64371882a0dc21b9c41506e5) (ReplayFast.packedGroup 6 0x70c14e82c90062015c6c78cd5001634fa18fcd2124c2104c20a803f063e0ce419e8335089a17945f78d7b08020a7416482cd04561ef43dc87930ff61dec65e8ca700c617ac1218d751ad616fc91986cf21c9329e65d8ca6997b104c200829d0806068c65d8cc919d603e404a80ba997732dc2918438996f105435685bf048632be006801902ad2fbe3948d7a8bd709bc913444d848a105412f8ce6863f297c930844d1abe0c7c1228265244e32c218fc5eb007e0c7c11545eb88260a748bf8d39054e48ac6a6431f8f7a1ee43fd877b087248cc29186cf0e4e1aa2111c7b90ef648ca08fc223023e0c7a29ec05702f201e208fd2610826105422685eb14be342c6b0803f17de16f4657823b048a14f4115829d0556047a29ec2450a7932be5f785bd007e104c00b8063053632c469c82650a7a0aac1154bef807e104c20a823d0486091400b853d04560a741558cec94bf104c20a883d86560ca42df87b58032090a226c413082a11322f5c413082a491c6a8444da48e355218fc413082a491c6af42238446373a18ec1c905a10c5604a80bc84470c7418f8d931baa0c542268da50446189c657922704de0cd469d4223862a113411186850bd5113601f844d19760adc9138245198117ae20a85eb048a08ec11e9227002e16f465e8559093917ae01f844d056e3302111c315007e107c22682230b621ed440087bf0bd6091415b822a8bd7498420a823b047a489c02780170b7a32dc65d849b096a20f218ac03f083e113411184a70c4a0c543d987fb086d113693084150bd617b41218063196d0c56209841506320c545f7431f863a498420a8d131956345c695922700c617b412282430cf216fc305885510b2218418f8d19094e189460d8bd305ce194218fc41f044636946848627054a213418f8650863b088c9308413082a11341228265047608f46898d171a56013c00b85bd0b7e17ac20f803305363424313831d1a32126c25a883d20ea20043f985b110ae0c7e3428a5f1a3d0c76313841f0446104c20a84a7013610dc3f9884d0eea0c7c18e8bee889b42c42268d2094bf10542598ccd0a5a15640518521093a00642de8242889b364c52f844d10ad297e01885ed00ae297a226c0310bda015c210844d10d6297e3fe87f50f1a1efc3bd807704560c04305444d8062015c2098523089a3754259853d04560cf419c829d055633ac69e924919a114f62f68a5e889b17b421082230826105466c8da51b6e12a4671923701420a7414d822b0c4216f42e287b7048641d44268019089a1a1429e878b1b9536962098d578c7a02b414d4cd98966129c6ab80a1015a33626abc41305260a74660c22b14bf1ee43bd87828e9f128c32840b78bd202dc6998745082a1d3c660922708de09bc3758a651add02de05b8d330e8a10543a78dbf08d641cc67d8d570dd635bc0bc8a6914be0e045404d579a42373c13285d720e633ec01792611b4a17b492086cf24c61834220885d00921efc6ab8cdaa4d70c2417b8bb69b7f079c03881f9023236fc07f926993c6271c17a89f8816f02dc69952678826105492340b78a6a02da931c413082a1a64195926319f549963bf8804a4c7356419e8d20a16349846d24d57856a08aa680c0f9056a42d267cd0b10455264e4c98381132933b61498d3899cf0e746ba411f852a34e205bd26108261054220800d001e0044015804b008a012411d8243048a16f42df85eb0c2a0a6c66d874f03ea15343c58413082a0cc46d28421016e34046538ce719d633b467c85d700ae0874154800b812a048c005822a816f351421080951982348402b8413082a0cc410e80b720ea1dd42268121023e14f43c58d56816f1e1c3db8077016e08ac19e85d71abd002e00587bca4c3105492fc60500da090a92ec5bd002e090a92dc6312195496600b80d4a4af1edc3de87bb20ee1e4c430848d017a139c3285255897e41f2223c5ed088d494e2ac90caa49f17a492752518d161a92927c53520b54936318865ca497178c82d464f90c2193a91bc413246d2dde5c6837f16ed45fe209917ea113174c844524983860ffa923c68d0655491604a80c0a487007c0ab47918f221eea920c415073d48fe2f086aaa47b07146ef523b8d161c9c35652398bce48b291bc0a105250c6e18d884ca46b17b402b844ca46717b4879450b8d0a048c28552318a6648be0958156a45b0114220522b8e521002883c68b220d48a620a839ca44f1054912c0630475213e1f2840a881b1034377884ea4431f5c3f35179a2f208aa755c03f00763aaa348c6930d211c36377870ca43f02d410181ac8aa3487c5618551180a15bc60445518aa230028c7c6330cb945560f58560980703948c74a6789aa135c24891548aa315442748c068aa3487c56183f118161c9c29c85350aa2069477784b31da5154690f8ac307e2302c2b48c030aa2299a604c3f1181515462ca8ac30aa206342be869f181204fc3b18878a43f15c42ba856b180a302c6018c010eba1bb490f81ff042a488290fc575181615ac60186ed0ae230143ae8c010a720f2c533820d07de2de490f922193be13ac91052238d6a05942a0521f8dda1d7406781cb03da487c910d1811082214c3838645180d487e26d90f4a3a71d748e9521d81ce03a4014521b87f243ea90cc1650d6a14fa869d0d30e1d45661ef9158a42f))) (q (q (ReplayFast.packedGroup 6 0x7b408b52e7a5ce0b9c17688dca5cf239c17288faa5cb101c0ca83c8a5c7175442b52e18092443290bd21704b609a46fc52df812a189c14452dda0f205628eac6cb23a94b6e2fa85f70ea94b6635b8358a3c7167c8ee84baa1a71d9c32290d323c54b5e00f8011021a070406a52d58c5a177c2e752d3846e0dc2968c267242d12f6072866f09794b3e9678eb706723a5a967c34306763c3a966c21501d207f2957c5ef04654aa62c980eb03f94a26105817e917f089421486050de522f645e88bf0b9d323e102820f04162632568c5850b12323a535cad1029204fc5354ad1944a051c56850d98c7a02b42b6849c9bb319c42e74db38e921352071c0e309ce19ac25d4da981420a620cdc58f0335352610381aa9a6f1d8c902451da54e1472683c3411a49213616580d68a3b36a42108d070b1e164c3048d970baa4abc6748cff2512147469b8cdf1a4a37646e48d5d043a00fc3428d49109a1fcc21b84a7209236ca6a4c6210c4a43646d94d378c124abc67f928919d2365c69b87c9255a0d742ea8cdf1a4a37646b992a9007e098c6d984a7086e1ff43df822b067e0aac6bf83b11a914abe6cb92af0baa00f421c87f50ef64b34683860b04be3492966d2cd1b5234dc221860908e6018c2c685930cf237642f287270cba13f42de808b047d4b366d490a38886428a965c68d21414b2634686a6a58f4814416886ca58b137c5a352afa58a148c95752c5a54e14946cb52c3900e1ef229ec02f0a794aee2f4905aa573010405090ac8c9b2184326529d8f821e1a945c5c50b6e1992944d29d19fd359631982cb1a9f028414b4d4b9a960cd419f8d4e9a97359419c8d4aa2071e344044ca58bae097c65250d98b1e164c051849ea1570cb41e44dc582fe36ee86c841a9b4714b48814ce999d23492683c5ef0bda36a2439c05510e533a66d192891ba6423c3dc877b04be175c6d18dbb19d21e0c6834dbb9ba614e484787bb10c21ef43c982b5006e175c2c6858f0b2612642bc8577092e023c0d187050c4202ec07980fd09fa42ac6e24da39ba616342c78cff1a4a00dc94e82b5211e1ef43c98539257236ec95d8579012e068c060928b1b454aee2c6858f25754ae66e985d7006e0ad48478db30956189404b853925714b063df908ea57f04a40a8508f806e175c15a908ea57b301c17b8bb2a577071c2bc52b98b1a163c3de87bb0f262184060865503461c142bd52b78bde015412c82329b4712a46d1509d8bae427295ac5d704554a660e3858d0b1e14e494c451d8a5e1472959c68d0a723532953c58d0b1e14d4953928a99eb1cac3564ce98b22164c2f785ed19d244a467a47b18f6212e2958c2b51a4936a62c885931a6e44a46d452afa2063722956c68d02520cba955c1a302a14aa62c7859320914a2e927858d03d207c42c7907325154a9e3958576a54b01742f9844a9ac3358420d477d8efe1df2951d13b2543445c36c529fa26a44ea94ec7270b1a163c29c8576a537179c89e52998e5615ea94bc68d065d4a5626e84e314fd2a1e53c84e9150d4a4e1b9839ea52345f4385528f99f201f2946c2db046514762c8858f0a39440e3459102a517072c2bc451d82561472944c58f0b264a1e3188496a50b1d7438752838e06067c1e35281859a036221dc6250bb210ea93fc6d5222e44ea93ec22504f149ee88b86d4a38f471c305527984d61e0a93bc05d0465495e04b862524ad49d6396863305921992939c6330cc149c6318849aa4df18f424e526da31a08aa931c3fd05b1497604b84ab017949260cb85608e9f189433b874ea483421c19650b1812e1894858523b812e12ac06052338bda015c225428b8c4e0ac4145424186ba09028f5c5ef23d548ae2f6860ca4131f0c3bc50b189561232850c35d0659373e25984369b9702ac05683c69b7f1b2c90447e38fc61eea3e2c233061a1f4c3e24db7803e036a6c9c7650836363e69386d49aeb104c9154d6b803e035a6afcd2124ce357a6b0c7810fcd357e6ac833d19f5355616392369a9b1c9c69ec5e50d5934ee25386250ca934e691b8d3e9a670ce46ac4d2b8bca48ea693c7ef10ed347e32082d09a331f041194d178c4e1942685c011003e035221dc43b21221942684c01f065134062e2832a99db0b0c1154cd9803e0cc2669d0a10ca132c62f68ca4995701dc3c2860a994b19fc30542fd85fa00cc0168cd485fb32cc01c8ca485d30ba417e8bc294bf17b4305478b85ee0c2452845f18d161e2a05bc53b02ad002e6998415016e002c2f8827319b233b46c98a5f007e00cc6554a5f882a17ec1218019001a297c3e48d0b19620ccc6874cb1838e054252fc4150bf6090c00c804f001a17c412282730bba0cfc19a8a5f1a9a32c40a881c31a02334a678c5c5053533b666c8d21068233ea675c1c501a9339e04a80971a7e36946c34ce3806610e486b807699b310542f882711add33461c2839716dd33362098415052a4974149400b816e002c66685d70baa344a666cd9b0bba349a005c0b7001634ca664c5bd0cb933060e38152997b17943528cbb8b8a197265bc165240a329e0ad817e97df0c2417b8bba8bd718c4744411f8bca1c9c352400b8016047a226c5e50cb90c7e2e286a6801749842098a5f063e360c6898d510842087419c833d066a35dc2268cf11ace179439485eb196e100c2008cb30a66) (ReplayFast.packedGroup 6 0x3bfa9b9c76522e5264e9b9839113254dce4ee837b13392ffe5ff839106fa298a5ffcbff06f62a52792cf2505fe0bac9b94f259e4a0b9c1c58beaa6e7372c833c39114a13fce8338ff50cf23fca9b2cb4926ca2d4a9b8c26b04a23d729afca3d16720dfc592535ba6b64d7a8b9c20b22e54dbe60d82e717a54d769ae8f34a6db40b41b94f3f9e6a39242548f3ea6d74bf479a84af1c914c9e17f82eb264d4d761528f0485cb0b9417f82eb05f62c3a1a2d35d06894da660d8c3309ba309a9aec5b526b94d9e0cf83c8a6cb13745a142e585ca2ce41738b1aa6c701b411f535da0d2353c9b050bba17637da174d35d05d14d867a582a51e114d7e78582a31c914d76175830105fe27129adc2bd054a38e21adc76504160d6a9acca03142a13744fc4f079e8a0a94783535784164d5620d8d270db14d4e53987f115210ece1d9832ea6a330cc1738be6a69f083435b82f98ec64d3a174c2e913de0b9c4e842e585f20b945e1534fa4f6167a987c8710da949e601792789b534c3c6d4534186264b62994d0510cf2414a993c649176d4c3e33f867b1de136a677486791dcd0d2e0a3834a868b4d041a28da9261e2e9c9948f1aa61f186c30c4da9961236a45d393270eed36a62f086198e821d2c3754345a68236a430c8345261d4d0e3ac86d4868b0f2c5c59343174e09bc0388a4b0eca0dd43a5820b08361fac3cf87d5030605740b18b7506e60c441a2534d81fa39129a5cf4904a63bf2736ce6d17154d263b19347841a167a9a2c0eb267313dc08c461986ea4d046d483cb17164c3c99c86090c322e9c52587650416106c3f588710db54ce66d49341261e09ec9a28b8b06ea0f2c2da85b30e92292c7d7867516d20bcc4df80eb2672045408c8d4f03c208541e483fea673136c27c9338a68b0f2c5c5934386ea292c34e86a117522e748fd81470fd61f541a5530fa6824c3c5c550c589f643129a0c5e1267942ee1288efc900f129c42b4233a0e208ca3e3c7c7100e42ea99fc4c50ce94cf67a586791e914cee5bf922185ea2d821adc35b2442106a862c2190b6a16cc8624df5805e37d299ccba304164c8299bc1c702a94cd652282f514854cce09f9331a26a167a997d32f05ea0c14580532f960a0bc45af532d83a6069a995c21326414ca61c88a4aa64f0e6452553258ea61d440e1907ea64707cc08850c5823203ac33a47f1a24643143f853218ed64c7e8a087f08f0b1e1403b531d97164c564df82f316d12dae5c682f516d5456e09f89bd8402456a4dbc9b705ee0bd44de49b796be0c244db4da99b524c52950d2a10b3d4c6e1c88a449557051c5555319898241f298bc79324b94c562f08f48a6272e3c17a8b6ca6231adc36c40c3894e3cea05fc0c3000602fa86bc03300ee435c42b530f961239b61768b689c83211443386809b5316d46d48f4b1cda3902986cf2507160e2454a4f2598720e445394f2396722d5c1cb8a3c9c8319e42da8b8b0bd23c9478a8f17256e3c8c14b80ad014239045ca52f787ca2ea2792c38914953c866e58c389cdf372c61c82e717d5372e17f82eb17892df66e583e5079a2df26e5cb7907b22e3a526cb8d071229326d4c5b51b523d2c6e58e6d85760a9497b8d4f1e0537ee73784a71cd9372e33c86090b6a2e5479085e925da09ec6fd92fd1e4a372c983ce411e5a12ac71f4e418966129c72052fd895a12c471f4f259e5e12cc7214f238e9247dc55783e3171537ee3a480411bf53c865ca85b50bd24adc79084b3094e12b471e8f23260a3c9297dc4a91ce54bb62db85b50b664bb41ae87b58f6a0cb295bd2b716f54be655282f515514bbe0f081ed022137ee6a78dfa9e0304b41964dfb878e47dc0ce80da9b5337ec33c8da904a609ac9838f0105760a9477a92ef1e053c062d98f270bd23c042568ef722a637d2780c5e90b6a4adc5bd92fb1e014ade1e68b8a9e033bdc77d84a71b963be26d4c5b516122d0c97b82bb054a17a47908f03094e12b46d48f231b963c926fdc5b51e5637ec780867f256e4bf2780cf2b0b6a3c0495bd2f70542353c785529d806649e602a92b7253a01da780cf451e5616d458385e91e6a49e497c8b031e02372c79f84a91a9e3922985c10b01af010406b4dcb8e9213046e5849a9e033c0478582db16014be61e68b04a4f33cac2db85b50e924bbc78592f924f22c0c1d48f12a61308540e55307972a0be460d530589823a22981c16522f54c062d79088a5ff17bc305885510b61f043fd8007086d4bf65848dfb84a609ac6fd8f00a5f716dc2da874925de4be697683c706ba04c419651c7a38e10da979d2f317514bde97b82bb0572392297bce3d057a3caa977c5b50b664bba6fdc5b322a637ea97ac21502214bce1f28b8aa5e31d246e5829707854bbe11f8017052d4bb63a483c3078a02a414b52798b6e16cc1ae824100320cc292bc4a324ad465e106919681ef083407b48818b96220243dc5d910f510ee253843aa427174c93c519f80d6467a906d213241947663ae91d88b3b0f642ce52d58bea4b52676c03719d944c62ea91309a77176469d474f8ba61d3a8c8c0e5232145de0c791768b3716142cd52eb8bba4baa96fc2b125bd34ae2968d2aa5a705b4969509d806242728f5c25923d54606103918090d7107c43546478442191a3f8c76b0fe1441e2999106a5d700fc21b52e983c2)) (q (ReplayFast.packedGroup 6 0x18dc6a7533ba5f208043b0874b263604fc65b8b6502e2014c2a586350c5a14c42998eef1dc23b4c253933aa803445c36b405382e2014a9ffd02d210d4ff6100913b108621043cf87a527034e040bf4053a21e014a9fdc7612636051c9028cb710ea082c106820110662e2497c92190a02159c5c34b6596ca0bd45c253f98bea187a9fbcb7905ea2d729fac6d70e6a19e438353f3828e465c99886d706922e0e0b08b82a16701443554aa585ea2a925c1c031216642725b1cb6305ea2e0a9f8c62d0cc1446e106813f226a44540e9911aa7df11449e34dd98ce6376297dd00f25f6401a96ec7530ea24b729f6c3891b894fae77786791dd94fa633c9030a7cf3fec7f084b31cd137161058dc4a667051c9de531582c608341bd9332a4f34f8c6df4dc5827e0f8c6e24cd1885a10a42a34b7799a22dda3eec163262a1f7493c9310a7cb05c41b9908727c708a421686950b9d451e0f19146a6971d043a591ff8c3a1baa8e2c7dd23fe47149885135841a050489a9114a12f425c7fc4aab88ba11e2524d3e32695287e5558a490292287a9f1c25f27c53a567498e95094e3a6a9f1c2471f011b6e34586aa8daf1b6c39886d6a7c31cac35453c78a22151a968c5cf0a22421a90bd2d1242d3c1e9e38f06a7bf003412153dd87de4f5a9edc0f103f94f5e3b193d6a4f71d8c93d531f84260f8c98f53d98bce11f29ebc5971086210443888530daa1cd487b53a98a9a4ea42a353d5814a0a5a9e9cf7b05b63e7a8cdd177233646429e7c56103d6153a9e3c2b7279d4d869e39360a7a31c2c3d581aaa79f3e8414f8f44a79b0a7c7a053cb87d20e5c205435586aa0b8a5b9c0b916e54f263ec8358a78f0a7c15b8fa2a78b0f943f8535b852e0294088488f8eb247ec1f2888ea6370e2c98d527ba4f6165a7bed35b1ef94f0e3ac820d2783474c39a927e9efb3d0c1238f7ca6b7097c1298efa8e1f1d64387506ba0d64d6a8a0c76b041645048fd53bf8ec61b5439a8706a77b329c36a53b9817204fc9dc53bb827e0fb43ac93b98c9606bc3d5870ea04304fc81053b78ec6167a9dac01f003203c28c1d18302014ece89a859890f304fc1c8876310f24cc29d2c17106e54d0609f83f12302210c420879f0f4a05f4942c1d31a9140861f89020a37f46fc9424aef827e051c5774aab827e2aaa93cd2792661447688e859ea207015c91a910300ed4c964ed89e102c64d023e3c7c724ed4c560b1876123fe481c33f909f8f4221d49884051830a4c94028453f8a0214fa15cc2b305723912028d3a500a22e2c04593148307427c0c153b187d61fc29d2d3a503094ebe27193ad841a0d5a9d5c2e9136d4ea60b58520a74b4e94992d32505d14e9699289b6a733110c8ea53258116014243cc1d310f14bb60f58372a51f058c96c477980ee1e243bc4819827e20623eec20d0fb943163b3859e9c831d9c2cb4819840220640bf4051a71e16d42d9867500a2179c2ef84f708f92dce09f81ae948b291452182f514950d161a282eb05fe29421a2ca7305ce2962028c34500a20ad414f82b71d1a16d46a78fa296cf011c99245d189f2436a1abc7671c82167a028d38f030a022c028861b04f609fc1ab808b218a2e8c1ba93a50fe10d5e5c5805180a20bd45218051068a4e3c0c2808b0c3609fc1ba827b045a43142e8839b16ce082c3b4841b0fd61f643cf928f16e6058c1ab833d25114a3e99591cd89d24cea5b3c3cb25da1a745be45d180a20bd49c78185011643145b3808b0c3609ec13f839f06ea186c04585b50b661d241ae867501d613dc08a81191a9e078410a83c9154a0ffc9cc83e3203901460c2938f01160d1430d80510ba2091407991cd1c43388433c8e22a39b00c49474053a3aa114433a4051a71e0614045861b00a24ea402991cca75319ec33f8e24a39b06149c7808b218a2e22029c185271e022c30d827b04fe014c1ba876722f6058c5b7405386ea022c862861b0b6a16cc3a4835d171219d43b380eb09ee045408c8d4f03c208541e48aa916f20ffc09f83d7203a465a028c345271e0614045861b04fe0dd413d90c501e609142da85d10b661d24018822b0f7a1eec34187d300ee0c2c027805100a6104433a824301d613dc1ae811502322e246a781ff03c208542c283c915522de409f818b239a05fa6ddc20b027e0f8c6dd8180a74f04c40fe488f911e1fa2831d0631cd639842538e64a74b0f2c97692b6a7470f8c3f853a185ea2d9a9cfcb6705ea2e229cec5f3089d4e6e4398f82a733084c99083cb07a20f1c5ae53978062427402b90b282b7060c0ad86d4a72b2da41798b8aa72705c41b853918b6a16cc33a46d190e21b4268ccd190f6d209e31388270ca11e4601f87908c9f193c3dd482790be21943e587bf104e08aa9c7c2e9271d49de2f99276a71f26dc98e538d83c6169a9c5ceed067a3f329c4c13107654e1e10283eb08154e1682b8e8b096640ba3c8d17925d502fe01b80bf0f2208aa9c1cfd1067a3bc2997c18d239e47820c2c2e5030939b609f817a830b06149978e6ca6ff13745ca41cd961206be0d781cd03612c263ad87a70f5221c444290f70e1e1cd49bf41cf807608aa0c2d32f161106060c281cf03014e060e981aaa043460481081b0a6ff19e4369459d8eba16729bec001086d4dee2a59128a6f3066435753778392101a9bac269049e) (ReplayFast.packedGroup 6 0x4c3c61284df18314c3e27184e918212aee55d82f515f92ade57c82f5156d435e2ec90d6a5e708141f192f92356069a5bbc3e3079a2b2257fc5c116ed2af657f82f507c60f9455e4aff87c60f9457f4b738ea61d243a8874116e546f664c932b1871468e31a849aa33330cc9eb8c3a97d3326461a82f517d145a63a987511e4b027c04e81fc96e7180c12143018366036a05cc09901720d1217dc1e1237902e60c29169017215d404c830105ce0bec05c8c3916e630cc10687631e4a01446148147223e38846178bf50d561a2c8434b738ae645a205cc09906020b9c17d80b918723c9456b8c33027e0fb43b193fc817302e42b7916881730bec577809906020b9c3348c391e4a2b5c6148c1b07da02e45b989bd0f4e1e8c0ed879f0faa21c43e8818106961b5c038829f0c1209ec11682e2a2d3026418082e705f630ec61c8f2507de45a43548571278630ca8b4cc3b07de30e43ac8ad72772306a387d1fd0485192e4a6893b09ba24fa180c2fb234602645f591691572192c180857326a10c065e18397041608542cd87f110860f3c3cf8bb52332065431b83008c970bec5e98beb01322fb43258bc304160fa49e587e910a61c3a908c759227545a617d8beb013248445f6916917860f9c979856f26a14bce1cb87f0a2d30bec5f5809917be2f0c3b2839722d1484617d8beb01322f4c05c93ba8ba3078c2e8440b872e102a8d1c2e90131372e09f82010eb238823eec0eb01164ce23d5c6ed031a1eaa218c76327810c063a98751052e028407381fd022205748d142fba756503c04c8f2501320bac17f8bc1178a0c0417d8dcb177610c43ee4dcb81320bac17f9211156215d46e5443181320bac17f8bc5178208343b0830105f619a49938bb709d243141ab8843105621c49028bbd041a051c9d991970a52149c0ed843109fe440c6df91e308a22ee23eecbab0fba2eda908c09905fe0bac5e28bc10ec20fb409f93fc8fbb13a43ee4dcb8132372c3a093ab21c2026417582ff17822f1c79282eb05fe2edc27493dca41f138c5dc519d89d2271a8b4c3e7028246724beccd112f9447e0b286b507224cca653c22d073e09f25c3c6b502ca2da665386d891f3080447c4b65840245a2487d211241d1f7610693b7108621c43b387dc832744d40e98192921b0834484d3b7108621c490241938282447a0a2c6b7261d04f63ae8b648277205c3f64099813204ec487890b170e01440c9818526960dd434c869f25e637643a090e117462e645c5937f2655026609d8a4b173a064c09d8b8b041606141228b690e8219a4870808b17461dac09e8b7502c60dfc89a8099155e2e6410a9344827b2e1c0c2839b030a4d2c5c3409981e62434484937f0b0a167c998917b107e04f40a28098a62704a491e52f9840a0f8c20d52f184ba380294fc38b27452e1e5c3813b14952e1e5c3813b174d2e1e1c88b87253e04ec5c592b70ae62ea296cc5bf0b8a19d295bc20b0eca213c1f281d50fd243de39a885321ed4a7e98d813b17162abc3b291ef827e0f8c8cec201233a106a8e6c20b07c6371420d81d30fda1ea4871440b8282082c1f5840b233b1fac3f6879f0f524e023d5c1ab0f5643da710c1630d6e4ef25c3c13b149604ec5c38ba69b1f078c2a54b8782762e8c6c78b872636467471051c5a25a11f28cec13b00a215d43f883cb256e06548f74e2182762e2a6c7d31b0276363c5c54aa787c60f345534d8fa7462aba5c3c13b17464c6c09d8b869a930dbc1b6816d047d2e1e5c58ba911ff0f949e148fd83e6046247cc13f194d17460f981168a231d243a583230ba20dca0eac3971b1e47ea0bec20d276e445c0be4193827626fc09d939482fb1d8c8e241438a22152a09dd3350e824eac870817d03aa15d40c2819302760dd49a5413b80a2501c989939f041a47343b3859f10961fbc8fd88fd11f223fc47d8b5f03aa4e7c1068185239a1d9c2cf883f0b0a09140c993ab01e60144334808b0c3a4d2c1cd8e210d3250240b193310276050c04c8dd917010266208881101ca45b4601878100ae02643bc4b778b8e19d20ead29f03a92dae30e827e83ab2d8c0a3939f041a06148e687670b3e210c3cf819316d605fa0bed39f16ee064c34f92f9027e08343b393ab0cd21d2c989840707e244ec9fe8843107e21041ba838906f61e7c3e887a516be50246a481d5031a062c5c393f7250605f414081e3233a0b8a5bbd2f9273e2d8c5bb929f86ea06149a5819282fb08343a48d49035e074c0c380b102fa0f1c038863726b5446e0c583d721c542ce0aa8ec896ef1d9c0c28193226a2dae0b1940907364d2a5b2c20d028e4a7a2e8c1eb0791064e9d5874116ee16fc2e286750ba22dac98d81928d5f19149df419396d64e7ca059409041a061485991cd276e210c43893ab042a1d845bb85bf0b8a19d407585cd0b961d4c3a5920516ca05c4954819303221abc08c84c50a9942ce5b5931b16d6502ca0492f90ec24eac5bb85bf0b8a19d4075933b16c6446c9fd83cb07ae2d949fb845109ee0c8c97884d28fb704fc189817f0fb64b625bbcb6b21662ddca04940b273e4eaca07c74121c150360a093bca81747349a7509f841a058c3b0934f027e19fc84f817ea8132d6c17a8b6ea80f18b432f488d80e22232859d407216615d402886a6a80f2dac99d90b2a80b0894114836ca807)))) (q (q (q (ReplayFast.packedGroup 6 0x41c61f19354939f273c17a89ec96cf274c4f84ab78e964fbc6ec490d8a9a48040f990cb09a514468149053156e508a0bac1750a22243400d9259043605d413882750bea02e423a84510cea4b6431b82d1073e05c4a0c916901e114462308510957740a48298ab7894e4112486c17508ca14468ea839e82eb09d4138861b06ea006c05c905f284e0b44288840301720b441e5801b04361d043a987510e924b6c3048245053a05d42358461009203540479169013a028c0ae84d30cea188448689fb261e323c9aa87f126e61ad407f8a0a921b3e7c9e98f7b20760a24838927682eb006ca14925901720b4482f821b0c361d043a987510e924b6c122829d02ea11d422e8dd90996133ca0a8b6728222aec486941d01fe19ec9bf89ef23de26a2486d3d70d3650920bac01b01720b441e5821b0162091414e84db09fa13242608b67282a504455d817522b64ee455b890d15a55096577830914d5144605c861b0036417ca13839f043609c43a087530ea21d2496d851128564964a1480d51bb20124a12542b8e9245a40ce835f079150a6009802101a9509e1cf87410ea61d443a492db0e96089c31b80a1277e173c191938103d64a4aa12c45d09fa11d29d9ce1927663fc2a11d02920a63d042ec8790a843100c288839ea83f4b3c7645259801a4962a0ece2301fe2fa29e7c7490e964f3a511ca250702288aa0dc759186d006e045801aa8331d4c3a8874b06e60ece0fe940b07651f1602e87c4a82f04fc7605013873e404aa05c7530ea204b49d353dd851a02ba9bcc19d26f14f662b786aaa797086407584f9022d4e8e3b4841aa38b02a49df51bd807e00ec769501396e609e222ac5c30b9219d2037c7650835006e00d862d264e19d4809801b022a02e48ba862d237a10a422a806f04f608949ec865d1bb21a6c8e2406f822a031c47e91750e9601bc13b822516e6220496a406f8c361d2c138839f00de4a4a8dec0eb022a18b4269847b0c36197423a925b0ad21102809c01b0c5a13dc993867497ab12a48024affa02a19e4809432585ea2f52037c6730ce203ac8de806f15fe0c92712d38106ba09ea56cc4a91dad2aee56c813f157538768d393a3277d386e70d867f0cf2387270dce1b0cf638929e0c4a10f214e6e346832c957b2af49e54aff88562bfc9cac0eb09a52dde5bb8c0707ae2b5a4dec9bd03a64d4a9bfc7630eca30ca55bc7f1156d4dee26f8ae8a6ab1d949aa520981d201ba00dc0b9003648249bd806d16e6089421487490e9609fc1b1835d26fe04548ba847d05f6033c063916527020b441e484030bd2110434d8dd9281e44a29c0c749058e0f149df537f80da08942fe84290ea61d443a584f70cea44a431b854b05a60414086813322c94dee13d9209803610a405c874b0c36119408a88fd24120894138806d16e645941b791bd026a4dea904c0b90036119413b811511fa186c2fe84290e964a4c1cf8229237a4b6433a863705a24824a05845ca413006419783f9259146f62fe84290ce211541924be99e9640c42ee939a823b17b4909401b803611ec27b939125b211e421384db0e82438405c87530e921d4413d827f044a180c1ba85cf0c6e0b4416983cb0162033c082810d16ce0e7c1b1835d03fa061c5f4811d272a46f4619411da67a4fac19e93c08037006c23a84270172045406388fd22ea186c3a090e10e9604741ba827714ca0894969934506de45946ec812927ba4c3c1c5937e823b03cc12280b9053a04741388f1b1ff63fa470585db216b015c7d1c0312169047605c829d01e6006c9eb8475084e1d2c47e854d022a033c30d87410ea61d443a492db21c2091413b9293073e08a49c09165064a047431b86710c6a0b4498783cb1f4631f43f8876514ae323499c8af89f4719ec17a8e231e96410c7c18fa3209a00c410e842100ae49dc04d9208a7bb3d041a08ee4a6af1d949ab53d79c32414c7a08ff10bb621cc1388f7a80371d043a987510e924b6c27b86750c6e172457f80b90e960b4c06680c7020a04349ee837514ca006c9eb53dd81720a74122846b0e821d4c3a8874925b613dc06e86750c6e0b4c08681050b922bfc9ee9412a8233b4c7708eef28223a5aa0acdf71c2e388ca088e14a8273c6c7f68ffb1fc250462ed935aa81f144c2a5540ba2ca04d42a55329a65219fc33d9056a737388c9cd8f4aa813084c103820d14494fee20182d0a7ef3e0c16d8fa2a7174e2c7a453dd818e03343a987510e9609c49ee839ea52709c494953d7a0da4f5c1b753dda70241b41b993d7a74e45929e5cc3b07e22b5a9e0cfcd0cf23f3a9dfc63705354eee2568790a7732adc56a53b382f23b929d5c215019e04429d1c01f065d4e7e3b393fca72b30cc1068a72a647078c991538181d205b4037537f87122b669bf8a948037006c00b800d046e41b40374abb95762b629bfca7505ea296a9a9c2011032069c0b287a5185e1fa43b292f897d34cac5f48a57156e1d9409f92f2a37b46f49a9887915ad4da653f82f514a5295e5488a7105ea295a9adc4a70f214d169698880a42b334490a48c5918a255c1c888b4864b08a42e7832522c92b2e1e683e307ca2b2a47ec1e311f93dc62f78f709457082c102821314554cee538820115a94ce60b28dc4921b1d8c4865335844e0b4a8d5c3e325f246ac0d853278bea17fc13d530fa6d2) (ReplayFast.packedGroup 6 0xf8c3d4932c985f08343b193b710961fbc9f789a510f22682034c7530ea20e7c83681fd01e201a484c8478956f051c29344558ed64c7a1d9c01b13a505d600d89d302ea06fe1c8878a82eb115400d89d320be186c0ba80b90f1606fc1d982cd0c5a19742b98a0328524b544e593ad027e3af474883390d1a3ac24e5c30905e62ae41f1813f1d790ece05c801b02ea274c22a81bf20be186c122874b0766501496989cb01a2032410b934520da00a46ec836f01e2502a4e5c78b0412274c30480b914062adc9d6813f139628548ea846908ca379255bc20901620a7418482f30eca2ae41f192f9027e4bcc75e87eb1d8a074c0c582c70f3e3a9c748817b0c4e0a1c2ed803121b90ece9f1878b13a602c41d993ad027e3b04501cd0b215d272e0b2817f0f4221d436b43b384120c241798765175e2ae435b8163027e4bcc999818d17be158c5f241bf8f16417c30d85f50c12273c8418a15037e18b433a92930cd208243208c2f210628543b189cb04122fa45fa8ab70d6e058c9998c28837f18243c589cf2106285430d85f50e96280c9698171211a49e433a92d90c6e0b441d981bf04350ece3a9875122d203c41d94a0393964d4c9a7931093970c241798baf17a613ac9a744558036267422a49a5a5f2267e17a899e88ab006c4e9861b0bea18243c584551406269431686750cba15cc4e5907188a247524d2ca0308aa006c3c5861b02ea17d430480b9053a09144d292a123aa118422880dd282526964e989d90d6a05944d289ef27fe27124d2c6b504160754838911f113615cc9ec869b1349280e0ba845500361e2c4e980b9053a091450189cea527423493cc67108a249e222ac01b13a61e2c94989cf0c1211544f789d7138a1adc0b193ff91f24f8e2b9909f8ae21aa222ac01b13a64a4c4e7860908aa058c35b89d903aa226c2b9909f27c54a4e4ec86090cd24ffc10689ef13ae4d3c33d9292a7ff083422a8145108644ea4f8c1350a4126764ce89f1072226524cec389071626729ebcc170a023052988d31117e9379675f80ff1bc94eb656b939d85ee2ac25e3cc3b05ee2f1a9a9c4ef09d6306a67cc05d2739280e3048f1b19f24a848ea846108ca11447f08ff113ea280c2ee84dd0f21276e4eb845588aa276a988c2f717554a8e3ae91e2a5270d5c951890c93f727ec98a49d98eca1d844f749d591520bd444f49c185e62eba22ac2f5138106c617a89a114d627cc10083f1161206c20bac1750bea02e43a0845513b2453222ac455003602e40ba89d3019203441ba8609053a09144e787630422275450a86b50db221d4423859f233b13ac2778bd314370bcc60d49d58bea1d2c50d8be9242a118423284510cea037498789d497d3254417b8912943717d43a5830905e624745e9921509d6118423284510cea03744eac62d0a21115600d84550f1524368ce89d09137275417a8a1a88ab006c3a080b902ea274c06480d104e209d42fa829d08aa27bc4f1861b1136273c2b98571229a27cc22084f50c8a19d43168be89137227c13a83750c1219a43a584e919f24eb44f48641242a11949eb445580361d0405c817513a6417c06480d104ea0dd42fa86090ea61d443a5889b229a273c30d8cf92542243433a84550c6e18b490a866705a211642a581bf005203c4099490d8e9619c4228890d088211d244dc0b913a6032406885f50c12136c232889b139e276627a81c90cea18dc31682d09137082c3b2874b19f24edc421887111364754950489ba622276444d921482eb05d42ef862d10331c9c32e417580361e2c0ba801b13a6417c1388375016202e43a5839f27fe0bdc1798ad7027e186ca1382d1079650541fc8c07031620649a9815d210e40b494953ff82ea006c4e9905f06ea02c405c861b284e0b449ff8bc328222ae29ffc3cb073e09c41ba80b90e960c24558941507f22ecc0c5881902ba059494993ff14295056a1086a682eb006c0ba878aa0e3081483853e3938a267c4e082050d6e41c20bac01b13a6417c0ba827106ea02c405c829d0c36509c9e993f727c627bc4d494118eca2faa9f1c0b106ea4f4c13a85f5048a0bd433d89a127ae04fc23584f51a1603748579410a7a727144e8899f0ed22fae09f8dc503a64bca4e5c9cb17d61ad40b2909f91f227bc4d487651b8923e617a8761134223e436c49cb938a27444cf89cb0ed24ce25f1c9d1133e427c4e0417582ea006c05c89d317c6273a9dcca1525432fac4e54be386ea2f8c3c54b6785ea278a4e7cb67139d2f8e82f85f50c5a19d42ef86410c1219a43a5820d0ec62f8c8418a1508a215340ae8c2f25420bcc56b8951226a2adc61452a1923a2ae455b913517bd30be2778356942b285417b82f3185d420e3b1820d21061ad407f92a097c708342fa862d0cea0b2c2ef86090e9219a43a58be319f22fac228854d23aa151c0f593e307924ee44f789db1352278435b83d126a94ee6320835725470bd487fc4e913c533e63b1820d0d6a4a8a5f1c64113a246741ab4b6796ce0c249e94a15977a0c245f149cf939e28525f5c9e905ea28325b3cc3305e62f9a4e9cb6713a630e41798bea93a7274c87f4b6796ce28624c8ca9514b60bdc4ce417582ea006c3c5407999f201e23c5d3b90f16265417a8990a7df27bc97c89a8a7a70bdc5e049d98db24c4435a89d8a77329cc4cd82f314b1)) (q (ReplayFast.packedGroup 6 0x273c0c9805313cd1e764e989d905ea1e742b791cd13911e7617a89cf121a4caa23bc3b30f1604fc4ce81b113a627643a583e30f3a15bc4f3911f254205c42b287db102621bc36b867f20b211da3edc9e71052149c27f90868f3b0ecc1f1813f0362274c4ec8669139e014c4f39133222a44d488f88431082076c0e992a1105621c43d291ad0a4e1b5c01684ff0cfe440c6df91e308a22792029c3b3036227642b49115108620fc3cf881102fe05949508de508ee19c4029478180361e2c0d889d313b205140be899d0f0227bc4d48abd081604fc50387ab196e284c8e492a08f0306c44ec83b3027e0fc458481ab03a605fc9de90f70f390ece4cf89a0875f1f7c1d7435b9386277a0eac6450e1905160a283cb003602e44e9878b138207541ad83f90412058c1c288f9275a04fc0bf879b0fae4a3c18992bc86b7075400d878b13a627040a283cb04121e0447c8bc683ab006c3c589c113a605141e580b903aa0fe40d88163070a23e44d087db13bd07564e089d902fa1adc1c281d51b9626820a2c01b0766274c3c589c1073e05141ad878b070a15bc0aa89cb13790d6e03483b30036274c3c589c1073e05141ad8bed0f031d6435b838503aa372c9d6435b8412058c35b838506121d8417b93ad26662fbc1ad856f178d0d6e1c283f11cbe02d45db4145803627040b189d3070a103c3a489d9036205149f789ef135227443f587e707c61f641ad8d63251e4c9416f87810622061c1e241458036274c4e081b1070a1adc0b189d9266605143f589a51342279c6e5856f02f923e635b838526aa182447c499193c6279a47cc163070a4dcc1ad8071194d0ece532801b139e006c3c583b311f2006c4e0919d269d23e600d89cf0036264c4c887630f1627045f186b702c64d3c0a287eb27de19fc47c49918036264450c8a1713ba26ac3b389fa938327044ed4adb87ae0f6456d515b8eca506a87fc04101a937161f887aa96cf04fc8d549c782ca456a270c4e118ed04065b389c680d301a400d8101139e15cc080801b00d205d684f89ce8203006c03489d3020237143c580b11d4e4eb409f81751a1642bc1c889cf21fe404a5f4d32717d143fe10480b10ade15946148c31031a46b43d3882b0a4e13fc84391129d4f0e443b28ea6a0270e7c7604175803605d403489d30202342c85792590f1637144e78309275a404c09f876104121d2c2b78bef223e28540b893eb0c5a443c82c86749b8b02e400d817513a6342c857878b133a276405893d31b8a27bc4d0813f21fe0b349f550ff8172006c0ba89d30202267405889d90f164f4c6e28d0b215e1e2c4d0813f133a3b0487f80d5008209ec7d7941ea1ff04fc050809f2436277c86ec3d71d91404e0ba90129c3b2fbc0e6ce1d185106c610582011341040600d89d30362073408049bda82e4eb20e6c0b10f1607345f68759157a0e441048ea7275a04fc3d589bd18623ac68e486a8839b0e441848bc7275a04fc0e64bed978e0bcc5f6410182ea0e7c0804e1d85e62f7a617cc2f13cd06c600d89d3016226740be878b13b24f4c6e289ef134206c4100813f07e21eac65b89eb254247246e589da839b0fc40e64dc5991e3712617ca0713c70bd44e4489b8c5a1972357c2130b3d132610983e5264111de4e289e513c646444f5417d913627ca034c3b302ea006c05c874b0f16417c106806924fa11dc1c884c901a203248ce93b702fa210c42089c110e2214c969934520da00a41b8836f047238741908e250d5e0ff461746afa33a16545e386af23323a461ec8c069c4b0c241799321079a2ed2264c3910ec602c4758447782ea01a493e801b20be1e2c1d980b90e9611dc06880c9133a23fc1fe84c925a64d14836837106de08e470e8c2f85a22fa631688a98cb6173a3cbd321079a270c4f044c982ea040223bc01b0f1608341d9876301622674617410184fe09e40318b7280d30ecc00d878b041a02e474888a9233a4edc4228797016205d482f8375073e43747128bc301c20404038884310e203440648be920da1d8c3a98751249e06e40e0920500d207f450a8451099211da712c0b91d2205d41d9801b0f160834454919d276e210c438884110a621143cb839f20be437471280d101922fa483682f70e4e02e406480d106ea05d400d87530ea2493c0dc81c10aea071436b806903fa2eec33c84c9028e3ba2712d19d01920dd42ca80b10e922f1c3578bc3233203841e583d90202301c03881951c4a47da357c2f70d5e2eda86ec0c901a20dd43a4830905e64c8448e83cb079a2ed40ca91f7078a389404191a6915302e474880c901a20dd400d878b041a0ecc82f8175073e23fc45489ef138a227c4f18de520da4edc421883f10e2204439387530ea215b40dc81c10aea07144f586d703fa279c8c88679028e27942648ee891530dd447f905f1152420e1e687f091530ff406480d10ea61d243a890dd1152420c4f050dd87fa032406887530e921d4417a89c3112e420e0ca91f7270238948d381c1213123fe106876311fe27bc4f989e32422191493f88410e6a3af6429870691ff23fc44d4e9186ea0ecc00d878b0ec602c47488eb19d4e4eb49a98879841a21e2753c30905e62fac55c49c1a6220c244e04e91803602c41d983750f1608343b18c2fa7a630bc6e28de5a1fe27ba6e2c2f527de26a43f6813f1b8a) (ReplayFast.packedGroup 6 0x23fe2ee88fe95931d8c8ad41b1841206c20a1c6c302852b063b0937e957b0e149474a318d864f1a337c66f22d928be2ed8cec94571dc48704a238d964e4a4fdc60526c51ec631a930487f70fec8f943998b161ec21cac30505ea2c42160ce7f058212b425884a31ce909b6136839513f630721cac395073229a250cca19144612b42588e609447399c2598fde94333fd47f284af1cd5285e8488432942b128c7ee4a1389523f82503c10b08e527ee1c98a8089df0abc27749f1a49e0b62158cb911726138c5ca42af855e0ac2162c635092d0b0616084a5095e409a160ce7d09423a0a157c2c5055e0b0471c42b1856238f41558e5285630b0c15841a181520eec09881a093cf3a1482284a9205117d62fa867493c740647af824d1e4d27762ef866093b70bb45e949cd80864b72474c06311d1267e9b2899f09d24b124e5c2ed060a2f7a4e4c2ed17b126f67fc82531eb51f563ea82ed060a2f9a3e2c7c5166d26ae51e8a3505ea28c24d4cb2116160bd459247d18fa22ce24d2c5ff0ce90ac615882c51e05267e5a084e3167d264625884a31d01254e26f8c78929f17f499f490d87ea2e2a484ce711e4e0aa47c6425985b60962450cb1516660bd45a5426d946e2d141cb8b2e84af09b44508df91bde095c6f848a19142098c1248e0291432284706426da6e209b412a82611dfd23fe2ec85d51e9923e62eb85db0bba40ca478c4a11ef123a62ff823e91c33d142538f38914309346fe425984b24a72409c0111b6d1f8e3f18e131be609346ff47e38fc63ca412c8ef48fc7092c1328f608fb70bc452847d598660bc45e047d1965a0f4455047c596a60bd458c47ab8f561f144aa82f112291f1618282ed123d1eae47888e105ea23a23cece0b1e36092c7ad47979d2e05e478d40dd899603723c0c69513e11d4601d8de88de318dc33a45579456155a359d1dd180512161c28e2086b712141ad4557a8124cea277ce731f1e0aa479543f587ea2abc1e78ac8890b0e5c51144838026008406d44778bba1e42218c20123590fd61f383d116f5044e0f181f302250ece214842708e90d6e560837f145d0d562f987c4869347d463e4347a722226a171c4a91fd50a063b1890883b73b0478d833d1f51073631a84c1092d06063a987510c6e0a6c8e280a503f905d65f68309178d05861d989a882bf29ac760414587c63b22080cd27268501ce73380f91c1101a611382ce80a7355c169401b80d2006c05c805313a61e2c0808175028a082482f82450e961d8c8ce93b7108620fc4158871106a0e449a789c10aea060471281cd12a6253c60d8c29028e49ec36b9331232e1cd4359852903a6057c0b080730baa182c2b6885518621dd42428556839b0e44104919d1c4a4edc41f8835108620ac3b182f717de2ecc5db8147223e4cc450a852702ba13fc2b6854f177e11448bb8bb883030ff48ce85750e0a068c14e8749074e06548fb83c5044e0c441918181039a0e443b18147232e01c45f482d883030e4410493b7108621c43ea876306122fbc0a386d7068e0d248cb83f50fc642720bac053213e006c3c581010412274c4e7817517da4c340c0843103270f947484181803602e4029878b0202273c4e9806902ea2fb498683f70ec6082489d8843108221c442993430e6a1c1c32082d882eb1d8c104830909de2f1c9db8843108221c4429839127ea4d0a080c053003605d408081458ae6273a080c05302ea006c4ce878b020227bc0a2908313c1051605c89d107fa274c4ec829d0e9219a40ca91f7078a0a04188820d0aea44ec5038843107e051c3cf87d510e21f4436b8181069205fc2eb81db10e60b8a080c01b0202006c05c805313a626740ba878106b61e2c4ec820d053a091433484e90f2e2714450820d09d24edc41f88350fa2210c438882b0aea15b423b8991028a051c294927b031e1bc436b9331032617542ab81db02c20ea424183548f031e2c4ec83fd053a09143a48195078a040418884e908ef08349db884310e21f542ba93f313210d2e2f2889a82eb014c00d89d3133a0d2c0ba4145828a27aa1a5c8ff0f15051617a89cc80a701a400d878b00a60d2c3c0814502aa4eb409f847718350516029801b028a1e2c3c0834b13a615bc9d6813f0722273c9bf879d0ad230c23cec209031a445442188410f3e1e940c080f903511e061a5801b0f16274c02983910eca0bcc55c8dbb01f23a9a1a5c01b0f16014c034814506124eb409f834b0ade055417b8309176e11de05a8e30869704fc4e987610722273c277919701f221e20a2c01b0f16014c10489d3028a0e441a58bed157a1d6423b93ad027e1eac65b8c311d62285223bc759072208241798ab9027e4ce420587ab142a2f7c8e48be486971e2c4e9839104120c243b082f7178e4eb41f8813f196e1eac50a8eb1177d014e00d878b13a627643c0899d00a627bc4d4834b239a281a1a5c01b13a627bc2b7929f139d014e00d80b9028a1e044ce878b0362274c14e8245076604fc23b805306b6062c3ce87db13ce064c3d390e283271e7c3ea887102fe06040c9834a8fb7006c0a2878b0f0226741d9813f048a11dc2b7939f139d1e7600d81450f02091423b805306b60ecc3c5813f133a274c4ec89a50fda1ea4890419397061b5a029c3b30f1604fc4ce80b907f21e74029856f2165014e1d989d313b2))) (q (q (ReplayFast.packedGroup 6 0x1cfc26d848988a239f426b445b89b6221422d868b0912114473f445b910a136c22d85e90bc246ba244c4db11162824442445b89b622144458543140a12242c1858508b625d4287881c8a8710b421584291cd5116e6ec845b1a4e1bec2e7849109aa07e42a187549117221450284890b0e161426d8a291905221650285890b0a122463f8587190a15ac5798c530ad2324439b873309b6323432284ed0e0e282c44287a911162d3c2c48585060a30b2445c1d903a216242c2808b185a0fac4454a05951a28142b18e82940b2a3424485891896320427690e114092a3626d85a703c607948a44a298a5a2072504c5591039122e2c3858918560e5c5454489891628a424485870b1228242b28c2a9413122c51484890b0e16242b28c51190e13b41828a09169a08643ee4a7b896212bc6d046718ce2375a514ca290917122c36785230d5129b63228dd6945316242c284890b0e32142918c530ada2bcc393814902aa283e68284b1095a332c9278cf29183067c38183c48917230424485890b0a122c54649979b9a14946d0448b8912230456885870b0a1624642899715e6122c2b68c908917162446085850912122c1f28c2c89171c142c488c10b0a12245688147132e2bcc291848b0d5a283c44d8c53191a1914514448b8b1216142f285e1191a122c514cd05038e3602507c583187632740e38ca0932f16242c28c2d0282068c2c4858512f225ec2c38c850a461cdc2c181d903a21ccc40f8c910dee36dc0aa8389193a33bc36f8754918312242c381d10e66162426d914d21b623045458c2b15e2282462880b512c30e245b348c189121cdc0ec87330b12159450788c114f628a4536899707d6472c90f48c189121cdc0ec81d10e66162440f8bc715a5207e1f8881a899f0fac40d448989b612240f281f3099e207c2d385870b0a325c453c6bf20b1207e24481f30a46136c3678451103e461482c455f88e648b423d454f895e3392267c489099e153c2af84db0a863d3240fc5e90bc211ca2afc4cf09b612242a78e910a871d1c2a18ea68a9f07e40f9858309b61d54228854f0abe1342267c48903e61d2c267854c9037472c8a544cb895a207a244c4db0912132c40d868b103b1144748481b8e96148c22893a88997136c265480d8856179440d448989b61224265c45109ad122e33b8dd08913136c24585e90bc2122426584728ce312b433b8d9c8917136c460868b0e9633443388673114e173a244c5e90bc224a42448d95091637f46da8d1b0cee207a245d0770fe6203440e848b25d634a2244c9290bc217946dc8ddb091234b2494c5e50bd223b65f28db909423682460c74b1d22152c2658db2914f19c4339874b0a46136c009822527ca258422088a721b645342d385652852078c44d854d09960b02453c2250ce6161426d8981123624a4276845108e6229c23a88c1011643444768383045e34ba4b0c58509b6315c0f185a712c1315e3a5905897cb128c2568d888b871d0439f8be488b716fc2e1845b1a4d283e2c48a0f18ae13b464a4f4d8ab2134203ac5890b0a162c636910f0c2a044c5428b47140201d46614f39968e187463c4eff870a2da224ac50f146248042a487470d8e07ac33385cf092a1582693cdd909a2135c24881f31a4e173a6d9c1eb03e636cc2b04eb1a2aa152a701ce031b293a9e0f684cd0ac13a462a4854703e61d2c26b4e838b12161c7414d8f968a1afc6c74e8389b63a0c61585890b0e321c2c58c6b0b4a31442768a09060a1f745a64e838b12161c61590db14120c246434e7f89a2134c3a58e7d83e6153a739c19f22d539ae9e784d08df71bec37f85ce864b0c946314b698e7207440ee873316d1397e07584d69c7b1ce40e881dd0e66420271cc0eb21e938962fb86c30b9d388602480a301a9000e2c585870005206e31885ce891f162c2c3809b0c56123a278c4b119b912262c585870b0a19fc278881b104241dc42d84890b5e3292245c58b0b0a12b433b84f08007200c83a880f0fe6122c00184369c3b04249544e13814600a2706c0a10051380e2568dd69bff49946f94dfd8b16161c3128488888f162c2c484469bf300f429284350ff31fe46f9c5870b1204842844defa0ea48d26e5c0570891207e2c58585103d36ee0e2910c8c93202483a87bf10aa42743248a5e9977179465d90e49b6f1a5c34e8dd89ae7105436087549adf02b49374d6b802235aa6b1d05d0485349e363854c99db0ee48f44cab8d220caa653c2c701b1207e97584f1103e1fda61dc6890d0e1d52617c6f907912fbe86587010c7a0f1a5f6c75d0dde43c42cb45938b261db437586970d3a17ec6ec8c6097d335cc6b781fc97cf1af435d85ce915319644544b838d962e0a5f2c45120b207cc26b478fa4ba1e3c85849b388a211ea03ec72d261101ee35f854c800301f4000807a935b26b458d89b305e62ce24d8ce1d185d26b64d8830905ea26b24d8cb0f05ee26c25f1c24704b63d7228dc68b0a352f1e1f2875f252247ea5c9c639092d2e46317865e970705c48ea908713f64db228ec51d1ba52d163b885a6967f177c2de862f174a187a599c25d145d2cae02b86790ba609ac2f68caa95332a6455082f515392c962f3865c963b2a7459e83df16552c663b3875d18751f56178920e8f8b1f543e24b15963a0bd459d4b11825a467a4d2c6371349) (ReplayFast.packedGroup 6 0x31cc1c0845b0b16161c6208cbd06b623b21c0cc230ae214b48438ae707021b4a1adc45b092e412431883d283eb116c2c585870e4e3104476904907a5077610b8ae7043227fc1f58489016a31020adc15b03ea01d42b2845b0e6e162c0ec81d10e66158c24585e50b6a116c4948e8907a5056e0fa85e109b6116c2c580750ace11f40388acf0b122b9439c81d103ba1ccc5138495210e363c1ad815b15d9125603a856708b6162c0fa855912522b720fac4db00ea159c22d858b0b1207d42df814303c612548878ae4892b443c03a856508b61cdc2c581d903a21ccc2c48495184107d603a85670aca116c39b858b03b20744399858903ea133c6108ae5092b158c24a44cf80ea158c267449598de125463344cf8d0e1a2c34485c509b601d42b2845b0e6e162c0ec81d10e66363c2a581eb0ac2159c7448cbd07a60e162458adc83eb136c03a856508b61cdc2c581d903a21ccc2c48143042e07d41c2896b12e6235445d893d0a1e133c4b4438589b6162439981d103b2162c39b845b00ea07d421685650df6173c2b184db0b121ccc0e881d90b161cdc22d807503ea050c0f385830d4a1dc42ac8385091623b431687550d7e319c6108c6f092b133c541448b9822312453c84cf18790e1603a82170432116c2c589a315ba13b457541f58286085c2b285630d4a363c0a9cc67184231bc54184cf15c9050e2d38b450e3a158c352407588b6162c2c4858518da122c03a8ae902a6115c0a181f5150a0c462c5858518d22ba40a084f10dce18745a38155071a33ba0fac6090b16161c2c28c710b1231b40ec81d10e66143c8438bfd150a07d434d869918f631e409f83f11936474443a41f58b0a162c4b6896f0b9e1624636858718e2143c8438bfd0c121bec39b873303ea0e1463c8c9b10da21bc3eb8853157a0c4424a819f0626303a24ac96f12da1bec2b0910b0ad20f2463d8c0f07be1c2a1c2c50f0b061afc37387ad193e07ac84286350ac1050e245845b0b16161c2c28c7112de25b42c48c6d02a6115c37d807515d2050c35f84950a1e1a643d681eb150a04fc2b0880d0a720e1224ac5850b16116c0a1807515d21cdc0ec81d10e6631a424a869718f6207c54244958b16161422d8c690b1231b40a186bf02a6115c03a8ae9091625bc4b6858718e21cdc2c181d903a21ccc2e78a850282055464e8d03092a31ec630862d18ee19dc682449590360f2c1f983df172e303c1479282870b283c62141438b1216142c5845b18da122c0a1838503d6125435544f18b1616146348c790b1231b439c81d103ba1ccca06837503ea2ff485b908c892b1a2c343854a870b122c22d858b0b0e1614638896f12da1624636815308ae1bec24a8561070a003c0a191b1093512560a1848b0db50e162458143088201d42c0872707090f4e278854f1b410e162c5858508b6310c3388c768287116c2c58585150a16242c2858b08b631b42c38c71070a050c24585690d4d0e162c2858b08b61624636858718e2143c8438bfd03ea122c4b7896d02a6115c37d845900ea2ba439b81d103ba1ccc26d81eb02d6158429a856908fa310c63d8071032e13c438388830f3e39b20cbc0411c25054e22d80750916136c0cb858b0b0a161c638858918da25b44b7838518d247545fe8ae90e7207440ee8733150a054c0fa940d18f10e1621f849482a716142c5858918da47545fe8a8503ea2ba42c38c710d7e01ec900816b18d205040a98cef0dce157a0a9c04b02a507d61bf8c24832f122c22d858b0b0e1614638896f12da01d457484db08e6065c37d847500e2162463691d517fa1824542838503ea1afc71e8c7883eb162c2c28a850c122ba42c48c6d0b0e31c42c1854d2402078c0f981f518d205045b48c790dce42144e68cee870b0e141c18f38832f162c2c2858918da47545fe86090b0e31c4363861324022a1463c8c6902823bfa03ac0750b7e150a03ac88500ea162c2c2845b0b0e31c4621856d18f6065c245896f12da162463687370e661bec2e7868b2492421c744907d17fa2a1427890e90e0e303c44387ef184a0744399837f07a6106a442c58508b6162c2c38c710ada15ac24588778b8a1ab22a1c58b0b0a116c2c38c710ada122c2b586ac89e312c42568cd680eb122c22d858b0b0e1614638856b08820114007924f188625bc4b684db00ea1bec26592711a564922265c4f11bad01d62c585850b1231b422b80750abd122e24585e10bca17a42da845b0b16161474484cb188617942f48a7a899733946708ccf19ae19dc265448b88b6162c2c28929188512268e7870a88b7116c24588850b1221dc2c2897912f6150c244845b0e82136c6298c8d09da282c0758a66910b21dc2c485850bca17a47018c5290ef150c2b188848da70fac369454388b6161c2c4858509b6150c2e18c848a873a0c22d848b89b6170a1c0c48b072e0e04530448b94de0e145f9448988b612243b787711116150c24546d38e1645f4037448b8b12161c6438c891856322c39c87331516122c4ba86090da621dc3f791fa92eb19fc6e844898b0a222c2c384db08b61cfc3a0868b0b121224642488b88b617142c2888b0ac614e429a856b12ea2b7c53e813f19f925d638e844d1c05222e22d871d0a8622142c48585191a32442db85c518a61974536488588b6207638e87710d51150e22d868b0e82)) (q (ReplayFast.packedGroup 6 0x3f3246ace05096211b47e248bb8d1622de2ac8520875f456444586410f460ebc168488b83160f7c0d648778b6a21da442c265272d209e41389b506122cf2413c305060e27ca155c2ab0bb6091c16d867b104d217e42f8cdb110a35ec0e488b6910714d49f0485f9106375469082c3006e222c0058413048e28bc3db87bd0f961e4c42f8d451aae48ec6d748b98a760552445c8851af6104c0d1888a916f104c4428d7b11171cac2014885910a33ec19d92671ab1221e5658adb158522166908413082a475c699488391061ca469092671ab2104c19e8403038e33ea441cd2124ce356419c8d7a90df177c32e486d8ab2441a42fc2db25bd16462c89192907716dc32e48298bca198240fc535103717a422047d78fae2a4453e84df15091f5e94a8a868a5344ec294882910810eb639a83ac83ab1d6c0ea47cd80aa175467147ad8b6616fc356473d8d821baa39cc7811b7d1c1e49d893900511b4e45c88b7005119f61c58389150119c633884af09664152338d033096240aa332c74b11d20dc232ac6310939191e534837b17e118a62e485bb0cc90b8e1718e611cce128473242e385c63f7c2528fdc85c712bc17142a79c920a9c72c4395872a2cbc5db82f118350e561ca89db168516ae5bf92211729160e14393348a9f071c16c44238ae215cc10b8b450d5110262ee85d71fc50f4e25784b31e890c2e2ef830b0cb90e667f08ff70a4a3b021a7d0cd096212b473c431b8636264482284ab1d090c6e8298e8d094a4132185c5bd0b6a187a143c5c90b761972142c5c70b721972118d08717ed087e20a8169274e016e360836e80b3002c18582851966094402a92671aa201646cf805b1a7e189c2a7821f053a344c2ed803104561edc3e587c1050e0c4c118430ba4ce354402d854f00b2367c20984151b3619e45da8313175d0a1618d805b0a9e104c1858275050a2c32185cd1324ce354419a8d66850b016c9338d510a9e10541898b0a80b7344c02d8cd5050a03e4659831b0616104c6ab8d8700b2367c2558625043e0a740058a2f05fa1edc33c87c11b3649dc2c14285850a0c6e00582471a250c2e2098d571b0e01646cf805b19aa12ac005841506160bb41178bf08617104c6ab8d8700b2367c02d8cd50956189410f829d050a0bdc17e8d12834b00d40d280c085fb176c6698a2e850b016c66a84131aae361c10f829d00b2367c6898a2f006e4c5c3de405b9aaa499c6bb805b1a25087e02c8d9f043e0af41528d3919a9087e142821f1ace0bf420a82f516ea0dfc52542fd8016104c20a8b5f16de153c1a78295052635442e28cd8843f01646cf841305fa43e491b8d8719aa12ac15e830b07320bb410f83d3160d087e185839905ea104c17e82950b8a1054149801f0662354402c8d9f246e335415e90f91b0e12ac21186210016087c6cd85ef2112174c5ba8b7b0636217a1e9c41300b2367c17e923719aa0c2c1cc82f3052a171420a8293003e0cc46a882bd03f2079c13a811113760c4c4dc4399861601646cf82fd246e335415e800b03f2079c20a8b6f045e2c141cc8679136e366c13a8110873301646cf82fd246e335415e8b8a861701646cf82fd246e335415e841321f2361c2558b6085fb01646cf8d3f0a9e0a94142c41516b6104c5ae92670626354205dc5ef0c15016602c8d1324ce016e19c8d5080b3002c6bb86291a7e153c02c8cb300aa0944323829d059a335417e80951a2501666bb86290a9e34fc005841500b2016c6898247053e2c045af8b5b04ea359c1bf8a4280b718a4005829d059a33546898ce7006e16aa02ccd770c52153c69f800b045a328c2048d9b04a60e64323829d059a3354689827919ce00dc847837507a61edc3de87bb00ba016c02c87cb0f261f4c6c182850caa0c2c18680bb0cfa08140c58d608cab03f42338d8a8c8f35d46bb43998016366c1298d770c52153c69f839919aa0b34689829f16010e660058d9b04a635dc314854f1a7e0e646c382a30c8e1f343e587c30f6e344c003883a8c530b248bf439999ce02c40058d9b04a6104c0fc840903ce11fc6d28d3f0a9e0a8c5868b0f1a2600dc41d80950f6e1ef402e805b00b21f2c3c98d83051218a44d680f3022e02ec26d84bf040a062c1cc8b128b570f4c02e858388d2360a1e9cd3f0016153c12383d28a9f002c16d8d3e8a8741e40218156841f082c107899889e3189c32a44cf86f62702265c4e9172d125627490c489171d748df44898bce493222dc04901a9025604a83d387a616ac2d4823384660a221e9c22b07021edc2d787cb05110e162eb8265213a463491543819a3208aa1adca3d027e2a820fac20723a5077635f854682b7051c106817e82a71a8434c85ce8287081c8a1407580ea07742b3856508b61cdc2c581d903a21ccc2c4856302a6056c2f4807503ba158c220800f08b6136c0fa85a702861cfc39e85c50d16126c75841f582b617a403a81dd0ac61104009800f249e159c2b2842708b61cdc2c5858303b2074439981e103c6079c2d2910f03ea132c1c241f58df649c42b0868b023e173c35f862d0ea907760ad845b0b16161c9278c4103ba1c9c26541dd82b614d426d873303a207642c3858b0e6e116c03a8c41249e308c63a81dd168a32f4265415b89b601d422d87370b16161c0ec81d10e6616240ad8c6b184607d463a81dd168a) (ReplayFast.packedGroup 6 0x118c23388ff048a182c234846726520c3c25e8771025d12f6116851d0c3243b46b98288825f11a447f82450116118c2338089265204bc214806510aa00a417489cf03260b4c05689d1233a14420c9c2e9263904be234846308ce23fc122808b26520c3c42a8193026a04bc02d860b05130a241bd84bc83270914994822d0a3a498430c90ed0852086c894925f0f161b046b981690b261dc402d89cf0642083430589d1071205d460381930dde474a4b6cf311e8e149474b449392da23fc044923111fe022c044830f08d2186442a846700ca124c4cd89b98a720552249c6050852007c0ab8153092611744dbd08724bd266e2148029029a26c24b6c8ff01120c3c29181570252049402d925e91ff27ec187430393360c0c539485b931e28d41848a3c861f10a442a8007003e0044187846904f2272c2338463104121561128025000d2086994935f0c15086e0b5841882e30b041ca40a788d2186487684670852022c93e8279043608b493086050a3a20840a98855092644a405381710c7e497c055920a82e34984054817103f9029e05280a70c7d2156234827924fa10a4410808b01120914233846300ca00a4116851d0436035442a81f310b644a447cc6bf281d216e26689cf0f760b04994919d13f12086234882090ab087c92f482184f22084375876d0b01124e076849290431b0492f47f591f223fc79a85d31e651f4e34b869d0b9d05c60b8925e8f770ba42884791807e45e421c474f93a2182e7f88fe11ff63c6c47f89f289e7086408b44bd86ee29ca187c6c122e10c361bd8bb0857b407457f42ab96a22c5c17a8b34854b009400f801122c50a26531838917e902460458a3c800f024400385d51396119c23493290512414c7a0896d056e00fc936428988d2119c9948091000e17544e582a51e963e0c01f85ef0c1600ac42e8e8d0f7e0a249b0822a854b17544e589f3095a0a9477e8e4525fe0b6c1448f08854b12b433c85d5057a1fd4155413b854a04ea155c4af007210da015cca5231a423a003c00708c640c2003c463000e00ac15e935d08c639e4144c22700ca10a40208e0c8057001c04886790ba6119c4e58463136e17bc305885b10b220844308289044e3cbc015874f1e590a264e580910cf226dc2e985ef0c1621543e587c10276118c7ca413b85b6189c9578009051100ae23184671e5e0194214819725fa38fc68b80fd1e0a13cc25a907c800f024433c85d31396118c15b800704561ee43bd860b0bde3da2003c03b085201942318467139602440158041056e19e42e980071ece3b442f7813b0c1600a442a80a10f963e4c16d9064800f00ec214806508c6119c4e580910056010415b8679000e3a7c09d819700523d94251815101922e5209dc041044e242c85282d0800f0adc33c84630bde329442a88590f822184003874f05b604ec113890b1d56429c168413b808201942148197005202847c8402b856e174c09d908f0456392c73b802b0bde329442a88590f822184003874f05b639d44dd8e54827719e42e987bb0f7221843bd860b0b5e17bc8448f67017f12c472540919396119c23184690886273447c82ab0ce248343c8902b1ed636646ce90331cf603f433d8091006e28bc05f87bd0f76495c41087d310c213cc186830f0ca612f409d93868557118c23489cd1396119c032842900820aac01488f91372415c82889f3895a27ca4dcc22720563dac8198f970cf60b6c48e42ab8142028c4ff902b1ed640cc7cb89b9055527fe47c8a0513fe3e94827829f2781281682a8f0726b6411a4ffc9b913e70adc3c849db97a6286c4fc49cd88d23d22338c6711d1e19c44e68e86937312b44dc44cf899e1e2a4e8c99b071227ba4e6c671095a39ea4e5c469149126ee11380ad005126e62519024936f118c7b449b58d820dca28ac5d125d214524d1c9cb17760bc46144999859247c24c8ce9906763c424bdc97b1dee094c799497b84be091c7b5497992f2097c1238f7692f33cf41298ef892eb094c72348698852115c96842ef90d225d417782ed13dd25d64e8830317851b0e7f884ad1ff5146607580e709351456214845708a2173c36185190a9648740148515250e02ba4b9d08b1eb51466214845702d6146204ec09d09a914662a585190b9d25be12f8be292d34044250900c927b25a449e496da0a202ec7bd496b85b2028416847f58fea1fdc3bd88612602182a4b4c4a109523a1249ed045095e3a02249c49309a924a6393844c91db3fc433f8ff884d309a412d8f4891ab05940c19222917728ac04646238ee21afc37544198d7e152a1a9c66b275d0d463bb861f1ff10b8636593a4846b114427b8e5e83bf1c041e44091945e1eec3e987bd0f261edc3e085db006e0af407e867b017e02f4186830f05fa0024048809305c2081420c85af0c4608d41a8835303bd08c61189128910b14b445d455b8c72156c24e4649814e130c24c45e38ab62e4a212c4b31f6e10948398eb6884b178c29584248bc7221400884410bc616d400f88d5095623b43248fcc91db12c47e248b78bd21ab2442c929095622dc212c8d5006a12c47878fc51f9608741618425024223b422f909d1f7a015c44287b701661dd245bc8b71f8124a646a85c50b6e110400784b1095623b47e286498ba6117c7de8f0f1f82099424d8649096a48ca476cfc508d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d9c357464b8d621ad4668895c881b12043b38429084e11e43d5861d0c120ecc26d864b1c82211443386d10d021034322898a881b10a421384790f56187432584810766136c72088410f4a10ac216840d12fe39cc2b4856d126a25dc46d870d840e446a206ce41107e204449082f7232222b420689708da319b4490464b89020ecc26d864b10ea211c720464b8852109c23c86090b9616e42e385c10c961ac435a8cd10dae07541cb88bc8d5f1abc0ea46b797aa39c2325c4810ece10a421384790c121b64214842708f21eac30e88c4890310a421384790f56187430483b309b626243258481115613ec3cd89830b2e1b44421464b8d621ad44be448183aa03cc44c41d5a0be009c00e8023002a10340ea8706881b10a4215840c83ab12044a681d512b610ac216864b0d6e2524739856d0ad224bc4688941040e1ebc2cc46b78902192c49f894d122a4644408883f1c822552240d05f03aa42a44ad41d583aa24ec322895483ab25540ea894d20be1adc3ae8481116a08348628ebd10811ade214842b09b6138c9ca893e83ab075446885710e0a172c2dc86ac890310ac21686ef0e4107560ea86b70902255235bc94d040e1d7449d8915085610b449f864b0b3e20fc42088110f4a214c8c88c03129239cc497888b09561c32240c915085210ac17b88a3081b13dc9ca41d5922a10a4215842d03aa0f7c4978e73090224fc4aa82f7081a228a240c949127624542408849107220548c884df12a9075649d8955122a10a421582f71146075449f840d89f24e520eac91505ee228c336875b085610b42c587e5129239cc49781d510fa103435b8a2b12ad1ebe42087a52235103e0b1840f0f5e47923cdc79b130a1d9c4c4479b8ec21d8c4c146b7885210b435b86b5124e36fc4a2470d87be1c323a7c24522091c8649786ed1ce6252238ad3071e7d180639087150ea914560ce93dc8a23081c88e44cd962a2d5a1a8c63b07720a6a171c96f26ea26f2155c97b12f212a4155824712e90aae727825f1c6d05ee2548e4482cf08645a2405391de237c17a88e6800f014c4fd89cb000e119c2348071088605ec3b689ad030a28ac32d865913561f1428881670dd60e741ba84cd05560594903879b0f3e20b442185410e6244ea0b3c9ab088610a436086bf17ce26a40b382aa83270e241bd8b2082f727ec4e5819300a626b451587c5135608340c2846702f638e487a82e307ca0e244cf932a85c7037c2218b39161e2cc433684e3254505ee4fd89cb03262a6402989fb139626b451587c51356083403882e307d647ec1c4813f0fd61fb43cf87a9250a05ea171c9ad14561f1459c83f121a60e520c9cb1f16b20bd459e416782ce0e2447340658c5a18bc3aa405393f6272c3008b390c0227ec4e58b57147a014c5ac80070c82223a029c46713f6272c1a88601147a064c5ab88ef010e014c003846300ca01c42218b39072e23545a88451030a196c32c8b43099a14541d1907d05c50d464fd83508d73239c44982f311bd024679293da80a7014c4fd860113962d5c4fd86011396024400389fb1aca18044e58b1b16720e5c1d289728c1716cc664460193f6272c58a83a513f6272c4d5846708d20e4447645938bba1e42288c20d04021f142118a98899b115c36593e4860f216c18383051329124e34586ac863f4d347a0430f95de05245164303860628f20c1c6c102571db437540a79e4e0ad4738409d8b6a0c7a029c065226d001e23484672652014c00380a70739001e045878b08ce11a40458183014e014c04e80071396118c3fa93b902560e7a152c2f3157104ae0b582e9043623e409589b1028e3a5c7778ee527763b4a0c1c08b014e014c1ba844300e21e2c4e0830f02cf1ae40b2818302cd029e029809d000e0dd42218071054a029c045839b2772274c3c588d5061f082c10489ee814f014c04e8007054a272c1ba8065088601c451e8b510326029c46a8b56854b0b8409a9086814f05a436080a706e6059409a908716a1064e1058b38814f05a4008837500e21b0445d8b390f8a0dcc3b5832122e60f34596409d84de27ea029c46908c6119c04e8053048a022c053412f894e3faa029c9fb00a6119c23484631396288c4104053813a2154233846908c610a4029874b003627ec4e580070022007c187405390aa119c234846300ca10a409789cb000e09e4008801f0326124c410841522e20a940b48601064204c422e8e1d00a60612249c12f08d209e41a8c9cb1359064e0978007003e0044234827913962154233846300ca10a40c9845d0c020c3e8b888208327135407589ac825f181404e846708d2118c0979329032609a479141938c163c6c12f8350825f022c122809d08ce11a423180a793a61e2c1c8860a813b119c42a84690c3223fc044812f061e029c894809d0926022c116851d21da064c26686050852497c4d88d73043e1a7c0a98771092207042be419388ce11a430c88ff061e029c8948463048a022c99484d503ca2d143dd89cf233a1d3a04ec065085200a40cb809c814f0c3c4db88ff08d21afc37587710eda119c04593290326029c28985170aed12f63b8914c892723fc231846708d21fd40458493048a1e2c0a38e971dde3b944f98ed2814f04bc47f808908d20c3c116851d0c3243b442a8065085200a4064925f014e1dc46b9412f88d2) (ReplayFast.packedGroup 6 0xf9e44f889d07a222421e7c3cf11920f4447b43cf879e0f9c46643dd91f625641ee892c8b73242c4a883cf126506960d288f5123a0bfc4894553844e242215ac29f056a394a285c5bb0b921982282c22705a20b3c32080b1265d069648e85051246244c2e685bb0d5a0f94285891b0aa61fa442981a50ac62462285c91312460f9428588cb0a1a244437785530fd2214c8754553922647ec458450d8452089c1fb809a8a17244c49183e521a6245a282c91d0a16232c2a983f90e5224440c589130a0a1da4458850d01624cd22a9c50b119608a411391191222062c48e850512261da416780b1116214364898205027e069c3d287e923f1142e48e89130a160c2444b450b87fa1232282c9130452089c1e59119079a2442246c0cf00d10eb614382d086b30eb41ac442b833e10aa243c5230eee11041cc448198be311c2718c7c888b07140519160887717bc2eb824d0c1910d635e860688670f94571442d840e081410189ec885708a4113870307910c7ea14806885df0bbc4d643078ac21bdc2c04303860e0c0a0eac2c719d900560ea831f002910a630e827c884f1dc48ff441d8d820dc220bc20d26610ece2ea91310bda433a1d4c16525110c7e17382ff123d0a161cb9386843b4f243f041f589c619ac1ab41ab840a06340d541a58dda1d7c385417b853e0ad472b415983e21d52060c25b049e3bf205ec6c106d9026e0ca83c0804f072485640238b12161c286401d89d608448c14015804600540e2801d0136172c213842b004e0d0c7698ee10bba129c7778d4d0e4e148c0608790804f008c00a81c9003a0ecc21381f5200a042c3a786428047109c215801d029616e42e3865d084e10ac393814a802b00742e58427085605ec00a8d4d029500562dc85cb0d560ecc011801501aa042c01380bd03e9009e0b3842b002a009c0ac842d034a39cc2bc41a58b96009c19792ce82f700741d98023084e00540bd81a501aa042c0fa821d0d3e1c9c462808b074a09063618fe0843b172c2dc842b085a1a9c0b3857d03aa39cc56541f5884e10ac4b49004834b16e42e38427085620640a5417b884e0074215872b017a0a140a5d2030902408c2558e78817b172c2dc872b0d4e0ecc0118015085610b406a810b02ce15f47398402803b026c05e814b003a258c46983cb085610b439589670afa07d473986ef126100760a585cb0b7233d446983b30b96009c00e85b90046109c00a817b0ade1a9c51586d3220a04fc12284771da505ee013801502a1052e48183fd0296258c2e585b90ae21ab20a5c90307fa259c1fb89310dde07541e5821323a5048e7f083351f6d02f604d80bd084e401497587fd0fee21843cc803f02f6172c2dc812312ce1ab42b889630a46068c21690170856403429c856b1d92257c090814b0aa647620bdc5cb004e00742dc8023002a234c09186ad0a723b2409f86d2824710ac8068427200a1c1469d8727203503061228343067e00742dc85c1259e3b0496482410dce3a8c1268eec817b026c01380150856048c0608343017a3b82091c027002a10b41a180bd1dd5030604d821d0b96009c20e8427085210ac216833f0686030476992cf1d823b742ee92eb065e0cb43f987fb1ce636fc1ae907512be257475185050be64a9424387b28183009c00a80bd8a72055a04dc6af12061abc05e81231e4e10ac79d84271e62009c2e380150136391404b80c10f2a1ff432584368183069406092ab1d2d026e357809b1e1202f40918f2708563cec2138f310b9616e41658f4b0bb2189421b887b0fee1c1443086510d4e4cf437384171e35048e2138f31004e005401c803d1c8a3a5c0e28150817b109c7988027002a1adc04d8f090046171c05e82c7052d02f62158f3b1c8a025c2138f3102461abc21a87fd0f2a02f404d8f09063e10ac79d84271e620ecc23883a9059205ea1d4cf4b267a10ea091c027084e00542168523198225b204dc6af08523cdc2168f4708563cec2138f310b96009c20e8221013618ac21987cf21ce0e9c1978f0f07523c9c36881230a4625b401380151981048e09184350fe641dc4118775091a111428546d1884e3cc401380150d6f00e401e8e45214a3a5a219c42d084e3cc401385c70ff6192c21b84330072148c4b6923d1c891abe216842b1e76109c79883b30046171c25384a909423d2c7228f412616042c16586af1e123a5c4b6803d0d6e439c3e787fb0c9610e235bc42b1e76109c79884a71e9612a472284a11e820ecc011930b05963c241668f270b96009c1d383a9065e3c3a357c023002a33aa325c5d90baa3d2c7a4872710dd1206253848082f710ac79d83b30046240c985817a812b00dc04a4643884e10ac2168f27201a405c2ee86b7038a1e442928ec8890312cc7404417882e0752206c5d9100d0ece1d98245224a42ec12392f0876707541d98481081a192c1848643050a1abc322898709f622ba321c481076610a421384790f56103432582ff0612187439386af0c861b4480f8e1500ae3e8c79846d18b9616e4214842b094e385c81b805719c6148c35546af890210a421382ff0612388c821903100ae00cc03b87890f723d2c340c5dd0455192e4b184fb114a0c240ea440d890210a421384790f56187430483b309b6009c00e8023002a1d9c20689650c961a0442188710db207541cb86d28d03)) (q (ReplayFast.packedGroup 6 0x1d560f4875483fb07a40fe47bb80c609cc8a843498692254a3d9c7b90f371dec52f4743831a14422c6c4750bf2187a29bc537266d147609481c70f7507a60f48d2483ef0b0c259847683d307a49538d9683d307a428e8dd3049a16343a18da31b9214943d9859283d31e6c39581e903ee1d3c6ae458d8b1a1e6a3a1c7430f371e6c3ef85391afe1f3c69247df83ee34943ef8ce919fe35749898cde8fbf0d0c6bf479b9a4a1e6c29c8d7f0f9f0d0c67f479b8bc207a437381f7216e35723a6c6e7074907de3a683391a4907a60fb81e88e9b1e6c3a6458f8f16051c4d8458d8e5616342c781c90af91d366bf8743a53233fa0fbcd071a4a0cfc1ba874d03ee1f3c1b787430e5635fa3a1c68d0e8614e467f47cf8fbe1f3a3a1c7430e9a1aa438586ea8fbf0dd43e492991a9634341998d108fb317e422e47d385b20b4c14784028f9f34941a08cfe8f77010c0a847b3a562337a3d7cae105ea2aca3d5cc5b05ea2f3a33ec20b14f907ee62e82f517a107c633e8c1d072229a20f4c1fb03ee07a40f88be8882f059420b479b867a34923ccc5c50b6e19823c8c00f21251e1602091c0869316541a44775841a04fc8f391e48ebb27ec8ea474f8bc21b9c96447218a6a11f2385c5e10d59185e30b861307d11bee056863d052d1bce07780288ddf13a422a46d381422132368c25f0bae00c402b80ff0f0a32c235cc2b7095a11da35bc5e7218d1abe0b184168603027c18046118eb619148f0460f8c2216a43074101871604044274015802a1f4a340c0151151054e00a8152832f00540cb466b802a1bea333c0151c49192e00a91a08c8700545f34629802a36da2e7c015234d173600a93788b9700548d245c7802a37622e0c015243916ee00a90c28b7300548b24553802a3182286c01510fd141600a90bc891b0054379440f802a41b21f9c0150ccd00a600a802887d300542e743598fd61f9c3ec87df06b107be00a90850c76054a0acc1ef02b101a611482251369009e020802680a701a402943ad8eca0eb218fc0a1063d08be2e6822e87cf00fc340420f8426083a1eec76b1631075605081d480eb01d46c643d180ea370a1e7c0751b790f0603a8dc0875f081c9a043ad872e4ce21d5c20b12c10c7e9c0940285bf0e5c9ab42dd87224ada15ac38923dd0a0e1009020845f1b1444041a5879a2b6a0cac391269d034e2e685bb0dce1a9a010c0d3004a008424683d081a7034c11381a507ba0a0c7818025004212342dd85c90cc20f02012c1a5032a0bcc012419593aa0692069c0d30452089c0ca9119045e0ad417581a4856b034c1148227032a44642dc422f91ee0f3447d40d381a61234010414381d61352069c0d3079a034c1148227032a44640d282f31139034e0d2889f004b0bdc4a8402180420b7c467402180420c7c0ca90a9004901a60d282ed0a0900860348229044e065488c80210026034c44a83e70b81034e012848301a64f2c48289010452089c0ca911911ee0694485856509be466c48340d3832a120c1148227223208bc49683cf0aa501a603482f3034901a6079831f0452089c0ca9119125a008400980d3045e23ea012c0250452089c0ca911900d2233c1eb892c80d300941148227032a446403483cd119901a61f18025804a01a449281a505ea24aa034c229044e065488c8643075900960d282b500d200941ee83ab0b9501a601281a505ba08a411282e1034a1044034894312a224e43b384e901ee22ca034c3af05be1dac03480b102850b7e16f81a4875f00941e882a1053e0eba1e8c1a5081e23ea012c1a5004a0ad64a582f5130100961ee802500d202c415a88cf12a224e40c58207092a21043d283d703590ad605881a5056a0f4416fc2f511b10ad63b581a505ea23640c58142804b0ad41148227032a446447d83cf1f0e3c0c0128013067a054416f43dd8452089c0ca9119075b24b41148227032a44640d282f512650ad61148227032a44641f48227075a0f6c781829d09060ad21d6c1a505ce233a117c3db0aa506560d2822f032a0a0c1d6829d044e18a41ee8f8e832b065411783e9834a0b9c49643dd844e08bc1d681a505060adc7814195832a0f721e0c2b71f1d0656114822707820654117829d09050f761d68553045d0eb61d6822f053a08a411383e907e60f7404d88ce875b08bc0d282e712b108be11783ad034a103e17a890a875f069411282271e060b6c77a42df834a08941138ea905b63a72117c22f0452089c47d83af0c9624b421583c10b8e14344a38187124a161c46781a5004a089400988b302a2080409f840f05be3a72325c229044a190c492864b073602f2325c5cd0b761a9a321c3130b9706941148225044e3e1c16d8f4e875f23ec0348959075e227c06783f1119d0ebe4ac83af07b224b21d7c0f300d21434a14422f845e239c28281a4845f0694176822f11e6237447286b900d202c43af80cf118e08141d743ad844e0eb2117c22f11e606941768958845f08a411383c1032a08bc2e583e5119d183601c92448b970fc4117450585e22542117c1a50c1a172c117850511b918362e381a5124a0bb447145058452089c1e081950856239c47588c70ebe081428245cb844a16ec2e485cb0cba3d8a2e5c2271a3e4b9c0d245c78452089411383c307821d1c97645c181a6154a12ac2551df90cde74d83371e25) (ReplayFast.packedGroup 6 0x23b61f9854a91d7083453448e795962c7246ac6bf0255234e98d8a4c919b3f8423b8f1a86ab0b6c1aa48c7821e041c0fe45918b221d52462c22d0016018c17d885a9123190c3888754876b0ed419540ab81561262127c24f112122ee42d823e8183030444948b19c16097478d48ad888619ba44cc85f0fc1199e3a3866684c3176450b8650849309841248e008c07002c301475d8eba0b8211dc23b064200a2057c1eb015e103a447c3c70332223c1e14871882a103c01481fd02620dca1c1cb3d07062fe2352c82d0d4913be01e8e26871f0e341c3838f14e90a4e1498c1e857f104c0fe401580420052156c69f08810a9e27782a7055a0afc78547979efe23c47b6445988b200a2391cf67094e3dd238bcdfb0956418236cca35071628fa366c5f70d990df62e092f4868b29a460e922318290c36365839e860308244d342ff919a0dba174c8cd06e5005e00b82e885d70bac1c8830c85d70df452d40a7814e09da173c7f721a10b96040915e802f005c17242df90be1d5215bc7610db10a7e0a38149144105ee1e486fd11a902e62f0882d0d4d029e2fd8820802f0adc14e80a7002e177c939817a814f005c05c82b71aca177c053829d0cc64fc438b88e510be1f9417f829e8173005c14e80a7056e39bc05c83451aca177c30483cb2192198c330872321c20bac560885f00ca1ac416f82e709b64d24421887111621b62173c143261e4f347cf42b7a0d2022c00b861d068a0adc1ba82e709f60adc1ba82e7014e0a7418042e7853a02e400b8609014e0f2c17582e709b64cac7908725a8024d2215bc0a7053a09dc15b84fb0603436c0e48725080d0ade116800b053a02e49b082e7020a0c043cb82b711750b9e14e93610df60bac456889902864c3c26e84e905cd199e31f8666915723f42a5487d8dfa0f221dcc74710f90bfe1dc834485cf0b9c5ec42eba6a20bfc1758bc086fb0df4527487d8c7e233241cc70326cd1c6635e82428e1f217c473465f8bca027432f40179156005a06dc83901b5101641691ec876f26bc1bd898e861f04fc6e24295a256090a149ca69278630720dbc1e703f20442028caef061e2a2200bc2e500a2005c0db8293014e0a7413d827f20d61c5c3918294836f0ba4172801725de01440db92f5042a07e41db43b985120dec1c488c4876f029c14e827b20d6208433187170e46180a0dbc29d05ca014400b82e9014e101c1ff84130df24bbc61780a7053a09ec83587230f32180c3da401780a20ba4172827b04fe0a4c9b0822d00160894053829d0e2e1c8c301829504861c3c006801701d208540db889e852b08b40058365073602e43aa429380a20a74331936083ab1c64469405183aa014483441d5852a0a7417482e5014e02840ea92371a9e500c14985bd076e09ec13f83b906ca234a200c10d020a07f21dcd25f1042043423d429585d20a7405382e5052a4ddc08a84f709f6105413d827f134a0d941cd84010ee6231a14ac2e504f60ba414a829d014e101c66692ef25ea08549ea85bd10410a56172827b053a353c2de80a7080a48dc174824300d621f2028c2e5014e0a74319899922fe0a5400b83b924e6198c2d980510e4609ec13f875506ca090a473c8cd0ea9219e200832310cd232e78f88cb1d8923963b688149027204c85748e386fe2ca246fc13700511b1e31786fd07d116462c886c707d123767dd833d1dad0a662e2829891b708344ca48d58e020fa20bcc1791c45234e392875491a32b6477148cf9c5638d42538e2c880b0edc0db8404919b1b2436283e889d727d427546398c721d52275c4eb26b1232e19e8fac91931b7c37287548da7010436942a38c660fa20bdc17b1c8a0a8c784429f9f160a7c78d48c787721d52150c26b054123161758baa915f22bc70843db95ae0f6c6034859804217341e3464d8c9a216245ed2ef261122ee71181791ff522d683e82c0916741f40a5417982f23bba2bcd12908f10c1e183857891630e441c48f20915f05e4764489f845a002c0fe840f104121263b583aa89b307040dc81fc805f00bc5954301821a011c424830110b50c9e19383e885771c6c41642b389b213f2053c89f0576029c1598f4a915b4dbc17f82eb176d22ae174808b05c922a61379152854317548e340a7913e0a8415980a71aca3c2244fcf270567029c44f8d65056e0acc80d489f8566227a452c35d24bd228e34883e8913f0a7c7c642b98c06090a053c2b9014d22760948028892717a429884929133414c15b8f40912f079c0fc811682e704b40b94895a7ee49da449cf1b048e3d6a448cf19048e3d62127c24f04b63bea447c6910659222e169818491030cf41a08fa890ff177c926487d900e47f2359c6b3230121ee0b4813690cf4b941e14861828e0e243b583e327f9216e035806703f91a5609a86952141146e296851a8997137c26548558a7248f2427c0a903f9213610283891cd9212608685ba8f2f1e5c6fb41e983d247023c2c1e90f0907be0f481ee908b07a4655409183d20242032c1e900c918060f486008a8707a42a1421f83d2087a41cc1e91e4920b60f48c3a904307a46b1481983d22cfa40ac1e91ae5201e0f492cc8fef07a496d469183d21a422ddc1e90b7504ce0f481328fcf07a484c460383d2180a3f2c1e91749154e0f485528fc307a484247df83d241fa3e7c1e920f1))) (q (q (ReplayFast.packedGroup 6 0x136c038907d0152231c0ae8363055645ec4d545198d820b4c305915306e618b40574191803e0642286c3a5005611c429180c109c913ce9c488c684473b4c7188edd1dda088c74b44e79d863c7419e8faa871b28cc2ce8a4083270e340c944e59ff23c6c1e98fe08913233c46884ab09663b3a111d08f04be088a1e9c01704be164a1dbc94d09c90e4e1b9819d252d0e1e0ab885f0f9d064620a840f033607f40c8857c87074e6c34682bf826204b415f832a86f30e3c24e435792521c9c04e4117871a0e1c1bc8a5c812b17fc448405f8c1624b2015c095022e00ac056888a8057025402f811705de18d42e8846308de00ac24d93cb1cbe1f143a58741013223a448d82d91efa0dcc1e5839d0dd603047f9932b1671045e02f8045012a18c424485e70882198408b80ad049f1ca416741178ad21952034cf2f07a6390a030c01700c1017e003802b012a017c1ba8069127a18241ca82ef030a174431a82d305b2146445a84f3022e397c3dd87c51aae19940ff8669049e0fe414483830c8a0d5a185c9591e8101a602f80c1012a18c449e80530c261432030c25b08ed017e02f806114320e52030c05f127a02541d2839d0dd21b8420a838f05de17440c282d3015a0c2a02fc0950c6224f4015805f0dce3fc202fc5df074a1cec9fc8d6d0bee1804437402b80be01a431c846308de00aa02fc0690c72017c030846308de0e4c72f86190181018651580c080bf18e4034846308de0114046806305c6017c03080c11296186420e84d71282139c1db463980d202541ca893d000e21dc31c82ef0ba2061416988b52796206231cc09500d20e5449e88770c6221bc060887f1146225c31c48a3804a1a5c30b487f87261594943487794321c9c43f48199cbe1f1433284e905111b6634686ac8ce7454c2d985bf0c061c4c35646398bca1ca434b80210b8e224231ac63d1115127e44285590a5a007c43b849e86a70e341c38a6880d30e9404a839d05de174404380690c72118c31a80eb09ae0d4c40d4639874a001c37384728c6b059c3ea83948c5b18c4272c69f089910ee3568423a5b220b21c7c6350c710d4e31a867302a50ab615689468637145c20c430b8f76255a160c09d08990ab64fa89f909ca3112123c43b0477175c936417190ee1132060c38f0db20e241c88b3a812b0bbc44b92e90ba2025410c84f321b6108c0b387e701ce1cfc3b7823b018211bc0b840c1800e06141d28473008a0b6420180c106e22c9c015423b85de025486d876f02ce0c2c177809521b61cfc2e8800702ce0e943b78473164a25341ca8371164e1292060c225244a08ec1b74095812a0c6c1ca40958182179c0228247055a0bbc060846308de179c0c282c1012a463c1674095830a4e541648a49133e3dec7a08e8520763e7c02e82db01290b0606085e7129a1972060c171103224f41778007272a091c30982c100a6190430480170ba2225c31687c5083a241c060828912820d4c4d5462d8dc218b41ce48198f7624f2316c5df083a0dcc374881911450b063168674848f091c022881e848f0bbc00393950582256c12389e692b70b0400b83a504da241a4acc47720510b0649e91110bbe0e9416081f10eed24f600384728303134c26881e503e60602123c99f127a091a4abc91b06e5255648c832e92a718ec31b88c892a3246494b492d8dca24b24a6c5bd22a5252601f894892671a5c34048e38cb6224237fd1a30936126437f88c885e324cc178830515311f563e2899f261e1f5426e89c88707238c1c14331877633c4198494b80c2018c20e82e326bd0e4e3eb930f0726267a450c9a3114113be01c84ee929300dc01d8e2a928f27dc62184e718b925166b788c11aad24ce4998ad6928715342a3816b1109250651c8b2306fe2cc2448c76d112124fe167863310dd24ee5e58c4f05ea304a134c269212d23de2e384d686ab3f547ed8fd71eaa3e2447b867f06a924d65708add09c62b7a499ca9905da2ae2178ca9905e22ac2498cae1183631749d88c6480573fe47f485ed005520ee2e2883a84c31894130492f925e0d0c19c8eb8925f3ecc19e8eca925b1b7c032815292571d64242409585520252349c3e1154d0ed634983b4924f139c89f49258112020c04580250051180e11686028623178418847d5860a1f5217ec2c305f9248e1ec8bec903318b440c45cf8452173a04cc017013124865978389146d24467f08fed09423fc2252cff11cd212947f6434f869e40c474684af20a504be48884ad025d24467f784a11fe90c9e0cc832691273a7c19e8f5087470e8c59388931221241e4498906848f3cc41238f68861f080418749178316479248ac91507ca245a48fc91f14e20e3459b491f87120e1c51d436b86de501420742ff85fe08941b5491d8ac214ac2c0491b85a60a6c48cc2d307620b62015cff11ff239a40158f1a922f0fc456a491595f60f8c61b491395920ad2149c7f10525244612088cc92173c6c2c98fe092130a341e449079cd23f847f884af119924161fc829a92072d049958b2e864f008419383c6920304c40fe47238e463dfa47fc85f105923ee00f819d215523e62f6802a91ef3d541298fda87070e0c53b48e391c6290247ac8f507c60f5c60248f595aa0f3456348f3a01a406c253900491e34b3c7648f27067a3ec2193c28f064e0f120d2c1a51811) (ReplayFast.packedGroup 6 0xc6e977837d26110256015809504b318cc2264095805609ec11380950056019413d82cb022a13dc32d8633044e096423c84df24bd096601580650596045427b865b036e0c6a032c2590e961d043a4875300c90aee13d839b24bd0966177827b045a002c12c847924be0e6c3b9840484b311f427e84790c2e131415d802b044e09622bbc0c901a200a2040c35d107900ae0158081019e15dc15dc27b05dd096634092610575020601582cd010215dc13d847d073a10542758259034a4a0c2be425984f60bbc178822301e604fc12c4577810215da2efc83b0c1619cc0b8457788f244ac41d860b13f6090c1cd91ec89d742bc211ca03024a049c200431b8e360bb621186aa810302040154095845a002c32c865b0129020632c865b059a008423c808104f6087e1d2839d082a087a040c47908fa196432d82cd0042253c040925e812b025449942599d523b1c7658de704b23a72174c365073d0ab615684eb05d9093e2ef857c83cb02740dec2e9073d06d60f681e5039500ae127828700561c5435481b5009a06f40db92ef2646201c97a8215255217042bb831b0e8906f63d682ef04f60e6c14a41b5849e0b3c01587150d520fdc0de81b50e7a06dc991880725521c441ce8b830e8b182c555473d8f5a0bbc13d873b045a002a39dc27b07362082263c47d098e11e238ac24f00561602388c27b0de70e6c1df405f84f60e92015c24f0de609ec015822d0016017a015c27b073e0d94116800b005505760ae84028de7093c1d2922900bf0a1c02f437d829a053c1be467593f611e2032c06508f90efe92f847880cb019423c415986be0d841df815903f919ce49691ec8ccb104c0d2466189ea15e20d2c8871596069226fc86922510bb61768a0109be4d6231ac6350ea9195607686f280cb01944a787548ca32b341eb8c008c9f164c814463f89d22dda31cc00f248518d630186748c5b01642c98d0e8bbf182c92685de870317bc1c043bf83fa0efc1dc461f881e0dca30bc47d08f2114c27e46018f024a0c81642bf857e0cb22ffc4a90966413a2fbd067178902460e081b9012110de21b86508bbf19ac2b045d1895a128c800455f81f21e3a052c0a5109d154e13e81848a33400c80584a72029145670a80f91cf110de8488436815f07cc057439187221454538439187220e2461a451587162a4a286c211040e2632279c69b0d460fa220ec41d022d13b650c9049025d139e14880d4878b21f416383c48523028c148863e82bb20e42be4117822e0572272c64f045504be0978fe5142a3f7a270c7270cc50f6e30188ba84cf164c7e941ef844e07bc1ed425b9162096c13388b080e743bc03944d18fee0fa2124c2490f3910d62f0861e8867185c19fc6370c761f8212ac33f1d910926124825487eb216c8a843db8dc61b742a9882d0e15096e12d8df684ab09546fb43b9860a0cba1dbc5c709a10e8e7e3833d1e850e4e719833d1cb50d567a58eef067a3f3a171c2e310e10bb627684e0855f019443742a7855e0a9a171c01f072607f210fc9330bfa22420ddc65911c506660cc8c1f07e22b320ccc3e30865064e4978f2880d34dac03440818e361c44387402b889a1dcc032400790be014c0c2802b000e020408481030f9e0662040c007005601040dd808c800f001c2f0802b030a11c423482ef0212040c067819901021b9c515821f03261a6434b8580832723dc1788223072a064c09f87d51d7d0206003802b0082061417182ef0212040c04085e1053a11c4237861f22220d5c2fb887107450b8e0638790833302042dc400785c60bbc515802b02060424040810b033201040038053030a033c06382ed06aa0e7430c8e5f05e20e5411187d5027e064c8398ebe86ab1b04438419980560104031808d0212040c11281850b720b8c0cc821f244906661ce8063005601040468225030a16e417192270212040c09983050f9e033c085887b033227ec03191530b6642e42af869f0c164fea171c02b05de040c084808105da11b42318053076e061406785b9074a0ee459383db0f9e0c141aa82e31d823fcc1ad43db8e8a1d4c6b6839521b6135c3ea4355819e0b2c16683548773105418291de876f0bbc0408185074a489401581090206489c02985b9060a031c020836b0d92454a1d0c74b07710e362d9912e86ab0b8c003801701e60d541788f0d09ce0f8c33f8b3885db00ac0038a0705dd088e4d5822314b20bb4539438789ba2e62182c12d120107a61fa83db121906ee92c8041036606ec0f440878f9e055a015c02b05de043c083808700860e1c29c8087805611b404342ab8ee21cf2111c3050fb5021e01584710556021c00386cf044622840a389ab04d2292437286728557021c015847105560e8406084e50eee1b6c1cc42ab805611c4043800723aa0e9406084e51d823c6c440851f0731021e01582ef09f6021a0aec1931355021e0158471010d02f61558a3a810f021c0ae8523244a0b8c4d5819309c9021e28682ef02ba00ac0878107043e014c0038087010211c427b861900520e3405e8435252e06140a985150c6224621c6c3b7030a0e54169907d06c7418c38a834109110aae1c68a1c8323254c0a9415d85de021c04080530056041c087839d0a1a11c434f8191005213dc0c2815d059e146420a835f0d1a13ca0aec7c507ba0e541ce841506ea)) (q (ReplayFast.packedGroup 6 0x13440c185730722030420a81b509a20ff40108135210e208430680b1019e03244ce81f1081e09f4038801d01be136213ec27d08f244a426384d8826b1c9c1fe874107fa48bc478902d026a180428f828d14460acc8ea482187fa1c9c3a0c0d105b10c6e010831a836b1d0494d8741015e033c1fe81b50aea48e49d54741a49e498a268c3fd0e4e134416c4729803623fa22cd21507da1162268c7290aea18748d981c51abe0ff439382d10e5206e430a85e100420fa4268868d063d1ca630680cf05dd1836393926289a31c74389882d09a113962ed84e48b873ad42538eb289e318348ca84f082b3056415f44d784fe06120b8c72702e106de0db84d68aab06342aa448b8e52122a0adc16306f6056a26bc4f508a2170c8d484d683af1ad43768501243220bc418883710a2075c86a41b789ea11443a081b6903318c44144813a2de001c08a45df8bbe11f23e2c7c50ea9201e5e98bd109c62f2205fcf67017e3db21a9c353124113be4a484ee8cfb2eb41bf8a528427084c33e8c188427084c47547e585a625ac146840282830fbc39c81410d8d0cfe42f833e8e931d2463242338be608ca3edc08b22ad1f6609988848fab1d541b088448f9f00dc1154079806201e238bc7171ee241023c7c7630f1d1f1631d829685731d541b282b88f3b07144094325864a30723c8c6c7027e1ce23c7c767174d1e0687e88c10af91de600b8b8927422e8a3bac0170561145e28b857e89f3086407584f902311d4e05091ba8b6f16cc2db87b48bfb179c01540dd8bfa03723a4c2f517ad1d161ae82be81530d7c05481fc8e7b2db45c782f517511b1e00b86c715511ce600b8a448b57005c2d5471b8842015c3bc423385b6017411947178bda17cc7c0471589ee2aaa1f7c01707dd1bc630986f10fc91c464708f2e8dd32b045ab876716a909b6136890286930d2463e46d58e724232053c0a704fd1b1e5528aae87df2d8c5ce42b3844a01b4014417782ee0fbc54b429980420aca054c0a907760a641dc45ff9fa217fc72d46a5a6f62be2340d3e9205d030e0618f4a832724bc4c881928ce7157405545ff8bfe12ac812466580560b4a265c71725f50e1e48c8d0112350cc62dc932285630ac4265838717450b8e0fe83050661084620a82e2841f083c108464b851e0b42289c1c314050a4e0cc829315be317c60c891314f9122e9458d3c87db007c28988ec87ab187423e42c9815e4e3a108c21111b50a568608d6e849f02bc331417787da0f5454d41718bca1a92057c24f0e5a016632582c1089a1794177824f0c3a00ac13c827f0112020c926860b059a0b240128171048602bc02c83f7255905c614e824f059a0bbc12282c10c3a00ac30585e5249a09e40b885230cca0f2c3208295055601943c581770915199e6478a248ccb39a47f090951199135626a82948aa316142c4858b18d913569ef8440849f1c9c12742a38c06090a127c1710a6a05c4177864f0bca1904012883b0c160b04151861d04fe09e414a82ab049e13542a8878b139e0834245424f8bca20ec30582a3059e009487f809f049d122e0ba848b139d15460ba83d907ca1542057c6c1015d0c9e00f83270535198689682ce8cb711ac236827e8cb309e423882768c9f00ac325c53502e118ce30284788c5b192c46f45cf8b9e355a30bc0f91c5d177e3ec8474849f1794695824e8b4f114c47b459180e2453a2c6c72702e1094e29a811e8277094c09d42cba4b20b2a1e2c6fd07890cc6054833087c30f845be40ef81de46e22a2c53927c1150e31b93d48a8308a444e42a3844e0a8a149c1f1052514ae1f887748a1b1d2c33344df844a227a1d9c42107650a8601982a089ab1b1c8fb43ef87ae2c0a1f0c3e107aa0fbc605414d829e0534014436f86de0fb41f18b8886df2ab41f08ad485d70bac5ff82f7132502be057836e898b15140fe4357a6a63792195c20d0a1904c6196832b026243ea1a5c2f713bd0c262c6847c84cf099c78a42b38d8e0f1a152c32d064e0caa0dfc1bf13a509660b293ec82c3058412c82a515ad0966184939c83f71ad40b292c70a81054629581278a8e152439f938c80b34afc0a88403024e077a015c02b00b207e613a800680b31c9c1a5802b06ae1c9c045805908e607ec0fc808b004a100c20985de83f71c9c02c802b01160d5c23981fb03f320ec3058025101a34f4496857103f20aca0fdc02b000e00ac1ab87271076182c0458025053a091469e892d0a46199431641e78e4e096202cc0590e4e0d2a02cc02b011600ac0038357048a07ec393829d0bca00942ef8171249a079c0fc80590a462d1426a8593055a3472202c64f1e810df676a833d1f71072e2a181ca832f19540cb84d28597009468581968117022c00342af84de001a0fdc467005505f60fd8c1882eb05d40be421f8a5a4942015c21f0e4e00ac16586e90dc218741ce8415055d0b2e1cf8415059a00842ef41819aae060210fc7270056087c3738cba843f00ac393893e83771d8c36a402b837600ac143827b2452177a0ddc22d001600ac14385de836f451c2d340659d2e164c769402b80ca00ac3b790e108f2009432c865b043d019601586590cb609ec112847d08f2253c23c847d0ede19849308064812b00cc01e8de280cb22fc2c8402b812a00ac1658065022a06dc319822708f2253c22681bb0749) (ReplayFast.packedGroup 6 0x21d40c4867f031e06545f8418f976e306c262809302fa084c1ca801b064a07c40c68875031219fc862883f102234dc60a823518224e6433741899836062415b418d94d2211c41984e32692304426d82351cbe110c1a2418994d21ad460a8235261e1c920c3c0930e0a061c1498705012606242d58395098a07c410a80cf030e29a460d821302fa0c943ac808b0fba4c3c862872505f2210433c873510a61c2435483cb063506260c3817d098a024c19285ab26d20e5c9d887af019e0f9499584db1025061e26284fb098a024c19285ab0116045405880cf030e4da410587af050a0fac20587ed12761ea42b181ad031a1eaa0c3c5ab098a022c08a80cf072a45d410c811901ce0b94383893911fa1f7438290db0e7e04ac92785de82570fb428b854a81ef05943b593ec812703dc04984c502560bd453f85ab0d3e313c2828ae110c228ac0be40f7898a04ac04982f514fe0e2463291fb0fd61fb43cf88470f52205c07b8c550d7e28ac0be818715c24604295888d1091061e26285ab072a033c10a808b0fba04549918c4509b622b42a640f7812604ac17a8a7f18ca47ec3f5879f07ca0994105838902ca1fc40be817f27da051c5708571189d024e0958c1b14d213240be87670d224c3c608809318264d1c421883f0f3e20ac408815b180619bc5f8847f088603dc60f8923156e300427f8dbf1ce64f5a07bc4c902fa024c60984c514d2306c3b38691261e4d1c421879f02b62fc4360839507363044095883f102219bc22185ab0eda007456683b318020fe437c88e501ee305451186d5134a4a0a07bc85f01ca104407b8187011610a48e1863481271a4460884c9261e306c0be8767098a04ac3368395048a062434f8092831304ac3488c1101ca13249878c1b02fa1d9c26282130cda16ac208808b019e29a4991831b07ee30042b58c1723c6063c22180f704b1024e60f80e5042629a449b80f3159a066409f859d05061acc3a191e30a223004049847f182e061c0c487031ce624742978ed3075e00e438d4691898a0e5430e808b09ee0aec23d468580220c841b544c99456131221dc85f0875096603d8c1482572edc2628a53002e2d845158259071204aa12cca2b01162f4c3b48a5309b6201c47e8e39114e2acc12c8bcc8257294c5e8876b072a18742648bcb028e4f1420b8bd7179a1afc09544c989921a7c5eb44c989922f42095c12b0d3e0e6c5e58bad028e1aba33ec85f0bc21c9c494889b0c5e1f841604667a4be421c89442fd85fa4634517425f84be1ae209dc7cb0f8204ea193c02107d20a6c37e83268cbb012c95f429790be0a5a2a1c96b21fe0b62101c85f0a861f120d8c2030362199a09bc531026d19561eb89de8c071c4c38e86028ca7217c464438b871623d2328c65509a5191e34684868c7f14c436d460d80ae17cc128928c8c0303fc4df45ff81160232271c4e3269117f642391448bef1a3467a44aba09612ac2f38e8a89d7071427545e7a096129c927902e8847108c6ef432983d6078c0f9830506be43ec194421b843649022ddc5a10e3a160205bc04b016d0fb600883ec8b5f217c2dd45a782161b4a290c39b000d13be21784ee833b067448441e5a592079228fc73b04fd139e27380d8832f01040cb42bb857609fa209c413111d146e42f84ea83df17840f740598cc613ec02c4505819e1832167c2d903ce0b3a155c7710dd60aac38c4297814a0a5a26ec6a509d2137457544c78f32198c89684c70ade0ac2101c201040608144ca4097812e2cf41f18aa289e317f432e44c78bce1adc0a1c5c702850a8677282a11e81099613287690ebe3192132cc1b0eb6307a0c1c2d9120a0b4a099d2530ab21714324852125ae04ca064c4b3019101e61328057006201e41158fa3070a060c10487b70ec232dc6f742fd8bae19dc258907b05f9019e1228006801708b4005925900ce01ac26c40c980660322107c20f139d1316934926b13b5127630f8373019a4c8a243c535116d10262048df11e3a3c5c3e68ef2881310242c98e0710e63d5a22ec4c50ea910de07585a6871718fc1c54415811609da0acc69102b10fc62a5845c848f093412343b3a24e1c321c5c65107c60f3456242a186864042144c4b321ad097600b825d1f45013e079829d0b72013c7d1427d8bca2e44a0388c90cbd08ee00b823b1949068e00b80ff1f45060e2eb82650f66427209ac5d70f66073a07dc79301f5032633c85d3002e0a842d78436812f0fc41f28a9c803b007439381b5053a3fec7f085d9012e1c9c00e813509a23fe40da8fe11ff6217c1fe80d10192060c12084a71fda15b438e81b90382071428d90d90c921ec424c849d097e20b45f783b91d823fdc2438f8b0c423fa47d4868504420eca0c1c1b5003a3f843938ffb09a23fe414e87050cf2194c43188650ff61efc9718e0b000e09141f38f1a826b1ddc09a81b51fc23fec2ec829d012f4f9c04b8e68826b134446a83fd00420344064857523661aac282868b11d9025e38281a3012e3fb486c84f11f15025e04b8d3b232a462a00ec3fd003a299434b869d026a16f437a82a50e4e0a240da84d103060b5486c827d09960ccc2ff86791f8639742548fba84fb191c17a867c8307033c2674135803a299434e83fd0aea13440108505025500762ba801c81bf17dc1c5838914b502460678090803b)))) (q (q (q (ReplayFast.packedGroup 6 0x113c2968cbe82e302d400180051b8e048601181331b6102d601c8d94816700c4125822a8007162c2c485d9094e0fb4001907708921fcc9be40398bd20014011905b0a62371a002c023249e365401180050a4a0f0401bc3eb19f9001600287f320ea00da002c5870b1200e42848507000a16b421c4039904a200401bc44f088e0f0466184711ba1008e1e081cd0072168c0598dc7078200e427d82c9006e008c66e8cfd1bae12cc6fc40b38ab219241dc40398b0e16140ec803915ee162c63883c119ba13dc05a8c588073024c66e8039004612cc2c5858501662a141618cdd004612a401b813f19ed02ce66e8023096605c466e8517004500e60ec83c10b161614574803909ee269a01cccdd004616140ec8adf0966162c57488d70b122bcc01b83c1007210bc20f80f30166074416484510ab234146e68dab132e048428880571bb611c466341d983b21c9c2f2802319ba161c2c2826318b212a49268db084c707642b5858c83b300dc2c281d90ad6098c6268a7d028e33f2131c023051633720ecc02319ba161c2c2828b18b107460118cdd095212cc1648db8806f00dc0e6c02319ba145c049411f81f6206201bc3c1006e13d401b802319ba161c2c48585023e314c64284b302e312444948dd6823f0f0401b84bf09820aa443685390272008c66e81d10e6616144a181dd0e7e05c46eb84b314fa2fec2428c5e806f04e4131853910da073401b907d0552162c0e8873312860774343811f0a8a0a9c16b8b711736121452341cd878200dc2f18673062e168c2d081d90c9207341f24317804633742c58585188612cc161c5cb1bad07661e0867320fa178c1e4802319ba1cdc2c581d903a21ccc2b3856500b2375c2598add181a31241ef93d0855321b41549087006f0f0466e858b0b0e162463585510ace00da154c86d078212fc6df802319ba16242c284f509ee314c164828a84c70f040118cdd0b1216143e492ad0a7221b495991b7001e098c25f84f51b7e314c145c4b31bad098e339849b20fa16d42fb9186816b02d450840378b16162427d84f515ca30fc05a89fc804736540118037078101d627a8567093100de236845f08d600dc291853100ea32a465c8cbf1bfe167203accfd1b4e113c40284eb1b8d00de67e8cdd006e01d469183431af901d6691845f00ea20242278da680eb11ac6e887bf0a56427414e848b1bad00de235845f08da33146568cb9088e4b04404402380ea337401b8cdd08be119c65a80231b1214e4016858b0b1a14146d0402399ba008c22f8467196a14bc92a8d411a2a0aa484e402388be345422f87b720ee16ac6c484bf10461f2c92a8d4100460a2c2e58da080470e9c9568d5306720c6418b8d7900461cac24f8d90806f00dc8398d84806f00dc03ad07300e900de83980370a9a20243df82c31b42098c6c485cb8c6224a22a6c54d089e34c43dd8cb4858741cc161847119690b0e8398b331a29098e2f28803101e123c6a09275256634546bc83391aa500de8398d9d088e200c40785ab1b12172c04580371b4209360578818806f367422388090f7e174c68a8037058609343e78d3104c60abc6b445cba0e611e22d5c58b091e42c46a081e71b411676223844f1989144628891308abf00cc01e8ca88a9b162c2c48cf88a5f117c2328d9c8a570b0c84e451f902602ba28bc4a91b61144684d8446824337cc090877c8a0b005c2af44eb8efe37ca271c5d314921e0a26cc5d91b9d113e2c585891b950fb62538dfc849b17b42c58589049a017411592c3089d03ee27b80ae817f07040dc8235012101ce1f680be8013243c264807309b2118404980fb0012383c70484b11bc103ee78c8e3b09623c7a004cffb0062176c12e822b0012015c3de8fe701f6398a26cca1902f9068e02b81a2899311ac9f3817c898b015c14444af8956415224ac09905bd123618e82d288bb19544d04433886626c20e5c02b05b1042e10a85cb0216072a219cbbb17be1da452a8433056a2ad2219cbbb08ba2f742198bdf14aa082c1c493a317961fa4429857317c218442b38bda88bb10cc5dd8a5504162f7c1c493a30fda211c24a8bca88670f2c5dd83ef07c62ad406782ce88471c7416f441187ae245a205c239046e123415c440184ee06121fac35d07690fb61f684af09663dfa1f6ce51095a39321f5c85f09d504ce42f81328653217c19443e590be1172048c85f0121029642f80a484fb217c13e417190be05c21edc85f0fa902a642f80a882b3217c0ac43b990be1f6215cc85f05710bb642f82ec814f217c05343b390be1bc20c8c85f03210b8e42f82e28397217c0e542e790be0b9a1d7c85f0a3d0e5e42f84d8872b217c1ed438f90be0fd21c0c85f077107be42f81ee86f3217c1bc430590be0c121a2c85f12a50c9642f838e85f3217c37f42b790be231a0eac85f03a902e642f80b881b7217c06d429390be1002142c85f0f090a0e42f884484cb217c954419b90be066a12cc85f0fed08d642f87e68427217c3ef41fd90be07f20d6c2190ee5063e42f8227086503c619a83411d65021e42f8caf01e2021a0c6c85f084506262eb8380830f02bc168417d802e22c44664093830e05f426285ab012614143d7418782fa061c3a4409381260c940be93690eca0ad20bec4c5030e307c85484c514d2306c0498325072a006c0be81f1031a) (ReplayFast.packedGroup 6 0x14b484385350ac606dc048809314ca13b20a8c4fb21c2022c39f852d1155049e29685470e8e049c29a857103ba07f40f5815123aa28c42b78563036e148c0f6809d092e024c5328091073e418c06c92b9050a43fc14e88fb048a0694201826683fb14b42a4415189f6022c0a8847483db14b429a8a3103ba44e423c41e994ca404a0f0c08b08f9076657790b283af0b4c9c741d189623a2a0d6c35d10f505a6067831a825705a419841098e4e04ac04881090a721602095c12b09c2042416484f703ce02440d687270afa160494185230a6a19f4296808b08f20a74079827f0462095c20488e7115e088a0d6c4e1059a1cb42c1883b0c1620343968091021215f42c081d10592022c27081ad0a5a15820e8c62f089904ae2708109012200ac29a812a835b0b34977412b8e4e1602084c12b02120b2410a808b003a033c41d860b035a044499180e9090e34ac33e84190e2906b6084801d0581042616484f7025600ac084872709e218bc1a386528257002c33140918122438416440918e7e1dc43b78663049e01640d68287011613e408a88fd05ca02442dc812b0212177a097c12f0125073602480d901aa02bc4b541bb85a203620bbc0170cf618020b8c04105b1056633c84aa828b13dc74441218962024a08fc4ad012504663158232821f059429f410b8e26108a084c2530e4e20ea083cdeb2202387a081cded1bd20f4c6f140fb8806246420340f585be19ac1bc40d1883e108480f40c59f06225482140b580621d42054c0ff0c2d02161a7809280ff41a403f8e451bee3cc47a58f3701f2131203fc4771c2a40c428a901f0bb6015c12e40238e561a34114800b004616d42f0869d0d4617941cf8faf074a036c1b0835f00fe021405480b504220424167871d0e26125205ac08502aa08a405a85c1017e005c16a8321143e3b246d481e8815308a415b8107021e17341c040238e261c74393802303c21cac04580c501a20f1c16880a8818b031408a924f08f90316062871d004607840f182b705261cac16780d101b6026432940db9f5e017a068c68d04521b9c173923f04b20e7c01c84f30c6e0b7a062c02303c2078c14987270e560f1c16a871d015302641ed40238e4e1a34395802307060e041af86f903fa0eec0548859000d02a6395868d00460e041c1835f03fa0eec16880170e8a1be408c84db00160c141af81fd25de42bc36383750132061439c879102b2239413d8ec90ede18241b783e3014b1c945c6402380461cac11480e901ce02940548105020616e416880c5073e0d8419093bf2312108a062c6e708f902a6052872b059d02960f680170046002c395868d014a04c487d835d255a02a4062869f0dce0e6c50f8a4902ee3b22062c68d01ce1aac0498569018902a634681ed0e56029487d832f0022002c0f980da814b039c0f98297068a0e7c1b0871d0405008e00b872b0d1a03440118f01073e0b8c052876d0dbe27c4101402380161974395835d0152416c045856f0d3e0e943ee827b08d60a8401180cb89ba24d2011c0230fae04fc0a240a981a20d7c05283610e560b3c05482030eda032a068c72b0652002c16880d10092036a068c00b0e560b44346813106ba1974065869f0dce14841cd8a1f14924bbc7648b0521f61a4a065c68d0a6a1aaa062c3610e3a0de40a540bf803e0c8414d403986c20da413b4037903600442f840038006075a014c00301e9002e0058038802b09fc13d865305d1002e00e803705de06d401583fd05a21c4c38e8375006e15cc005801500360b7c4e789d30d6206ec5608875108e165c8918356802b0d1400a400b836a00ac1fe896b006e009416c80d103720704268800b04f608d401482d10e2615d42d985bd0b7e0a6c1fd83211e0242dc05f86290ca5002e0da802b07fa0b640e081b90e261c7426880370c06002c11f88a905720ebc00d4039a71e00de01b8039020a03140658215039207141cb8021081e0e0c47840398e5600e401b846d20e622f201cc0370ada00e497a86490e4e01f60a58092807300e40e380210aea00dc0038107021500e601b856d0aea022c97a92ef117a192403e83fd01261ce41f78147091100de40980cb103e00e401b80c50ada126201bc093006e1c9c55d40b5820609ea01cc2150fb500de10a87db0ae6204c067877480471f6c98740058bc223fc1f440038782000c23283c1000a008c6b88d23068200da002c0390782047c0118dd11a4600146e380b5006d0016011800501f633f2002c1710a4604840028d2b1bad05c643587f3067a1f046ad90bf0d2a0d348f58d348007000c6d3411f99860f0400184671b4d02d629287f910d500e60018da70782117c6ca4005881a202c1f64003800a371c1e0868b016a05c401c8d4d0242000c6eb4039823e02d42af80390b3a41d43f98523087217546e8417181f6008a08fc11f004601040028dc7246233f208fc0b5007200140118dc70782374422385111006148c40781210006123c6eb85a71a8d03ee0239230807300e4221817101f60f4423a808b059103ee0b88dd7023e1384011858b0b0e161405780cf01f613ec2a88c71150a143c188411f82e200141e78dcd039a32fc2278803101e047c6d6848f03ce350a08fc023023e17aa0e6c00508e20f3a0b8c3c108e200e41e081711b2a176429180050a72157c21c87f320ea)) (q (ReplayFast.packedGroup 6 0x6c16f800d022a13ec0ea8772801b002402380ed0096072c007866506a2032400d82df0eae00ac2a780b70022016402181390362048402f8239001203b402580470cca00ac05b8043001a0444838811e82431e2c4e983750c1209c41708b8727710326076804b008e00240158665016e010c1b286c50d92032413d861b221601f2064c3a5001101664aa85c5123500260768047019200240768047016e010c02580110b7e1b244aa836d0bf618ca004c0590011044e060802c80b3011c076801112a1002600480b702261b046a44009816e03b4021804b008e004c007827f0c3a186c00d800901920b4c02c863d00f9016616c82d306a21c3c0c18772801303b402380090016153c02c851e801302dc021827f0c36187412280ed008e003c0aa80c9001204842b787d28243246c17f9323037d047e45980928223222403e40b7816e0e7c088861d0086044402582bb08f102de05b8110822703b4023854505b104461ce80ef822e00b205bc00d008609fc05b827681db4e3c0c280ef002e03b40a786c70086011c09c81150e72136c27d861d08ca1de4469878f082e11545c28b8d23aa06545b740ff802e1cf2077c0ed030a010c025804704f64e3c08a853309ee199c23c40eda71e03b40c28043008e4bbc0aa821500161eb435486e7075d03b60c2804304fe00b40c280170c3a234a068c28f078500d64a48e3f006a3a4a059c2df03de43b2046c64502f101de0c591da808b01dc764846308da022c2378045202240647939009007617b411d82452212278a03bc53b00eb011440d406b8c4e08ca02ac15502bd00c6469802d8062382c045938f0062382c0458093005a00c4705877700aa3f84236804508de11047f8857100ee3fec25884a31cd238847f64055805a01540578ffa80ab10bc0188e0b0c82129c12093e71fda028c03a82ca805b00940188e0b005a11c423684fd1fc201dc7fd809327ce129c0208fed0986028c1658445039206e40e083971d823f6411a83f3081e05cc19d8fa8805b3fc402a82ad00ee00b41208092805b015403b8ffb1ff23fc4012829d0062382c3bb80450882118c7f4802d011a03bc269865101da01ac685408d8062382c2318fe9008a015403b8ffb1ff23fc414e8e21014601ac041800680d7009433b80311c1605340468ec1048a04d478d402d80aa00b47348ff101fa01547fc867f002e26fc7f8805500ee034202ac0311c1601542378fe080ab00c4705808b271e00c470580551ff6022c0574055823e3fc2018c07100d6096c00b8031009e01540848ff080ab00c47f080171e3601c412d83e70f7a1fec2ee84db10ae172c488403180aa3fe40388030809f3f847fd890b119a148c36184a7009e03fc7f6406b80d602cc064c1090a3d01ae73480551ff23fec03593e700e205f2059c0551ff201c40648ffb099202ca064c0551ff2024c73490c91fda12942358a1281673fc4409817680ab044430480b31ff601c408980c9022601547ad860900e219d2089c60900e209fa088cff100aa3d6c30480711e3609fc36889fb1fd102ce304807109ae182403b40558bde005c02a8ffb0ba6484c42e87bf01663c6a02acf1b045a1824038855300aa175c12e80f3015d03fe0998445073103267fc8185053a382c78d909d0f721dec22f811d1fd101de01680ae8063032426d8e0b08c23fa402b8f1b0062096c07f81a300ee16a42ed87871ff641d422584b5096e3fb412685eb022903460908ffa819311ac7f8406b88d604847f8404f805a022c70580f308ca042427b846b1fd23fec7f080570066013c73493e709b20a243fe82450f2a061414e831524ba1ffc7c5404f805a11ac7f081091ff617640458e0b08ca3fa402b80d109ee03cc04984a71fda19cc744907d20920a4c3108f8b0ab201ac1108ff71eb625cc128860d0be61f1c67187c30a0616c2016c02d005f022c13f402d805a022c0c28ff91c161ddc067802f1fe211f40648ffb059a079c04882fb00423f6490b8f1b0cfe1f444cf85d7009e0a648ae843681933fc433b808b030a033c705877704d644f41ad8ec0805f022c0c280cf1ff2382c3bb80f309b6042427d84f71ff619e41358aa1147a2d4c5a482010b3220fc40880c908be44f47f4802f1d8103267058ff904d619e426d8479088619bc58d402d81163fe47058e69005a11f47f0810901923fea016ce691ff2204c0458e0b005a03cc084845f1ff62cac7f440c38b72044a05bc5fb0485026e05180af025d01ae06182730cae078c0f5806b06ce029a035c0c303c609cc0f9806b0cae0444122861d01360024393865e81370914057800880d701ac32b812503b501ae32b822500d6026c2bb90af03b5026e061824500d6195c0f981e3024e48f405b90a7215e16bc29180170136099c00583e0824f195c0ed40c380d64542055c56f0ac606dc048812708ae14d40558a2b0ee215c435086990d7e2d14012852d03da0fa42a58465043607ac04986230322077c20181a50376132a055c52d0156421c29c81e8815707740938563036e030c5c980ab058a19242d083e48187049c0ee846508ce054429a809103fa024c1088523242e15c406c829d121608a42c980c284530d047984211873e080e296908683fb14d4048807c83db178c05582c50c920f9204ac03f012900f601e803b1be907762969087073e) (ReplayFast.packedGroup 6 0x5a20b7c10f01a60b3c0b5815f0a3623c2087c74d04e209d4122812f01a60b4414e802102d61b9c2f0816f02be0bec4a281730a461014049810f0f020e2a0b9c8fd236606f20b7c74d0c2a034c0b585e102de04bc4b582cf05a200840b983e9051e4584685929711e105ce346853911e105be069816b0dce178485b815511e1034e069816b0e56101a0a6c0090425034e373839f0bc202d41d2827102de0b1c30a816b02e60dcc0f581e301a605ec00d814c81a7172401280d30fba17d40ea41738dce1cfc3a5872b017105be2f0812f0dce05ac1cf81f9074a09c499a80b511061cac2a2804d0d4e1f94343861e82d71b9c9f1874d00161dcc00d80b882d3273c4e98281277100f601e8e9282bf008c3a74151903a0bb2099c52d0265053e0238dba80ef062c1c4820507c6058c189835908361cbc398821d00ed05360ea8402815f3e9c43e40a18e0a1aa204dc42d06560c02048c3f921f900ae08480ae800f022c0a7802b000e024430e93e301b2150c395808b08de11c40a7802b029a001c13a80910c3a186c9f180d921fe0b2c04d80a1013e150c012815102be0bac05a836c82bf14341d086cc82a3100c532832307890536020806304e617fa048c0910057022c0a7814d03ce054401580d882a30534045800b049d05360a8814f08e20534045938f012611bc0af848d21fd057e0518aba82a305440a7808b014243fc0058471029a11bc00382450d52005c291840482a31874003414f81160b242388150829b022c23882ad08d205340a78151812611bc1a7414d804a02bc0a689dc829f11c404582ad08d2009400380830c3618540cb8d6b1a1602bc00f81c9091a0604325832680970bbc59c814f02a2012c266415182be0b7451e414f947a012c2668765056a2a82025ca2b02a200b45a98151009605a45a5404b830a1dac51e820b11de053c5a8804b0b3e212c34f87ef23f62d620b4ca3d10c24f14550815f80162d620a8c3891479012e2ca84db0096267a0a7ca3d14562d4c0c2800706ea448c3f8884307961e7c1d4816906b505362da85c50c620eda09dc9c3176a0bcc4f04139a61a13a41c8412f82120b22093c6790243005c037411f844604fc1784119915e3f62084c109023e048408c850b20e604240458115002e1ce426393b28243042404581e722ce14d4330411f8cfa078208cc7270c9e09f2080c747002903e608c8ba280df026408c8ba300de292c5c58101173e1b2c08f80c501f21dbc16f86f907fe048207cc06f1716047c06286c702022e7c52580f9174e2ea4203830f03b247245d0411f9716292c07c8ba700160b745d441019716292c10580f9174e1ad41d68101023d03e60c2806f14960e6c5c58389005901be08c8ba301f215cc0378b8b14960314090c56f03b101be5c583cb02322e8c07c85730d8e1dbc0908375013208141ff86f905be15bc2b28b9d174205240d587a30f4a20d43f4841b00de1cbc5d385550d7e2e7a07ccb8b175204645d180f90ace2e843768bc7149503e607c89bf024204645d18a2b073d03e63638b750242292c0b18ba906ea2e2c3af93870fd61e7c1d580f9109904865c58b7514960dfc016411994962e2c1c48118823f047c36341198fe2046497b411f80162ea208cc7f100160312088c29f0865043e28c85d1201e128480340fb8aaa1cd408740ed8e2615ea068c41d0181032690291170b3503161f186c680ef0f5c03b403589de00d205bc70101a100de2988036816b1cac964408f807e02d2035c01f0d09017e2f4863e80bb129c1304059844e0642027c84310821e7c3d2817f03a606a2025c08b01d645240b5816f0185004e009804381160b2a009c0070116493c00990ff04ea0364238809a8027022c87f80a101b2004c015d281030d004e00380130116493c87f80a1011e036414e8245008609bc04985e70056413c7d28f85095e18ac11984672081010e7fe85e7012500ae2f3904f094240ca009c02b011643fc05080d9053a004c00380930086061c0578513157609bc12284670bae18248de871704561edc3dc87c10ef6138c06240438116036414e8013000e09140219281009d010e87f80a1030e0362015c08b21fe0364009800709b6026c04984db014209141378187015e144c015803f04be08ec2f787968057010c2518f6d00563b5a021cecf00563d92009c08b0026010c3128007048a036487f829d011e0284231846d009600b481d8f9f04de08cc7bd404b8946024a021c4630116004c01690ff0142023c06c80af053a001c122826f039a144c2368043207e3dcc76f802b8bde00aa021c5ed008604647d0802b1d5d010e7bf8ea5005700ec11d4013800e091400984630116036487f829d015e028481c8fef1f3a09bc0e68f790a26017416d8ee300760622009c4630082004c050808b01a9004e009808b01b1004e045829d000e43fc047801308da09147f58f9b206a09bc31382331ee9004e87f808f053a19042eb8007048a19dc016826f05a2144c00981cf026a1edc7b7813b1f31004e7568ed900d63a82008c34104a9003634c818e801303b40258009005603b4023854f002203b402382d305b2002405b800d07361b04021804b0026003c07d83510eba0bbc08a84f7093a0ecc2bc4011801a002c34f8154801b00241d280c90012011c076804b0396003c33283510086))) (q (q (ReplayFast.packedGroup 6 0x914007800d005e40a4067829d002a164c2918154800301340458005048a0034017902901e60a749d980010f121ee41f38f40809b00bc01bc08b001a11f2017d24f001d0076006808b05f6031c066800508f609ec15980630c0a06b41214015801a3d02007c08b022a003600e800f001a1b84360861d01dd003600e874b001a1cfc05c800f803a1d2c3a3808b002a00740458037011a0034007808b003a00dc1348097009613ec2ab86b109b6030426686e920de364c43a8a9d0bfa2cda007c02f003a1d2c3a3873f00b6042400784fb0116136c10a80cf27564c8c9779335059e0b4c07380e9072a0f2c1fb8d571492071c026862d05060f6c36080d120c609b201bc74b0e8e1b7c00a83a4805f022c006801d0d1e14b43a587470d521c2c36f86c1002a03ba00ec00f0212007403e805b003a042427b907d05a5007602d801d058e00340678403020a043427d808b0afa05740cf842b052601ec1c1401d80b6033c00684fb003a15f402d80cf001a06940868105005e067c460829306be0e0a00ec093003a003c084814511e500be02d80cf001a0694045819f11820a4c58882770492025a00ec05b020a033c086814d001a042427d808b09b6007404e802f05a20a3c19f8345034a1f8c08c80bc805f003404e85c5020a016c067810d0212003c01786e507360c9415f80b7034a23cc049402f801a027400e808b08510076006809d0b8a16f402d80c7019a0434082810901160b4432583450c6e07bc1c0827f06d608f2006c00d000a003c045801d08f200bc15d839c805f003400e8005001e022c23c86df0046016c1cd805313f601ec1b9401d801a0e9400d810b001a0e9400d800501160402006c01d001a044a00ec00d00b6007434f8155006e00bc3a5800d00b604240458117280a1cac314807b05a22694068402f801a00bc046c6c101dd00be02d801d0d3e1db427d82df0dee03b2006c00d005d01ee0b6812a80b7016c084800f09f6022c26d8017013201bc39c800b0ef2083436387910ece024c2cf88410f4a104403d8b790df202340538b6f11ca2e3443c93fd01620f2c97790fb21fa1bec0119062814f005c037873909f61de402d800b0d8e024c03d84db0ece08342cf88430f3e06540ad8b8d0d3e0fba046c8d306f623945b7407b87121bba02dc093001e13ec04584db002e03fc3bc806f0e720f741068645228213dc5af8b810cda03948f190a303e900de08f8ec0801f14d4046805b0dca022c22f85e909ee13ec40d905b001e4bbc99182f900f600dc183800b0875016e83985e9021211ac045853520b641a49f082cf117a016c037408d88d6022c26b809320e617a427b810908d6196c134804b0a6a416c16782d30bee41f40ac8354810f14d42c0406d8ba641ec272406380c601b423d40098012150203fc2fb014d0086045802080cb249c8ee90de80a329ac02882f50221016e0a093ea8007148c004815502ae46dc31c800b024a05d400180652772059402d813d139e085c04384f50979016e1ba805b099d019600185230012055c09280650831000e2918155001605d431c800913a61d6403f81ff041e082c1048087138a27bc336856713d6000c0db93b880ff148c0aa800b02ea274c3ac8065028e24ac88f89c1210e4ee2032c009245d012609d8bb3069604ec6034047866e3c7a019c341066a3aea010c00504ed0036235847108ca001400680210dc61b74309861d030a00ac12d807f05a6052c98c80b2801b00140198049008e070c0d980210dc61b74309861d030a00ac16880b3001a46dc18f4049804200cc005800508e218740c2802b019e00b412d804b104e024c0468302806711ac2388465000a00b42f080210dba184c30e8185053a00ac032825b00663854711859300c2129c2918e17031a04cc0834033830a0a74015825b005a146c05283e70f7a1a0c3fd8049081a00cc1a08edc806717742c9802d216a03cc0128032814b0d047694065804218740c2802b08d63cc47a58093094e3cec3d880a30ab62262010c005004200b2024d0430a7a3bba019c52306823b842dd87b1014603d2010c0210bf611ac2388465000a178412d9111025e012496486a90a46005c0528df71e6e3d2c79880330bb210e43fe878d0a7a14e403240a5802e164c0914049a61a299406f8237044a002c00b82f711a6267439582d905a225ac066851b0b720414086840f09be066c0d088f08043001432c80c0800b012406986e70bc207e407c82cf249e001427d80a50c2a0c22002c0490dce178400284f50b420e9400d81510ade02e2002c0d3025e03e416882cf249e02c4373804903f211d4221816b06ea18240b089d30f161b5c43a87a910661e8491193b9000a02ac4d8843103a62d92002c0490bc21b9c06981f908ea17e43c5844313a618241ba86d710ea20cc91193b90612006c01085a5000a18ec18682de81f307e407c846b271e493c08a40f9830a18542f086e703f201249c780a589f642a427c90db043211d447e873f043e0b941f8404981a604bc024801701f24e3c0af80a50cf63d2c7e7833920350296373816b0092005c07c86090d8e0dd404987390ef21bbc052404981a600840b5812f059e25ac3a6827504e2043c024907301aa057c235846111fa0bec904924b026e16e2087c10f08ca05ac373816f09b60dd42ab839f23aa) (ReplayFast.packedGroup 6 0x39cc889400f80421a5c34e8055011619a4047800b01d2026c0a383e3002a00dc98780ef00c6013c3b38599262a0394421883f0062478c41588110886149c25c84ff08fe39cc6df801d001d00860058087004a0f8c01040878016021c51682f71441021e1f18a7307c6008417b8a5080ef04c41968f0101ee0b8a02ac69d0e261db432988150e56002c02a80c5079a0f8c0438077157d0156389876d05be1af432988150e561a5c34e869f0016031c152815500aa29ac1998eb6811f1a7c0594087902a0b7c209828f0171020629180a080f70714067401d8a02007203bc377005900264b5800880af01ec009812f01d900f604a808f0079004e0e4801280531b3c3074013816e033c03d924f00ae0fe40028029010209ec0218012805301ec02b80cf016e02c400280e907f201240c583cb06ea00a400d839f01d6025c09f81a70f4e1e7c0ea83650d9609ec2c88098805304bc1ba839b012e02d409f831302c601dc75d8eb9005219e401b405780ae010492780b701820f2c2018105016209c4379837501b620e404b80e901aa023409f8759061e06bc1d58b091861015e92780b7019e01ec0608087014e01f404f80a3080602bc083826f04e2015c381857f0a5a421c1df410780260416002827a8027024c097837500263a5404b813f01d102be1e580b106ea026407489c7012d015e201819d015e4282000c00100ad0036006862c8203003422c40038002000a024c001009103fe000845a8137000404d40d78002035a07cc00103ad03de00093b481eb00040e640f3801a15da077c00108b903b6000854281d700040d840e980020582073c001099d037e000820e81bb00041ab40d9800206fa06ac00102e9034e00090fe81a300340f240cf8002280a066c00109cd032e00082ac819300042c740c780024e3a061c00d02a503060008ca6817b00046b540b9801a190a05bc00105dd02d600089c0816700044d840ab80022762053c00124b1026600093b8812f00043c540918002273a046c00113a5022e00685c6810f0004685407f801a103a03ec00101a901ee00080d880c700044e2404f80022792023c001141900de00089ee806300044eb402580022632011c00113f100860008994803b00044f44015800227b2007c00113d500360128001800228ac0064001801a00042b9807c801b003404581150002085406780628003026400a808d008e00c4045800500fe04bc000800d0166003c17d801d010e008c351869b01220e2c15e871f004208942e3840a803b0074053804f00fe323464c8af9075a30ca007c099001e00dc3518086801f003400a804701d6003c3a98097009e01fc09786890d361a34433891502363b24795833d1f6900de00a8031001a0014007848302864b8401b4047803a0e7c018401d802a00c4045808d000a003c006803720e614c423d845300f60074241401580fe00049878031011a003c06580a701620dd400a839b008e2b045f540158062001400a925f0116008404640a780fe013c52b407b8062003403d404f811600c400283750002003404c80ab009e024c27488c3145a11ec22980b3040e29cc547876b019201ec54a404f815602cc053804f0002024c27480b51925029e02780ab013200c40458005001a11ec22980a7016e02e405e80f7183902f6018808b011a0014007812f001a0f5434f819920e614c415e801d080d02e6018807f06ea318c34f8930816f013c055803101160014006847b08a6029c00084e9016a03dc61c40b5811a022c007800d249e0f52053c0ab013200c4000800d012613a446c8afd00f7054c36f86e50d421a6403d404f8156022c018800506ea0004006804f012613a423d80b30886029c57a404f841a00c400780b106ea166c09f804e816700c40458005001a26ca055c07f00021f5c065800f0162212498740a78ec607ea04cc031000a003c95d8036812f00c400288b9006d02360468031011600340028a4913f611ea043c07f0062022c0068005010e11f2031c00101160034031408d8002012c04684e90125023603f800f009602c459b8a3b153e1da41d5407f801a46d4006816700fb00c4045800d000a1c84354407b864a050a031c8fd05f6005c13282b0808f0d242404031811600b4018835316d607c2018c031008e0004031891f09d2012c045825a80c7022c5b5404782720002018c00f00c6011c10c808b001a2d148da803104fe45d4063807f118a08bc89c4031802e003410c8b450061018e02382190116003417d89fb071e0052023c02d00c610540068167164e438439f9405008d018e0458400808f022c006836d06e205b409680c28067232c019804680af05844d8804902924372017c6770c1e174c32640158116003423d4001802a01f42ed800f00f600bc09780630002022c00680f3011a025c70d812704ba015c81e88a500a5025e000808b00420612046c0010f3901f6097800d20a501ee002802f801a022c08a807b048a01f401780010116003400b810927660c2c0a78aba80fb000439c407b80020612031c0010241016e2f480b480a70e8c773404d870e0b4c1468d088043008413d4001811600040068e18800300bc0068093000240a4045810901e60a7423a804d0e2227ec2ee88730e450136026800d011600bc23a85f90002003c063855b01ba226421a40018002)) (q (ReplayFast.packedGroup 6 0x2dc002800704fe0224015802d001a002489590ed2696000404b80e7055602441c4823901ba030c00780cd0522012400e80270021001e0018699000a1a8405b8009001a00ac01682d301ce08e488583630125001605b801304f60054003800d0056024c06480b3000a00c400f401580061b7c372800d00561994049834f02964c6414a8d568027003400180b707360abc1df4007801a000c003847d08e60054007801300b2008c22980ca802700ac00982d0802b00ac0424007800602dc26d8375001a00ac36f8001000e004c168896b00b2005403881710046040404b809101320f74981400780061b7c006802b0cca001c02c40158c6609ea003c09302964c640039255055e181a006c003001a17a430c8001085e02dc29a86ad0d7623fc213875701be032405985290121003629a80750a6a000c00085e90f5a02dc13d839b09a9000e06c8002801309e405b4003805a002400180090017032400c4009805e002c006802b12d60b4416c8523053a0084069856b1ade005c00d800900ba0052010c0db11e10036015896b05b20e941cf843f087a03d4010807f006a4b2406882370019002e009800b074a0e7c01582d30126052c29680ad000e35bc2ae8925010602242e7887a80170e9421e8025001615c435387730e51009604b80e9027e0062011c57100ad00160028e94803f00144b6401b800a4cf200cc0051d2d005e0028f30802b001479d4011800a3c9a007c0051e8100267a58005800a02da003c47924aa11f2002c005000e010c13f4005801e00440028009005e064a008c02f002e004c002800f025e0914004837d002a07dc00840178a6e003c0218009271500560049382802300241c9400f802201ec007800911e1004600782cf018d003e304800f000e11e4221827b06ea497c15d8365012e023400d81d501aa1aa43ac81fb04060262007c537002604bc008833d001e005c12280071bba4ad43dc877b006a18242eb812f06ea01e400a8edf0cf200a44414015800e09ec097837524be117c15d90871b5202a404b808d008e02ac0fd4011801e005c12280071bba4ad43dc877b0c12002444186cf05760e1430786791f7d003e0048007008237aa004c0b7001e010c003827f04f6004496580bd2596006400f800906ba491c09782d1077a2dcc121865300420e32008c0c70086001c13f827b06ba04bc0264009816e00240088015000e041200ac52306ba16dc85b80010db1004600a8129025e004442a8024802b00240028007007a005c1228009025e004413d87f5114a08ac3dc85930ef600541a181031d9a3b5c08e8ed4802b001c7089019200e04747ff4009816e0044003827f025e09dc2fd868d0f6a00e496980330012031a008c0b7001f003c002800704f60fd406d8005000e09ec965801906ba1b94151400f816e1cac346800704fe003c89c4007800e01ec0114007800e005c0088043025e01141a1846d1b5201bc92782ce8023001c008802d000a005480c83431dd900560038011005a04bc00b8067006e005433c803b007e0f9c2c987b90ef6183c03686cf010100ee0978007002200b47698037800a1fd4003801700ce0d0c0e787b90ef6406c33c804b017609bc7af4033802200b2011c12f004a001e00385370066004c011403580be00042494023800e00cc01a812f008611b423180371b5200ec7198ef100a603f40e880228077010c0978da900ce175c01d8e31211e0bf43dc879b1db500ee71a8ee911f23b7a01bc12f00860cf401b8e5b1fa210940494037867a00ec00b80670bae4ad43dc877b006e19e40258135017609bc7a940379f9232c47df4035825e016c2908051248d00ce016833506823adc003872b0c8d00560978eee800f00bc00a8013016e005c033812f000e005400280350fea08ac3dc877b0066164c291826f006e1b3c9f04037802e019c23b8035025e1fd411587b90ef600dc233804e80671fd403388dd06fa19e402580bb04de224a00ac007025e019c016803300aa0cd41a0806103ee170c00a8e28800f1474097801700ce018c2c98523000e004c39580650d51001e00b806700c6001c1f387b90ef6164c291802d06821cac35486cf00d2183c77640698682001c09793ea80c701a4009806280d3018c395812f00ca02740028069024224643328951017e491a034c12f0d01019629086e50dbe491c1da89190929018e052802c80ab03c401640518762004c07c404f8e2e43cc9c240498d820e6c969806b01e5010e05b861d01b200140164041867a381201bc67100d2091c03940158082072400a40318ab2028c929804324b618f418e80d6805f26e40e2812f0a9e031a001c0b30006025a012c2d9018d00860da80fe803b03541ec8048802b028c03e400f8c3a02da000c0010e561a7c00581551d92002c34f80508003000434e869700aa022c2b282c5011e00840a3800b0d3e0554393872b0d9e1c1405b8245001e00141cd8eef1dda3b8400a8ee50b4601dc47840158c4a128c017400f80aa000405b874b084d000600780210016026c04781470d2e1a7402a808b0cd21cac34f80e907c60f5c98780910b32210c41f879f106220ac408883502b6149c27f800117862ecc5d58bb900ca038c23f84431ce636fc5df80fb1779000627f8599107e20440aa80e105ee000405a8c270976300c221847f1b7e) (ReplayFast.packedGroup 0 0x18e010c017800b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28848 : (runProg 6 (evenMask 217) (s28848,get4 s28848 0) p28848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h24 h26 h44 h76 h82 h87 h88 h90 h96 h100 h102 h108 h110 h120 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28848 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,Z7689,(R u1 Z3 1)⟩,⟨(R u15 Z759 15),Z4879,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5654 u96 96) u102 102),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2634 113),(R (R Z6774 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3875,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1023,(R (R Z5027 u76 76) u102 102),Z1023,Z1023⟩,⟨Z1873,(R Z5840 u120 120),Z1873,Z1873⟩,⟨Z2880,(R (R Z7011 u44 44) u108 108),Z2880,Z2880⟩⟩,⟨⟨Z375,(R Z4278 u102 102),Z375,Z375⟩,⟨(R u24 Z1198 24),(R Z5193 u87 87),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2084,Z6158,Z2084,Z2084⟩,⟨(R u127 Z3165 127),(R Z7186 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4710 u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1401,(R Z5365 u96 96),Z1401,Z1401⟩,⟨(R u110 (R Z2400 u102 102) 110),Z6527,(R u110 (R Z2400 u102 102) 110),(R u110 (R Z2400 u102 102) 110)⟩,⟨Z3325,(R (R Z7389 u44 44) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3694,Z7741,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4906 u76 76) u87 87),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5726 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,(R (R Z6875 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z226 65),(R Z4007 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1078 24),(R Z5070 u120 120),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z1925,Z5911,Z1925,Z1925⟩,⟨(R u122 Z3005 122),Z7060,(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4364 u87 87),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1273,(R Z5236 u96 96),Z1273,Z1273⟩,⟨Z2134,(R (R (R Z6214 u44 44) u82 82) u108 108),Z2134,Z2134⟩,⟨(R u110 Z3217 110),(R Z7238 u82 82),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z669,(R Z4757 u96 96),Z669,Z669⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5409 u120 120),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u110 Z2494 110),Z6563,(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨Z3437,Z7472,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R (R Z7788 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z967,(R Z4936 u76 76),Z967,Z967⟩,⟨(R Z1763 u102 102),(R Z5791 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2753,(R Z6909 u82 82),Z2753,Z2753⟩⟩,⟨⟨Z272,(R Z4106 u76 76),Z272,Z272⟩,⟨Z1094,Z5125,Z1094,Z1094⟩,⟨Z2006,(R (R Z6010 u44 44) u108 108),Z2006,Z2006⟩,⟨(R u127 Z3051 127),(R (R Z7113 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z472,(R Z4528 u96 96),Z472,Z472⟩,⟨(R u26 Z1302 26),(R Z5281 u102 102),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2214 u44 44),Z6311,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3250 127),(R (R (R Z7273 u44 44) u82 82) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u110 Z712 110),(R Z4800 u87 87),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1494,(R (R Z5460 u87 87) u96 96),Z1494,Z1494⟩,⟨(R u113 Z2532 113),(R (R Z6635 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3498,(R (R Z7607 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z984,(R Z4986 u76 76),Z984,Z984⟩,⟨(R u100 Z1847 100),(R Z5813 u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2802 u102 102) u120 120),Z6972,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4196 u87 87),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1136 24),(R (R Z5162 u102 102) u120 120),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2034,Z6091,Z2034,Z2034⟩,⟨Z3106,(R (R Z7147 u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z517 15),(R Z4606 u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1371,(R (R Z5318 u87 87) u102 102),Z1371,Z1371⟩,⟨Z2347,Z6442,Z2347,Z2347⟩,⟨(R u63 Z3269 63),Z7350,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4846 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u26 Z1511 26),(R Z5493 u87 87),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6719,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3593,(R (R Z7647 u44 44) u108 108),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3651,(R (R Z7700 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R u15 Z763 15),Z4889,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1553,(R Z5661 u96 96),Z1553,Z1553⟩,⟨Z2647,Z6822,Z2647,Z2647⟩⟩,⟨⟨(R u100 Z183 100),Z3880,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1046,(R (R Z5039 u76 76) u120 120),Z1046,Z1046⟩,⟨Z1892,Z5855,Z1892,Z1892⟩,⟨(R u122 (R u113 Z2943 113) 122),Z7020,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z390,(R Z4301 u120 120),Z390,Z390⟩,⟨(R u24 Z1202 24),(R Z5205 u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2105,(R Z6174 u82 82),Z2105,Z2105⟩,⟨(R Z3199 u58 58),(R (R (R Z7197 u44 44) u82 82) u108 108),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4724 u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u26 Z1406 26),(R Z5369 u96 96),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6539,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3352,Z7423,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,(R (R Z7749 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4915 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5735 u96 96) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2713 49),Z6888,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4038 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1082,(R Z5077 u96 96),Z1082,Z1082⟩,⟨Z1931,Z5959,Z1931,Z1931⟩,⟨(R u122 (R Z3014 u90 90) 122),Z7071,(R u122 (R Z3014 u90 90) 122),(R u122 (R Z3014 u90 90) 122)⟩⟩,⟨⟨(R u65 Z440 65),Z4454,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1282 u90 90),Z5246,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6223 u82 82),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u122 Z3221 122),(R Z7245 u82 82),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4765 u120 120),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1452,(R Z5416 u120 120),Z1452,Z1452⟩,⟨(R u49 Z2509 49),(R (R Z6584 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3456,(R (R Z7573 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,Z7801,(R u65 Z68 65)⟩,⟨Z972,(R Z4945 u76 76),Z972,Z972⟩,⟨(R Z1787 u36 36),(R Z5795 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2769,(R Z6915 u82 82),Z2769,Z2769⟩⟩,⟨⟨Z281,Z4126,Z281,Z281⟩,⟨Z1111,(R Z5135 u120 120),Z1111,Z1111⟩,⟨Z2013,Z6030,Z2013,Z2013⟩,⟨(R u127 Z3062 127),(R (R Z7123 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4536 u96 96),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R u26 Z1312 26) u58 58),(R Z5289 u120 120),(R (R u26 Z1312 26) u58 58),(R (R u26 Z1312 26) u58 58)⟩,⟨(R Z2237 u108 108),(R (R Z6332 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3254 127),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u110 Z717 110),(R Z4806 u87 87),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1499,(R (R Z5473 u87 87) u102 102),Z1499,Z1499⟩,⟨(R u113 Z2536 113),(R (R Z6656 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3506,Z7616,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z988 24),(R (R (R Z5003 u76 76) u96 96) u102 102),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u100 Z1854 100),Z5819,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2806,(R (R Z6977 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z331 79),(R Z4212 u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1185 24),Z5168,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2044,Z6108,Z2044,Z2044⟩,⟨Z3115,Z7156,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z550 79),Z4622,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1382,(R (R Z5324 u87 87) u120 120),Z1382,Z1382⟩,⟨(R u110 Z2380 110),Z6455,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u63 Z3273 63),(R (R Z7357 u44 44) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4853 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1515,(R Z5504 u87 87),Z1515,Z1515⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6738,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3615,(R (R Z7655 u44 44) u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R (R Z7713 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u15 Z767 15),Z4894,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5717 u96 96) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2673 u36 36),(R (R Z6834 u44 44) u108 108),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u1 Z195 1),Z3978,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1059,(R (R Z5051 u76 76) u120 120),Z1059,Z1059⟩,⟨Z1911,Z5859,Z1911,Z1911⟩,⟨(R u113 Z2953 113),(R Z7041 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4322 u87 87),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1235,(R (R Z5213 u87 87) u102 102),Z1235,Z1235⟩,⟨Z2112,(R Z6192 u82 82),Z2112,Z2112⟩,⟨(R u122 Z3208 122),(R Z7224 u82 82),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4736 u76 76) u87 87),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1410 26),(R Z5382 u102 102),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6547,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3375,Z7445,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R (R Z7761 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z938,(R (R Z4922 u76 76) u87 87),Z938,Z938⟩,⟨Z1730,(R (R Z5744 u96 96) u120 120),Z1730,Z1730⟩,⟨(R u113 Z2732 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z247,(R (R Z4062 u76 76) u87 87),Z247,Z247⟩,⟨Z1086,(R (R Z5091 u87 87) u96 96),Z1086,Z1086⟩,⟨Z1940,Z5978,Z1940,Z1940⟩,⟨Z3018,Z7095,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),(R Z4480 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1287,(R Z5260 u96 96),Z1287,Z1287⟩,⟨(R u122 Z2170 122),Z6255,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u63 Z3233 63),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z697 u46 46),(R Z4773 u96 96),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1478,(R Z5441 u87 87),Z1478,Z1478⟩,⟨(R u49 Z2524 49),(R (R Z6611 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3463,(R (R Z7583 u44 44) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,(R (R Z7824 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R u24 Z976 24),(R (R (R Z4955 u76 76) u87 87) u96 96),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u100 Z1796 100),(R Z5802 u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2776,Z6930,Z2776,Z2776⟩⟩,⟨⟨Z290,(R Z4148 u96 96),Z290,Z290⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5141 u96 96),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2024,Z6042,Z2024,Z2024⟩,⟨(R (R Z3092 u44 44) u58 58),Z7130,(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4542 u96 96) u120 120),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1349,(R Z5300 u120 120),Z1349,Z1349⟩,⟨Z2295,Z6410,Z2295,Z2295⟩,⟨(R u127 Z3260 127),Z7322,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4810 u87 87) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1503,(R (R Z5477 u87 87) u102 102),Z1503,Z1503⟩,⟨Z2541,(R (R Z6679 u44 44) u108 108),Z2541,Z2541⟩,⟨Z3536,Z7630,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨Z1005,(R (R Z5008 u76 76) u96 96),Z1005,Z1005⟩,⟨(R u100 Z1863 100),Z5828,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u127 Z2846 127),(R (R Z6987 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4244 u120 120),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u24 Z1189 24),Z5178,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R Z2051 u36 36),Z6130,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u63 Z3140 63),Z7170,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4644,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1392,Z5344,Z1392,Z1392⟩,⟨(R u110 Z2387 110),(R (R Z6475 u44 44) u108 108),(R u110 Z2387 110),(R u110 Z2387 110)⟩,⟨(R u127 Z3296 127),(R (R Z7365 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4857 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u26 Z1519 26),(R (R Z5599 u96 96) u102 102),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2609 49),(R Z6752 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3620,(R (R Z7668 u44 44) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3688,(R (R Z7724 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u79 Z793 79),(R Z4901 u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u24 Z1624 24),(R (R Z5721 u96 96) u102 102),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2688,(R (R Z6864 u44 44) u108 108),Z2688,Z2688⟩⟩,⟨⟨(R u1 Z212 1),(R Z3992 u87 87),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1074,(R Z5058 u87 87),Z1074,Z1074⟩,⟨(R Z1919 u102 102),(R Z5869 u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u122 Z2994 122),(R Z7050 u82 82),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4350 u87 87),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1242 26),(R Z5218 u87 87),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2125,(R Z6202 u82 82),Z2125,Z2125⟩,⟨(R u110 Z3213 110),(R Z7231 u82 82),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4747 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1414,(R Z5394 u120 120),Z1414,Z1414⟩,⟨(R (R Z2476 u44 44) u46 46),Z6557,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3420,Z7453,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,Z7774,(R u1 Z42 1)⟩,⟨Z952,(R Z4929 u76 76),Z952,Z952⟩,⟨(R Z1736 u36 36),(R (R Z5750 u96 96) u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6902 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z267,(R (R Z4088 u76 76) u102 102),Z267,Z267⟩,⟨(R u24 Z1090 24),(R (R Z5099 u87 87) u120 120),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2001,Z5995,Z2001,Z2001⟩,⟨(R u63 Z3037 63),Z7104,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,(R (R Z4518 u96 96) u102 102),Z459,Z459⟩,⟨(R u26 Z1293 26),(R (R Z5265 u96 96) u120 120),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u122 (R u110 Z2181 110) 122),Z6298,(R u122 (R u110 Z2181 110) 122),(R u122 (R u110 Z2181 110) 122)⟩,⟨(R u63 Z3242 63),(R Z7265 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u110 Z706 110),Z4786,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1482,(R (R Z5456 u87 87) u96 96),Z1482,Z1482⟩,⟨(R u113 Z2528 113),Z6623,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3489,Z7594,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3795,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z980,(R (R (R Z4963 u76 76) u87 87) u120 120),Z980,Z980⟩,⟨(R u100 Z1800 100),(R Z5807 u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2788,Z6944,Z2788,Z2788⟩⟩,⟨⟨(R Z297 u102 102),(R Z4178 u120 120),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z5146 u96 96),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2029,Z6070,Z2029,Z2029⟩,⟨(R Z3096 u44 44),Z7137,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4550 u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1364,(R Z5311 u120 120),Z1364,Z1364⟩,⟨(R u110 Z2326 110),(R (R Z6430 u44 44) u108 108),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3265 63),Z7336,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4832,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u26 Z1507 26),(R (R Z5485 u87 87) u120 120),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2547 49),(R (R Z6684 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3575,(R (R Z7638 u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3866,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5021 u76 76) u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5833,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u24 Z2872 24),(R (R Z6996 u44 44) u108 108),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4269 u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1193 24),(R Z5187 u120 120),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2065,Z6146,Z2065,Z2065⟩,⟨(R u127 Z3154 127),(R Z7180 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z579,Z4678,Z579,Z579⟩,⟨(R u26 Z1396 26),(R Z5352 u96 96),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u110 (R Z2396 u102 102) 110),Z6495,(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,⟨Z3319,Z7375,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4873 u102 102) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1535,(R Z5607 u96 96),Z1535,Z1535⟩,⟨(R u113 Z2623 113),(R Z6761 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3637,(R (R Z7679 u44 44) u108 108),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,Z7690,(R u1 Z4 1)⟩,⟨(R u15 Z760 15),(R Z4880 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5658 u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2635 113),Z6776,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3876,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1025,(R Z5030 u76 76),Z1025,Z1025⟩,⟨Z1879,Z5843,Z1879,Z1879⟩,⟨(R u49 Z2927 49),Z7014,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z380,(R Z4280 u102 102),Z380,Z380⟩,⟨(R u24 Z1199 24),Z5196,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2086,Z6159,Z2086,Z2086⟩,⟨(R u127 Z3166 127),(R Z7191 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4712 u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1402,(R Z5366 u96 96),Z1402,Z1402⟩,⟨Z2401,Z6534,Z2401,Z2401⟩,⟨Z3326,(R (R Z7390 u44 44) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3697,(R (R Z7743 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4908 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5727 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2705 49),(R (R Z6876 u44 44) u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4008 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1079 24),Z5072,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1927,Z5915,Z1927,Z1927⟩,⟨(R u122 Z3008 122),(R (R Z7063 u44 44) u108 108),(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4366 u87 87),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1274,Z5239,Z1274,Z1274⟩,⟨Z2136,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2136,Z2136⟩,⟨Z3218,(R Z7240 u82 82),Z3218,Z3218⟩⟩,⟨⟨Z671,Z4760,Z671,Z671⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5412 u120 120),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u110 Z2495 110),Z6564,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3451,(R (R Z7481 u44 44) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R (R Z7789 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R Z969 u87 87),(R (R Z4937 u76 76) u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1765,(R Z5792 u102 102),Z1765,Z1765⟩,⟨Z2765,(R Z6910 u82 82),Z2765,Z2765⟩⟩,⟨⟨Z273,(R (R Z4110 u76 76) u120 120),Z273,Z273⟩,⟨Z1095,(R Z5127 u96 96),Z1095,Z1095⟩,⟨Z2007,(R (R Z6011 u44 44) u108 108),Z2007,Z2007⟩,⟨(R u127 Z3056 127),Z7115,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4530 u96 96),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u26 Z1305 26),(R (R Z5282 u102 102) u120 120),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2229,Z6327,Z2229,Z2229⟩,⟨(R u127 Z3251 127),(R Z7275 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z714,(R Z4801 u87 87),Z714,Z714⟩,⟨Z1495,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1495,Z1495⟩,⟨(R u113 Z2533 113),Z6647,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3500,Z7610,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z985,(R (R Z4988 u76 76) u120 120),Z985,Z985⟩,⟨(R u100 Z1848 100),(R (R Z5814 u102 102) u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2803 u102 102) u120 120),Z6973,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z309 15),Z4202,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1155,(R Z5164 u102 102),Z1155,Z1155⟩,⟨Z2038,Z6094,Z2038,Z2038⟩,⟨(R u122 Z3108 122),Z7150,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4608 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1375,(R Z5320 u87 87),Z1375,Z1375⟩,⟨(R u110 Z2375 110),Z6451,(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨(R u63 Z3270 63),Z7351,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4850 u96 96) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u26 Z1512 26),(R (R Z5496 u87 87) u120 120),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2570 113),(R Z6731 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3601,Z7649,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,Z7705,(R u1 Z18 1)⟩,⟨(R u15 Z764 15),Z4890,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5662 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2670 u36 36),(R (R Z6824 u44 44) u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u100 Z186 100),Z3881,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1048,(R Z5042 u76 76),Z1048,Z1048⟩,⟨Z1893,Z5856,Z1893,Z1893⟩,⟨(R u122 (R u113 Z2946 113) 122),(R (R Z7028 u44 44) u108 108),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z392,(R Z4302 u120 120),Z392,Z392⟩,⟨(R u24 Z1203 24),(R Z5209 u87 87),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2107,(R Z6182 u82 82),Z2107,Z2107⟩,⟨(R (R Z3200 u46 46) u58 58),(R Z7200 u82 82),(R (R Z3200 u46 46) u58 58),(R (R Z3200 u46 46) u58 58)⟩⟩,⟨⟨(R u15 Z621 15),Z4732,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1407 26),(R (R Z5370 u96 96) u120 120),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6542,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3357,(R (R Z7429 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3710,Z7751,Z35⟩,⟨Z887,(R Z4917 u76 76),Z887,Z887⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5738 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z6891,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4040 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1083,Z5081,Z1083,Z1083⟩,⟨Z1934,(R Z5962 u82 82),Z1934,Z1934⟩,⟨(R u122 (R Z3015 u90 90) 122),Z7072,(R u122 (R Z3015 u90 90) 122),(R u122 (R Z3015 u90 90) 122)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4458 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1283 u90 90),(R Z5247 u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u110 Z2167 110),(R Z6226 u82 82),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u122 (R u110 Z3222 110) 122),(R Z7246 u82 82),(R u122 (R u110 Z3222 110) 122),(R u122 (R u110 Z3222 110) 122)⟩⟩,⟨⟨(R Z694 u46 46),Z4766,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1464,(R (R Z5432 u87 87) u96 96),Z1464,Z1464⟩,⟨(R u49 Z2510 49),Z6595,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3458,Z7575,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R (R Z7809 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z973,(R (R Z4949 u76 76) u120 120),Z973,Z973⟩,⟨(R Z1788 u36 36),(R Z5796 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2773,Z6922,Z2773,Z2773⟩⟩,⟨⟨Z284,(R Z4130 u87 87),Z284,Z284⟩,⟨Z1112,Z5137,Z1112,Z1112⟩,⟨Z2015,Z6031,Z2015,Z2015⟩,⟨(R u127 Z3063 127),Z7125,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z481,(R Z4538 u96 96),Z481,Z481⟩,⟨(R (R u26 Z1314 26) u58 58),(R Z5295 u120 120),(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨(R Z2238 u108 108),Z6404,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3257 127),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z718,(R Z4807 u87 87),Z718,Z718⟩,⟨Z1500,(R (R Z5474 u87 87) u102 102),Z1500,Z1500⟩,⟨(R u113 Z2537 113),Z6666,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3517,(R (R Z7618 u44 44) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z989 24),(R (R Z5005 u76 76) u96 96),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u100 Z1856 100),Z5823,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u63 Z2814 63),Z6980,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4234,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1186 24),(R Z5169 u120 120),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2045,Z6110,Z2045,Z2045⟩,⟨(R Z3122 u108 108),(R (R Z7158 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4626,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1388,(R Z5325 u87 87),Z1388,Z1388⟩,⟨(R u110 Z2381 110),Z6458,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u63 Z3274 63),Z7359,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4854 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1516,(R (R Z5506 u87 87) u120 120),Z1516,Z1516⟩,⟨Z2594,(R (R Z6743 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3616,Z7660,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,Z7715,(R u65 Z22 65)⟩,⟨(R u15 Z768 15),(R Z4895 u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5718 u96 96) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u100 Z2681 100),Z6836,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u1 Z199 1),Z3982,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1070 u87 87),(R Z5052 u76 76),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1913,(R Z5860 u120 120),Z1913,Z1913⟩,⟨(R u113 Z2956 113),(R Z7043 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z401,(R (R Z4326 u87 87) u96 96),Z401,Z401⟩,⟨(R u26 Z1236 26),(R Z5214 u87 87),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2113,(R Z6194 u82 82),Z2113,Z2113⟩,⟨(R u122 (R u110 Z3209 110) 122),(R Z7225 u82 82),(R u122 (R u110 Z3209 110) 122),(R u122 (R u110 Z3209 110) 122)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4738 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1411,(R Z5386 u102 102),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6550 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3378,Z7446,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,Z7766,(R u1 Z39 1)⟩,⟨Z940,(R Z4925 u76 76),Z940,Z940⟩,⟨(R Z1733 u36 36),(R (R Z5747 u96 96) u120 120),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2733 113),Z6898,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z251,(R (R Z4078 u76 76) u96 96),Z251,Z251⟩,⟨(R u24 Z1087 24),(R (R Z5093 u87 87) u102 102),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z1943,Z5990,Z1943,Z1943⟩,⟨(R u63 Z3023 63),Z7097,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4502 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1289 26),(R Z5261 u96 96),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u122 Z2172 122),(R (R Z6274 u44 44) u108 108),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u63 Z3235 63),(R Z7254 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z702,(R Z4781 u120 120),Z702,Z702⟩,⟨Z1479,(R (R Z5443 u87 87) u96 96),Z1479,Z1479⟩,⟨(R u113 Z2525 113),(R (R Z6612 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3465,Z7585,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3774,(R (R Z7825 u44 44) u108 108),(R u1 Z90 1)⟩,⟨(R u24 Z977 24),(R (R (R Z4957 u76 76) u87 87) u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u100 Z1797 100),(R Z5803 u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2777,Z6935,Z2777,Z2777⟩⟩,⟨⟨Z294,(R Z4156 u102 102),Z294,Z294⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5142 u96 96),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2025,Z6050,Z2025,Z2025⟩,⟨(R Z3093 u58 58),(R (R Z7132 u44 44) u108 108),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4543 u96 96) u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1350,(R Z5307 u120 120),Z1350,Z1350⟩,⟨Z2312,Z6411,Z2312,Z2312⟩,⟨(R u127 Z3261 127),Z7323,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4811 u87 87),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1504,(R (R (R Z5478 u87 87) u102 102) u120 120),Z1504,Z1504⟩,⟨(R u49 Z2542 49),(R (R Z6680 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3547,Z7633,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z152,Z3861,Z152,Z152⟩,⟨Z1006,(R (R (R Z5009 u76 76) u96 96) u120 120),Z1006,Z1006⟩,⟨(R (R u100 Z1865 100) u108 108),Z5830,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u127 Z2849 127),Z6990,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,Z4250,Z353,Z353⟩,⟨(R u24 Z1190 24),Z5179,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R Z2053 u36 36),Z6131,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u127 Z3151 127),(R Z7176 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4646,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1393,Z5348,Z1393,Z1393⟩,⟨(R u110 Z2390 110),(R (R Z6476 u44 44) u108 108),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7368,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4858 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1520,(R Z5603 u96 96),Z1520,Z1520⟩,⟨(R u49 Z2610 49),(R Z6753 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3632,Z7670,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,(R (R Z7725 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4902 u120 120),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1629,(R (R (R Z5722 u96 96) u102 102) u120 120),Z1629,Z1629⟩,⟨(R u100 Z2689 100),Z6866,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3998,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1075 u87 87),Z5061,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z1920 u102 102),(R Z5870 u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u122 Z2997 122),(R Z7051 u82 82),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4354 u87 87),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1248,(R (R Z5219 u87 87) u120 120),Z1248,Z1248⟩,⟨Z2130,(R Z6203 u82 82),Z2130,Z2130⟩,⟨(R u122 Z3214 122),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4748 u76 76) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1429,Z5395,Z1429,Z1429⟩,⟨(R (R Z2477 u44 44) u46 46),Z6558,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3432,Z7461,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R (R Z7777 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R Z964 u87 87),(R Z4933 u76 76),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1737,(R (R Z5751 u96 96) u120 120),Z1737,Z1737⟩,⟨(R u113 Z2744 113),(R Z6905 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z268,(R Z4090 u76 76),Z268,Z268⟩,⟨(R u24 Z1091 24),(R Z5100 u87 87),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2002,Z5998,Z2002,Z2002⟩,⟨(R u127 Z3045 127),Z7105,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4520 u96 96) u102 102),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u26 Z1294 26),(R Z5266 u96 96),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u122 Z2182 122),Z6302,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u63 Z3247 63),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z708,Z4787,Z708,Z708⟩,⟨Z1490,(R (R Z5457 u87 87) u96 96),Z1490,Z1490⟩,⟨(R u113 Z2529 113),Z6624,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3491,Z7595,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3799,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z981 24),(R (R Z4964 u76 76) u87 87),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1808,(R (R Z5808 u102 102) u120 120),Z1808,Z1808⟩,⟨Z2797,Z6968,Z2797,Z2797⟩⟩,⟨⟨(R Z298 u102 102),Z4184,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1130 24),(R Z5147 u96 96),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2030,(R (R Z6082 u44 44) u108 108),Z2030,Z2030⟩,⟨(R (R Z3097 u44 44) u58 58),Z7138,(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4552 u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1366,(R Z5314 u87 87),Z1366,Z1366⟩,⟨(R u110 Z2329 110),(R (R Z6431 u44 44) u108 108),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3266 63),(R (R Z7338 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4835 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1508,(R Z5489 u87 87),Z1508,Z1508⟩,⟨(R u49 Z2548 49),Z6703,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3578,Z7640,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3868,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5023 u76 76) u102 102),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R u100 Z1869 100) u108 108),Z5834,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R u24 Z2875 24),Z6998,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z366,(R Z4270 u96 96),Z366,Z366⟩,⟨(R u24 Z1195 24),Z5189,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u100 Z2074 100),(R (R Z6150 u44 44) u108 108),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u127 Z3162 127),(R Z7181 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z586,Z4680,Z586,Z586⟩,⟨(R u26 Z1397 26),(R Z5360 u120 120),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u110 Z2397 110),(R (R Z6514 u44 44) u108 108),(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨Z3320,(R (R Z7378 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z755 79),(R Z4874 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1536,(R Z5621 u102 102),Z1536,Z1536⟩,⟨(R u113 Z2624 113),(R Z6762 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3639,(R (R Z7680 u44 44) u108 108),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R (R Z7692 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u15 Z761 15),Z4883,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1550 u96 96),(R Z5659 u96 96),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2636 113),(R (R Z6813 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z179,Z3878,Z179,Z179⟩,⟨Z1044,(R Z5032 u76 76),Z1044,Z1044⟩,⟨Z1880,Z5853,Z1880,Z1880⟩,⟨(R u49 Z2932 49),(R (R Z7017 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z383,Z4282,Z383,Z383⟩,⟨(R u24 Z1200 24),(R Z5197 u96 96),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2095,Z6163,Z2095,Z2095⟩,⟨Z3177,(R Z7192 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R Z591 u44 44),Z4716,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1404,(R Z5367 u96 96),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6535,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3328,Z7395,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3699,Z7745,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4910 u76 76) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5728 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),Z6881,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4016 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1080 24),(R Z5073 u87 87),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z1928,Z5954,Z1928,Z1928⟩,⟨(R u122 Z3012 122),Z7066,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4426 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1277,(R Z5244 u120 120),Z1277,Z1277⟩,⟨Z2145,(R (R (R Z6216 u44 44) u82 82) u108 108),Z2145,Z2145⟩,⟨(R u110 Z3219 110),(R Z7241 u82 82),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨Z688,Z4761,Z688,Z688⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5414,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u110 Z2496 110),(R (R Z6582 u44 44) u108 108),(R u110 Z2496 110),(R u110 Z2496 110)⟩,⟨Z3452,Z7486,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R (R Z7798 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z970,(R (R Z4941 u76 76) u96 96),Z970,Z970⟩,⟨Z1783,(R (R Z5793 u102 102) u120 120),Z1783,Z1783⟩,⟨Z2767,(R (R (R Z6912 u44 44) u82 82) u108 108),Z2767,Z2767⟩⟩,⟨⟨Z275,(R Z4116 u76 76),Z275,Z275⟩,⟨Z1096,(R Z5129 u102 102),Z1096,Z1096⟩,⟨Z2009,Z6019,Z2009,Z2009⟩,⟨(R u127 Z3057 127),Z7116,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z474,(R Z4532 u96 96),Z474,Z474⟩,⟨(R (R u26 Z1310 26) u58 58),(R Z5283 u102 102),(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2235,(R (R Z6330 u44 44) u108 108),Z2235,Z2235⟩,⟨(R u127 Z3252 127),(R Z7276 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z4802 u87 87) u96 96),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1496,(R (R Z5462 u87 87) u96 96),Z1496,Z1496⟩,⟨(R u113 Z2534 113),Z6648,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3501,(R (R Z7613 u44 44) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z986,(R Z4989 u76 76),Z986,Z986⟩,⟨(R u100 Z1850 100),(R (R Z5815 u102 102) u120 120),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2804 u102 102),Z6974,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u15 Z320 15),Z4206,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1183 24),Z5166,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2039,Z6095,Z2039,Z2039⟩,⟨(R u122 Z3110 122),(R (R Z7153 u44 44) u108 108),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4616 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1376,(R Z5321 u87 87),Z1376,Z1376⟩,⟨(R u110 Z2377 110),Z6452,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u63 Z3271 63),Z7354,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4851 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u26 Z1513 26),(R (R Z5500 u87 87) u120 120),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6736,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3613,Z7650,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R (R Z7707 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u15 Z765 15),(R Z4891 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5672 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2671 u36 36),Z6826,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z188 u76 76),Z3883,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1057,(R Z5043 u76 76),Z1057,Z1057⟩,⟨Z1894,(R Z5857 u120 120),Z1894,Z1894⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R Z7029 u44 44) u108 108),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z394,(R Z4303 u120 120),Z394,Z394⟩,⟨(R u24 Z1205 24),(R Z5210 u87 87),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2109,(R Z6184 u82 82),Z2109,Z2109⟩,⟨(R Z3201 u46 46),(R Z7220 u82 82),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4733 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 Z1408 26),(R Z5371 u96 96),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6543,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3359,(R (R Z7439 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,Z7752,(R u1 Z36 1)⟩,⟨Z917,(R (R Z4918 u76 76) u120 120),Z917,Z917⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5739 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),Z6893,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4044,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1084,Z5084,Z1084,Z1084⟩,⟨Z1936,(R Z5963 u82 82),Z1936,Z1936⟩,⟨(R u122 (R Z3016 u90 90) 122),Z7074,(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4470 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1285 u90 90),(R Z5255 u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u122 (R u110 Z2168 110) 122),(R Z6227 u82 82),(R u122 (R u110 Z2168 110) 122),(R u122 (R u110 Z2168 110) 122)⟩,⟨(R u110 Z3223 110),(R Z7249 u82 82),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4769 u87 87),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1470,(R (R Z5434 u87 87) u102 102),Z1470,Z1470⟩,⟨(R u49 Z2511 49),Z6607,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3460,Z7576,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3765,(R (R Z7810 u44 44) u108 108),(R Z87 u82 82)⟩,⟨Z974,(R Z4950 u76 76),Z974,Z974⟩,⟨(R Z1789 u36 36),(R Z5798 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2774,Z6925,Z2774,Z2774⟩⟩,⟨⟨Z285,Z4142,Z285,Z285⟩,⟨Z1122,(R (R Z5139 u96 96) u102 102),Z1122,Z1122⟩,⟨Z2016,(R Z6034 u82 82),Z2016,Z2016⟩,⟨Z3068,Z7128,Z3068,Z3068⟩⟩,⟨⟨Z492,(R Z4540 u96 96),Z492,Z492⟩,⟨Z1341,Z5298,Z1341,Z1341⟩,⟨(R Z2240 u108 108),Z6406,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3258 127),(R Z7290 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4808 u87 87),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u26 Z1501 26),(R (R Z5475 u87 87) u102 102),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2538 113),Z6667,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3519,(R (R Z7624 u44 44) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z990,(R (R Z5006 u76 76) u96 96),Z990,Z990⟩,⟨(R u100 Z1857 100),Z5824,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u63 Z2815 63),Z6982,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4238,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1187 24),Z5170,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2046,Z6118,Z2046,Z2046⟩,⟨(R u63 Z3127 63),(R (R Z7164 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4634,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1389,(R Z5326 u87 87),Z1389,Z1389⟩,⟨(R u110 Z2384 110),Z6466,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3291 127),Z7360,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4855 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u26 Z1517 26),(R (R Z5507 u87 87) u120 120),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2597 49),Z6745,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3618,(R (R Z7662 u44 44) u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,Z7716,(R u65 Z23 65)⟩,⟨(R u79 Z786 79),(R Z4898 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5719 u96 96) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 Z2683 100),(R (R Z6843 u44 44) u108 108),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3986,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1071 u87 87),(R (R Z5054 u76 76) u120 120),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z1917,(R Z5861 u120 120),Z1917,Z1917⟩,⟨(R u113 Z2958 113),(R Z7045 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4328 u87 87) u96 96),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1239 26),(R Z5215 u87 87),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2121,(R Z6195 u82 82),Z2121,Z2121⟩,⟨(R u110 Z3211 110),(R Z7227 u82 82),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4740 u76 76) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1412,(R (R Z5387 u102 102) u120 120),Z1412,Z1412⟩,⟨Z2454,(R (R Z6551 u44 44) u108 108),Z2454,Z2454⟩,⟨Z3380,(R (R Z7448 u44 44) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,Z7769,(R u1 Z40 1)⟩,⟨Z941,(R (R Z4926 u76 76) u96 96),Z941,Z941⟩,⟨(R Z1734 u36 36),(R Z5748 u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2738 113),Z6899,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z262,(R (R Z4080 u76 76) u96 96),Z262,Z262⟩,⟨(R u24 Z1088 24),(R Z5095 u87 87),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z1977,Z5991,Z1977,Z1977⟩,⟨(R u63 Z3024 63),Z7099,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4508,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1290 26),(R Z5262 u96 96),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u122 (R u110 Z2179 110) 122),(R (R Z6275 u44 44) u108 108),(R u122 (R u110 Z2179 110) 122),(R u122 (R u110 Z2179 110) 122)⟩,⟨(R u63 Z3237 63),(R Z7255 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z703,Z4783,Z703,Z703⟩,⟨Z1480,(R (R Z5451 u87 87) u120 120),Z1480,Z1480⟩,⟨(R u113 Z2526 113),Z6619,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3467,Z7586,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,Z7830,(R u1 Z91 1)⟩,⟨Z978,(R (R Z4959 u76 76) u87 87),Z978,Z978⟩,⟨(R u100 Z1798 100),(R (R Z5804 u102 102) u120 120),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2778,Z6936,Z2778,Z2778⟩⟩,⟨⟨(R Z295 u102 102),Z4158,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1126 u88 88),(R Z5144 u96 96),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2027,Z6062,Z2027,Z2027⟩,⟨(R (R Z3094 u44 44) u58 58),Z7134,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4544 u96 96) u120 120),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1356,Z5308,Z1356,Z1356⟩,⟨(R Z2318 u46 46),Z6414,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3263 127),Z7332,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4812 u87 87),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u26 Z1505 26),(R (R Z5479 u87 87) u102 102),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2544 49),(R (R Z6682 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3566,Z7634,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z158,Z3863,Z158,Z158⟩,⟨Z1016,(R (R Z5010 u76 76) u96 96),Z1016,Z1016⟩,⟨(R (R u100 Z1866 100) u108 108),Z5831,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6993,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4254 u87 87),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1191 24),(R Z5180 u120 120),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u100 Z2061 100),Z6136,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u127 Z3152 127),(R Z7177 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z567,Z4658,Z567,Z567⟩,⟨Z1394,(R Z5349 u120 120),Z1394,Z1394⟩,⟨(R u110 Z2393 110),Z6482,(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨Z3317,Z7370,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z752 79),(R Z4868 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1524,(R (R Z5605 u96 96) u120 120),Z1524,Z1524⟩,⟨(R u113 Z2621 113),(R Z6754 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3633,Z7671,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,Z7730,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4904 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1659,(R (R Z5723 u96 96) u102 102),Z1659,Z1659⟩,⟨(R u100 Z2693 100),Z6867,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u65 Z221 65),Z4002,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1076,(R Z5062 u96 96),Z1076,Z1076⟩,⟨(R Z1922 u102 102),Z5883,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u122 Z3002 122),Z7057,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z406,(R (R Z4358 u87 87) u120 120),Z406,Z406⟩,⟨Z1251,(R Z5220 u87 87),Z1251,Z1251⟩,⟨Z2131,(R Z6206 u82 82),Z2131,Z2131⟩,⟨(R u122 (R u110 Z3215 110) 122),(R Z7235 u82 82),(R u122 (R u110 Z3215 110) 122),(R u122 (R u110 Z3215 110) 122)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4749 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5400 u120 120),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R Z2478 u46 46),Z6559,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3433,Z7466,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,Z7779,(R u1 Z44 1)⟩,⟨(R Z965 u87 87),(R (R Z4934 u76 76) u120 120),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R u100 Z1752 100),(R Z5789 u102 102),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2745 113),(R Z6906 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z270,(R Z4098 u76 76),Z270,Z270⟩,⟨(R u24 Z1092 24),(R Z5101 u87 87),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2003,Z6006,Z2003,Z2003⟩,⟨(R u127 Z3049 127),Z7107,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z463,(R Z4522 u96 96),Z463,Z463⟩,⟨(R u26 Z1296 26),(R Z5267 u96 96),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2189,Z6306,Z2189,Z2189⟩,⟨(R u127 Z3248 127),(R Z7269 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z709,(R Z4788 u96 96),Z709,Z709⟩,⟨Z1491,(R (R Z5458 u87 87) u96 96),Z1491,Z1491⟩,⟨(R u113 Z2530 113),Z6631,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3495,(R (R Z7600 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3800,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z982 24),(R (R Z4980 u76 76) u96 96),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1817,(R (R Z5811 u102 102) u120 120),Z1817,Z1817⟩,⟨(R (R Z2800 u102 102) u120 120),Z6969,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R Z299 u102 102),Z4190,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u24 Z1132 24),(R Z5157 u102 102),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2032,(R (R Z6083 u44 44) u108 108),Z2032,Z2032⟩,⟨(R u122 Z3099 122),(R (R Z7140 u44 44) u108 108),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨Z512,(R Z4600 u102 102),Z512,Z512⟩,⟨Z1369,(R Z5315 u87 87),Z1369,Z1369⟩,⟨(R u110 Z2330 110),(R (R Z6432 u44 44) u108 108),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3267 63),Z7340,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4836,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1509,(R Z5490 u87 87),Z1509,Z1509⟩,⟨(R u49 Z2551 49),Z6713,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3579,Z7644,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3873,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1021 u88 88),(R (R Z5025 u76 76) u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R u100 Z1870 100) u108 108),(R Z5835 u120 120),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u24 Z2877 24),Z6999,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4271 u96 96),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1196 24),(R Z5190 u120 120),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z6151 u44 44) u108 108),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u127 Z3163 127),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4684 u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u26 Z1398 26),Z5362,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u110 (R Z2398 u102 102) 110),(R (R Z6515 u44 44) u108 108),(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,⟨Z3323,Z7380,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z757 79),Z4877,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1546,Z5628,Z1546,Z1546⟩,⟨(R u113 Z2632 113),Z6767,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3641,Z7685,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,Z7695,(R u1 Z6 1)⟩,⟨(R u15 Z762 15),(R Z4886 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5660 u96 96) u120 120),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2645,Z6819,Z2645,Z2645⟩⟩,⟨⟨(R u100 Z180 100),Z3879,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1045,(R (R Z5033 u76 76) u120 120),Z1045,Z1045⟩,⟨Z1885,(R Z5854 u120 120),Z1885,Z1885⟩,⟨(R u122 (R u113 Z2940 113) 122),Z7019,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z386,Z4294,Z386,Z386⟩,⟨(R u24 Z1201 24),(R Z5199 u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2104,Z6164,Z2104,Z2104⟩,⟨(R (R Z3198 u46 46) u58 58),(R Z7195 u82 82),(R (R Z3198 u46 46) u58 58),(R (R Z3198 u46 46) u58 58)⟩⟩,⟨⟨Z618,Z4720,Z618,Z618⟩,⟨(R u26 Z1405 26),(R Z5368 u96 96),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6538,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3351,Z7412,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3703,Z7746,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4913 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5729 u96 96) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6884 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4034,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1081,Z5076,Z1081,Z1081⟩,⟨Z1930,Z5958,Z1930,Z1930⟩,⟨(R u122 (R Z3013 u90 90) 122),Z7070,(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4428 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1280,Z5245,Z1280,Z1280⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6222 u82 82),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u122 (R u110 Z3220 110) 122),(R (R (R Z7243 u44 44) u82 82) u108 108),(R u122 (R u110 Z3220 110) 122),(R u122 (R u110 Z3220 110) 122)⟩⟩,⟨⟨Z692,Z4764,Z692,Z692⟩,⟨Z1447,(R Z5415 u120 120),Z1447,Z1447⟩,⟨(R Z2505 u108 108),(R (R Z6583 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3454,Z7571,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,Z7800,(R u65 Z66 65)⟩,⟨(R u24 Z971 24),(R Z4944 u76 76),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z1786 u36 36),(R Z5794 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2768,(R Z6914 u82 82),Z2768,Z2768⟩⟩,⟨⟨Z276,Z4122,Z276,Z276⟩,⟨Z1110,Z5134,Z1110,Z1110⟩,⟨Z2010,Z6023,Z2010,Z2010⟩,⟨(R u127 Z3061 127),Z7118,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4534 u96 96),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R u26 Z1311 26) u58 58),Z5288,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨(R Z2236 u108 108),(R (R Z6331 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3253 127),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u110 Z716 110),(R (R Z4804 u87 87) u102 102),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1497,(R (R Z5463 u87 87) u96 96),Z1497,Z1497⟩,⟨(R u113 Z2535 113),(R (R Z6655 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3505,Z7615,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z987 24),(R (R Z4991 u76 76) u96 96),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u100 Z1851 100),Z5817,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2805 u102 102) u120 120),Z6975,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4210 u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1184 24),Z5167,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2040,(R Z6102 u82 82),Z2040,Z2040⟩,⟨(R u122 Z3112 122),Z7155,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4620 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1381,(R Z5323 u87 87),Z1381,Z1381⟩,⟨(R u110 Z2378 110),Z6454,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u63 Z3272 63),Z7355,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4852 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1514,(R (R Z5503 u87 87) u120 120),Z1514,Z1514⟩,⟨(R u113 Z2573 113),Z6737,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3614,Z7653,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,Z7710,(R u65 Z20 65)⟩,⟨(R u15 Z766 15),Z4893,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5683,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2672 u36 36),Z6827,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z194,Z3885,Z194,Z194⟩,⟨Z1058,(R (R Z5044 u76 76) u120 120),Z1058,Z1058⟩,⟨Z1897,Z5858,Z1897,Z1897⟩,⟨(R u113 Z2952 113),Z7034,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z397,(R Z4304 u120 120),Z397,Z397⟩,⟨(R u24 Z1208 24),(R (R Z5211 u87 87) u96 96),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2110,(R Z6190 u82 82),Z2110,Z2110⟩,⟨(R (R Z3203 u46 46) u58 58),(R (R (R Z7222 u44 44) u82 82) u108 108),(R (R Z3203 u46 46) u58 58),(R (R Z3203 u46 46) u58 58)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4734 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1409 26),(R Z5372 u96 96),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6546,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3372,Z7442,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R (R Z7760 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z922,(R Z4919 u76 76),Z922,Z922⟩,⟨Z1712,(R (R Z5740 u96 96) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2731 113),Z6894,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z244,Z4048,Z244,Z244⟩,⟨Z1085,(R Z5085 u120 120),Z1085,Z1085⟩,⟨Z1937,Z5970,Z1937,Z1937⟩,⟨(R u122 (R Z3017 u90 90) 122),Z7080,(R u122 (R Z3017 u90 90) 122),(R u122 (R Z3017 u90 90) 122)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4472 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1286 u90 90),(R (R Z5259 u96 96) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u110 Z2169 110),Z6247,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u63 Z3232 63),(R Z7250 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z696 u46 46),Z4771,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1471,(R (R Z5440 u87 87) u120 120),Z1471,Z1471⟩,⟨(R u49 Z2514 49),(R (R Z6610 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3462,Z7581,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3767,Z7815,Z88⟩,⟨(R u24 Z975 24),(R (R Z4953 u76 76) u87 87),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1791,(R (R Z5799 u102 102) u120 120),Z1791,Z1791⟩,⟨Z2775,Z6929,Z2775,Z2775⟩⟩,⟨⟨Z287,(R Z4146 u96 96),Z287,Z287⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5140 u96 96),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2022,(R Z6035 u82 82),Z2022,Z2022⟩,⟨Z3071,Z7129,Z3071,Z3071⟩⟩,⟨⟨Z503,(R (R Z4541 u96 96) u120 120),Z503,Z503⟩,⟨Z1343,Z5299,Z1343,Z1343⟩,⟨Z2241,Z6408,Z2241,Z2241⟩,⟨(R u127 Z3259 127),Z7321,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4809 u87 87),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1502,(R (R Z5476 u87 87) u102 102),Z1502,Z1502⟩,⟨(R u113 Z2540 113),(R (R Z6678 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3524,(R (R Z7625 u44 44) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z139,Z3859,Z139,Z139⟩,⟨Z1004,(R (R Z5007 u76 76) u96 96),Z1004,Z1004⟩,⟨(R u100 Z1860 100),Z5827,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 Z2826 63),Z6984,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4242 u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1188 24),(R Z5175 u120 120),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2050,Z6123,Z2050,Z2050⟩,⟨(R u63 Z3128 63),(R (R Z7165 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4636,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1390,(R Z5341 u96 96),Z1390,Z1390⟩,⟨(R u110 Z2386 110),(R (R Z6474 u44 44) u108 108),(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨(R u127 Z3293 127),Z7362,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4856 u96 96) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u26 Z1518 26),(R Z5589 u102 102),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2598 49),(R Z6748 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3619,Z7665,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R (R Z7718 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u79 Z788 79),Z4899,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u24 Z1617 24),(R (R Z5720 u96 96) u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u100 Z2687 100),(R (R Z6858 u44 44) u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3990 u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1072 u87 87),Z5057,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R Z1918 u102 102),Z5864,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u122 Z2992 122),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4334 u87 87) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 Z1241 26),(R Z5216 u87 87),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2122,(R Z6198 u82 82),Z2122,Z2122⟩,⟨Z3212,(R Z7228 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z648 79),(R Z4745 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1413,Z5393,Z1413,Z1413⟩,⟨(R (R Z2475 u44 44) u46 46),(R (R Z6552 u44 44) u108 108),(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨Z3395,Z7450,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R (R Z7771 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z951,(R (R Z4928 u76 76) u102 102),Z951,Z951⟩,⟨(R Z1735 u36 36),(R Z5749 u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2739 113),(R Z6901 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z263,(R (R Z4086 u76 76) u102 102),Z263,Z263⟩,⟨(R u24 Z1089 24),(R Z5098 u87 87),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z1978,Z5994,Z1978,Z1978⟩,⟨(R u63 Z3025 63),(R (R Z7102 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z455,(R (R Z4517 u96 96) u102 102),Z455,Z455⟩,⟨(R u26 Z1291 26),(R Z5264 u96 96),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u110 Z2180 110),(R (R Z6276 u44 44) u108 108),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u63 Z3239 63),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z705,(R Z4784 u87 87),Z705,Z705⟩,⟨Z1481,(R (R (R Z5455 u87 87) u96 96) u102 102),Z1481,Z1481⟩,⟨(R u113 Z2527 113),Z6622,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3488,(R (R Z7592 u44 44) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,(R (R Z7846 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z979,(R (R Z4962 u76 76) u87 87),Z979,Z979⟩,⟨(R u100 Z1799 100),(R Z5806 u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2779,(R (R Z6941 u44 44) u108 108),Z2779,Z2779⟩⟩,⟨⟨(R Z296 u102 102),Z4173,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1127 u82 82),(R (R Z5145 u96 96) u120 120),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2028,Z6063,Z2028,Z2028⟩,⟨(R (R Z3095 u44 44) u58 58),Z7135,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4548 u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1362,(R Z5310 u120 120),Z1362,Z1362⟩,⟨(R Z2319 u46 46),Z6426,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3264,Z7333,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z733 15),(R Z4827 u96 96),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u26 Z1506 26),(R (R Z5480 u87 87) u102 102),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2545 49),(R (R Z6683 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3572,Z7636,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3864,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5011 u76 76) u96 96),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u100 Z1867 100),(R Z5832 u120 120),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2871,Z6994,Z2871,Z2871⟩⟩,⟨⟨(R u24 Z359 24),Z4266,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1192 24),Z5183,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u100 Z2063 100),Z6139,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z3153 127),(R Z7178 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z577,Z4668,Z577,Z577⟩,⟨(R u26 Z1395 26),Z5350,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u110 (R Z2395 u102 102) 110),Z6494,(R u110 (R Z2395 u102 102) 110),(R u110 (R Z2395 u102 102) 110)⟩,⟨Z3318,Z7374,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z753 79),(R Z4872 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1534,(R Z5606 u96 96),Z1534,Z1534⟩,⟨(R u113 Z2622 113),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3635,(R (R Z7673 u44 44) u108 108),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3691,(R (R Z7736 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4905 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5724 u96 96) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2695 u120 120),(R (R Z6869 u44 44) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4006 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1077 24),Z5069,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1923,Z5907,Z1923,Z1923⟩,⟨(R u122 Z3003 122),Z7058,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4360 u87 87) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1254,(R Z5221 u87 87),Z1254,Z1254⟩,⟨Z2133,(R Z6210 u82 82),Z2133,Z2133⟩,⟨(R u122 Z3216 122),(R Z7236 u82 82),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4753 u87 87),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5405 u120 120),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2479 u44 44),Z6562,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3434,(R (R Z7469 u44 44) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,Z7780,(R u1 Z45 1)⟩,⟨(R Z966 u87 87),(R Z4935 u76 76),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u100 Z1753 100),(R Z5790 u102 102),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2750,(R Z6907 u82 82),Z2750,Z2750⟩⟩,⟨⟨Z271,(R Z4100 u76 76),Z271,Z271⟩,⟨Z1093,Z5115,Z1093,Z1093⟩,⟨Z2004,Z6007,Z2004,Z2004⟩,⟨(R u127 Z3050 127),Z7111,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4524 u96 96),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1299 26),(R Z5277 u102 102),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2212 u44 44),Z6310,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3249 127),(R Z7270 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z711,(R Z4796 u120 120),Z711,Z711⟩,⟨Z1492,(R (R Z5459 u87 87) u96 96),Z1492,Z1492⟩,⟨(R u113 Z2531 113),(R (R Z6634 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3496,Z7603,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z983 24),(R (R Z4982 u76 76) u102 102),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u100 Z1845 100),(R Z5812 u102 102),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2801 u120 120),Z6971,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z300,(R Z4194 u87 87),Z300,Z300⟩,⟨(R u24 Z1135 24),(R Z5161 u102 102),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2033,(R (R Z6084 u44 44) u108 108),Z2033,Z2033⟩,⟨(R u122 Z3101 122),Z7143,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4604 u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1370,(R (R Z5316 u87 87) u96 96),Z1370,Z1370⟩,⟨Z2338,Z6438,Z2338,Z2338⟩,⟨(R u63 Z3268 63),(R (R Z7348 u44 44) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4838 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1510,(R (R Z5491 u87 87) u120 120),Z1510,Z1510⟩,⟨(R u113 Z2568 113),(R Z6714 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3589,Z7645,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z173,Z3874,Z173,Z173⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z5026 u76 76) u102 102) u120 120),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1871,Z5839,Z1871,Z1871⟩,⟨(R u24 Z2878 24),Z7009,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4272 u96 96),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1197 24),(R Z5191 u120 120),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2083,(R (R Z6152 u44 44) u108 108),Z2083,Z2083⟩,⟨(R u127 Z3164 127),(R Z7185 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4704,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1400,(R (R Z5364 u96 96) u102 102),Z1400,Z1400⟩,⟨(R u110 (R Z2399 u102 102) 110),(R (R Z6516 u44 44) u108 108),(R u110 (R Z2399 u102 102) 110),(R u110 (R Z2399 u102 102) 110)⟩,⟨Z3324,Z7381,Z3324,Z3324⟩⟩,⟨⟨Z758,Z4878,Z758,Z758⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5650 u120 120),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2633 113),Z6768,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3642,Z7688,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28848 ok28848)
