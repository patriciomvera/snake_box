import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s37506 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227955) (lf 972858889278554132) (lf 90117)) (node (lf 100617059360903) (lf 1116992771199516696) (lf 9003002018643323879512) (lf 100617059360903)) (node (lf 1053962173398212746) (lf 900818887158333492) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 15906726091) (lf 1099000916973879352) (lf 15906726091) (lf 15906726091))) (node (node (lf 900799099506311300) (lf 3342697) (lf 129749620326436) (lf 900799099506311300)) (node (lf 6863008549520194945170) (lf 8855247889082935050268) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 133055538446547) (lf 8043699260418551283784) (lf 133055538446547) (lf 133055538446547)) (node (lf 16846315699) (lf 1098953083653816328) (lf 16846315699) (lf 16846315699))) (node (node (lf 46731190542357) (lf 1080973872671359048) (lf 7969822195638356869162) (lf 46731190542357)) (node (lf 66524816023607) (lf 1080963973643681832) (lf 66524816023607) (lf 66524816023607)) (node (lf 16644776150) (lf 1004421473286946824) (lf 16644776150) (lf 16644776150)) (node (lf 9445854497302812229816) (lf 9002920909869565952008) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 51131384569877) (lf 8855355968876922372112) (lf 990893080071340088) (lf 51131384569877)) (node (lf 614467) (lf 113262180548666) (lf 614467) (lf 614467)) (node (lf 876579) (lf 12818645028) (lf 876579) (lf 876579)) (node (lf 1056893) (lf 972885277557686284) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1335435) (lf 3547567) (lf 945837292588253204) (lf 1335435)) (node (lf 10920940896786378440712) (lf 1135017065582231576) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 6241755149) (lf 1080963973643763766) (lf 6241755149) (lf 6241755149)) (node (lf 139104396091627) (lf 1004418178778546244) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 909820593553129611) (lf 3424633) (lf 990910671452045348) (lf 909820593553129611)) (node (lf 33538930286629) (lf 900805693018800156) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327672078421) (lf 9150666034429723279432) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905641320629) (lf 909801896485879816) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1237015) (lf 85771570872336) (lf 828760191998033970) (lf 1237015)) (node (lf 136351858475188) (lf 109956800512040) (lf 136351858475188) (lf 136351858475188)) (node (lf 138003542139083) (lf 122608700391436) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 882786895388639244) (lf 16846250171) (lf 16846250171))) (node (node (lf 516111) (lf 85766202163224) (lf 972892974139195452) (lf 516111)) (node (lf 125358017388676) (lf 113263120072776) (lf 125358017388676) (lf 125358017388676)) (node (lf 7047258181) (lf 1004413778718703654) (lf 7047258181) (lf 7047258181)) (node (lf 3252619) (lf 1062968266563715084) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 3227987) (lf 972868784883023908) (lf 13221666949)) (node (lf 1433647) (lf 138546787287064) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 1116994970222854202) (lf 7449731147) (lf 7449731147)) (node (lf 7449731119) (lf 1099000918181838922) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 3506559) (lf 7453313359374526644262) (lf 13892722831)) (node (lf 1098979476296319124) (lf 1116978477548601372) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1540295949653041174) (lf 9298239989218691383372) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 7986798647) (lf 765686707470549000) (lf 7986798647) (lf 7986798647))) (node (node (lf 31337759285257) (lf 98965710602256) (lf 7969939293626715226162) (lf 31337759285257)) (node (lf 1126004372998078618) (lf 138546787287080) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 51133398294557) (lf 1004396185324437524) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245805) (lf 134148203511820) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8191210140627507527822) (lf 117653515862040) (lf 8117477227315245695044) (lf 8191210140627507527822)) (node (lf 4899512329) (lf 138552290541646) (lf 4899512329) (lf 4899512329)) (node (lf 1958119) (lf 122606955495466) (lf 1958119) (lf 1958119)) (node (lf 3178773) (lf 81370840072212) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122313) (lf 3539291) (lf 1062947375842476068) (lf 1122313)) (node (lf 16107552912) (lf 109961632350236) (lf 16107552912) (lf 16107552912)) (node (lf 7583899665) (lf 1117004865827602496) (lf 7583899665) (lf 7583899665)) (node (lf 16175194349) (lf 122610311299164) (lf 16175194349) (lf 16175194349))) (node (node (lf 5570207763) (lf 12080930868) (lf 882796793409601574) (lf 5570207763)) (node (lf 135802102669463) (lf 16107044904) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401625) (lf 14965792804) (lf 5973401625) (lf 5973401625)) (node (lf 66528306077753) (lf 8707691939896383438856) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550643867) (lf 9150404794865009737744) (lf 7748515317645549535288) (lf 12550643867)) (node (lf 1564735) (lf 119858847760436) (lf 1564735) (lf 1564735)) (node (lf 138553297944732) (lf 1099000914557960212) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105595) (lf 882806686598234124) (lf 2105595) (lf 2105595))) (node (node (lf 417827) (lf 16643981336) (lf 1098986069003403332) (lf 417827)) (node (lf 99739700883462732043010058) (lf 819754092523339828) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108807456308923179341512744) (lf 1004423675128807474) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195173) (lf 801722101559345172) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155655) (lf 3506487) (lf 1098959680723976212) (lf 155655)) (node (lf 1035923583015338118) (lf 112155286831128) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7315497035) (lf 8043699249423435006004) (lf 7315497035) (lf 7315497035)) (node (lf 16846250187) (lf 122609640030268) (lf 16846250187) (lf 16846250187))) (node (node (lf 1138699) (lf 3309933) (lf 972885277557686308) (lf 1138699)) (node (lf 8929061901273685835922) (lf 837755298235498524) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1089990970954113170) (lf 927851480038883400) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 68727597867123) (lf 6789068426640514777096) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 83417800140907063963435012) (lf 1135019264605519939) (lf 93465468174378) (lf 83417800140907063963435012)) (node (lf 35737953542185) (lf 1135009369000722472) (lf 35737953542185) (lf 35737953542185)) (node (lf 1794139) (lf 1099000913752653832) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 9002956938666584981512) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230805) (lf 7896134284241535614992) (lf 1098979471933636664) (lf 121506572230805)) (node (lf 97926090784102505085681668) (lf 136351925076026) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 134153237332004) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 1098986069003108364) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 872488965) (lf 3260741) (lf 8707836061681529323540) (lf 872488965)) (node (lf 10994520702000933650442) (lf 981896874993221656) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59928551661581) (lf 9150485880549023481910) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 107764958167108) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 81000833945388945089052676) (lf 3539321) (lf 1098999263142838308) (lf 81000833945388945089052676)) (node (lf 64325255864357) (lf 918820091528314908) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610133) (lf 8043708269816829296716) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905641205941) (lf 74773770305544) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3691175955) (lf 9664004112) (lf 9002839868166017318962) (lf 3691175955)) (node (lf 33539064487979) (lf 927853678659469352) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855771) (lf 118760074313740) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084829) (lf 81370839941132) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1319055) (lf 85767544340504) (lf 1098993765584617532) (lf 1319055)) (node (lf 15503909065) (lf 136352864600136) (lf 15503909065) (lf 15503909065)) (node (lf 7315693605) (lf 1004421475300212774) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 129749620686860) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543577607) (lf 3375445) (lf 1098969576328445988) (lf 1543577607)) (node (lf 11142328850567594819598) (lf 10469310492) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 647245) (lf 1135009369000935482) (lf 647245) (lf 647245)) (node (lf 16175194287) (lf 122609640210514) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706439) (lf 1335320) (lf 8707691956389057855526) (lf 13892706439)) (node (lf 1499191) (lf 9298275991627431346204) (lf 1499191) (lf 1499191)) (node (lf 16577667287) (lf 1080977167783460942) (lf 16577667287) (lf 16577667287)) (node (lf 16712130775) (lf 6789203534629336137736) (lf 16712130775) (lf 16712130775))) (node (node (lf 84628054144109948558278664) (lf 112159850332176) (lf 9003001997752602951730) (lf 84628054144109948558278664)) (node (lf 35738222026781) (lf 100067235512366) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241820701) (lf 1004403881905946644) (lf 6241820701) (lf 6241820701)) (node (lf 141304224719069) (lf 972868784883023884) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270365) (lf 11677319192) (lf 8117513256112264724548) (lf 270365)) (node (lf 7047159881) (lf 16643981396) (lf 7047159881) (lf 7047159881)) (node (lf 1892519) (lf 972882534281707562) (lf 1892519) (lf 1892519)) (node (lf 3375385) (lf 747678906030800916) (lf 3375385) (lf 3375385)))) (node (node (node (lf 22541666230281) (lf 3408225) (lf 909828284765110308) (lf 22541666230281)) (node (lf 63225878454323) (lf 117658213859356) (lf 63225878454323) (lf 63225878454323)) (node (lf 50033618231379) (lf 1117005965339246656) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679251) (lf 134155384815720) (lf 7852679251) (lf 7852679251))) (node (node (lf 10134659219) (lf 1335360) (lf 8707809049979369701414) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 98960341893160) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 122609640030271) (lf 5973385289) (lf 5973385289)) (node (lf 113643491687329514818043960) (lf 972852292208787464) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12550627467) (lf 1116971880478670864) (lf 8707746009480191049784) (lf 12550627467)) (node (lf 516143) (lf 102266795671606) (lf 516143) (lf 516143)) (node (lf 1827035) (lf 122607492284452) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 101162049536012) (lf 2105535) (lf 2105535))) (node (node (lf 55528894308389) (lf 900818886352863256) (lf 1098989367538286666) (lf 55528894308389)) (node (lf 129206509478091) (lf 7527109350565335220276) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 1099000916571226162) (lf 1925227) (lf 1925227)) (node (lf 3326245) (lf 9002812830075578630164) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 882786897804951572) (lf 1106053)) (node (lf 57727112241189) (lf 136347495432216) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 963869282075836468) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 6979838012) (lf 1941613) (lf 1941613))) (node (node (lf 5033271307) (lf 3539313) (lf 1098986069003108388) (lf 5033271307)) (node (lf 31339638579221) (lf 918820090991345692) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972369429) (lf 9298086864632337252424) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727597867061) (lf 666607518621007880) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 99516339626131) (lf 810727101253746704) (lf 8117450191423830261802) (lf 99516339626131)) (node (lf 66524279119913) (lf 5637668904) (lf 66524279119913) (lf 66524279119913)) (node (lf 51133398212635) (lf 14965571596) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255135803) (lf 990866691792273416) (lf 8255135803) (lf 8255135803))) (node (node (lf 990879889489084564) (lf 981863889644453904) (lf 990899676335603772) (lf 990879889489084564)) (node (lf 125907840344261) (lf 13825065024) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 1004400584578973734) (lf 1892515) (lf 1892515)) (node (lf 17249050873) (lf 1062960569982205964) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 1062930883168501780) (lf 1409392645)) (node (lf 129205167055019) (lf 981897974504865816) (lf 129205167055019) (lf 129205167055019)) (node (lf 130306960629963) (lf 8855364996966898057270) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135039063399416036) (lf 1098986074036666436) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9887797112474236461060) (lf 3391869) (lf 6789167522324991524902) (lf 9887797112474236461060)) (node (lf 64325524299797) (lf 9298077833243826683932) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327135043605) (lf 981896874993287244) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863540) (lf 747672308961034248) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14429642899) (lf 79169132494864) (lf 990889780730888242) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 1135019264605519912) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 14966128652) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 101158828146700) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269903) (lf 327704) (lf 1098997064119550012) (lf 1269903)) (node (lf 126458200178888) (lf 117661435084876) (lf 126458200178888) (lf 126458200178888)) (node (lf 16443613413) (lf 122606687420454) (lf 16443613413) (lf 16443613413)) (node (lf 3227913) (lf 801722100888141844) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 909820588183601188) (lf 10134560903)) (node (lf 11745419407) (lf 900805692213231644) (lf 11745419407) (lf 11745419407)) (node (lf 925775) (lf 927851479636181056) (lf 925775) (lf 925775)) (node (lf 16040911023) (lf 990910678095855704) (lf 16040911023) (lf 16040911023))) (node (node (lf 9346855575561) (lf 1335336) (lf 990883183661121574) (lf 9346855575561)) (node (lf 93696104730989123407855654) (lf 12482723880) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577650839) (lf 1117010363385823316) (lf 16577650839) (lf 16577650839)) (node (lf 16577781975) (lf 9002812823478508863496) (lf 16577781975) (lf 16577781975))) (node (node (lf 84628054252200188107194376) (lf 131951059927056) (lf 909828284765143096) (lf 84628054252200188107194376)) (node (lf 68723570860061) (lf 136351119769646) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556701) (lf 1004413777510744084) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606975724) (lf 972870983906312204) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 4362346513) (lf 524312) (lf 8117540277710028996676) (lf 4362346513)) (node (lf 14564270277) (lf 131956025983066) (lf 14564270277) (lf 14564270277)) (node (lf 57731273269289) (lf 1099000916034355242) (lf 57731273269289) (lf 57731273269289)) (node (lf 3522841) (lf 8707610881700160389140) (lf 3522841) (lf 3522841)))) (node (node (node (lf 79790579942186610048679940) (lf 3539297) (lf 101162049536036) (lf 79790579942186610048679940)) (node (lf 92487031301390908245950482) (lf 138548935098396) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 63228026183699) (lf 131948912214080) (lf 63228026183699) (lf 63228026183699)) (node (lf 7718199347) (lf 747672307484426248) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013723795) (lf 14362632278) (lf 990883184466690086) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 98961684070440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865689) (lf 122604673597448) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905775554745) (lf 1098953083654209544) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1286173) (lf 900799095949033488) (lf 7969939296925250109496) (lf 1286173)) (node (lf 35738222010401) (lf 113261912113206) (lf 35738222010401) (lf 35738222010401)) (node (lf 1585337443753328672) (lf 14965768228) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 2056383) (lf 115454224334860) (lf 2056383) (lf 2056383))) (node (node (lf 88255274414891845003001860) (lf 963869282075574296) (lf 990907373722501202) (lf 88255274414891845003001860)) (node (lf 129206375243915) (lf 918833285130879028) (lf 129206375243915) (lf 129206375243915)) (node (lf 7315742763) (lf 909832140437930040) (lf 7315742763) (lf 7315742763)) (node (lf 3162411) (lf 7748461254658811691028) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 8707773011286746021908) (lf 1138823)) (node (lf 31338833158153) (lf 109956800512024) (lf 31338833158153) (lf 31338833158153)) (node (lf 6241755205) (lf 9298140896832749518900) (lf 6241755205) (lf 6241755205)) (node (lf 13429734148749317144652) (lf 134155384815676) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13624270987) (lf 3309941) (lf 990907372917112868) (lf 13624270987)) (node (lf 64325524299827) (lf 1116978477548437532) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158341) (lf 1117002666804412488) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582389300) (lf 801715503818375176) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 98966516703378) (lf 981863889643962384) (lf 945849387216158762) (lf 98966516703378)) (node (lf 66524816023577) (lf 136347495432232) (lf 66524816023577) (lf 66524816023577)) (node (lf 12765696388745191309338) (lf 105015708942348) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16980598971) (lf 9003074032256896827400) (lf 16980598971) (lf 16980598971))) (node (node (lf 270363) (lf 9298140877041540218896) (lf 972888576092618812) (lf 270363)) (node (lf 125358017413317) (lf 16107044928) (lf 125358017413317) (lf 125358017413317)) (node (lf 1089999768121016482) (lf 122606687060006) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3162371) (lf 1062964968028782604) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3211601) (lf 828753594659684388) (lf 4630683653)) (node (lf 1053944579064422562) (lf 117653516222488) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129756131049668) (lf 9150666024534118629430) (lf 129756131049668) (lf 129756131049668)) (node (lf 1135039063399366860) (lf 1004421477716131914) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 5301985295) (lf 3539325) (lf 801731997163995174) (lf 5301985295)) (node (lf 134702322573461) (lf 9298086840443081441308) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 8855401037858544992332) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 747672311913824264) (lf 2023543) (lf 2023543))) (node (node (lf 963870385950048390) (lf 79170474672144) (lf 7969876243231931924530) (lf 963870385950048390)) (node (lf 138001260109979) (lf 117653516222504) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241869909) (lf 105013292859412) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672658419772) (lf 115454224138252) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1564823) (lf 109955994943512) (lf 129749620686908) (lf 1564823)) (node (lf 126458200178822) (lf 138552156323916) (lf 126458200178822) (lf 126458200178822)) (node (lf 1892455) (lf 1099000915765919782) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 909808493555646484) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1171591) (lf 3359067) (lf 97860561813540) (lf 1171591)) (node (lf 16174669969) (lf 98966515908636) (lf 16174669969) (lf 16174669969)) (node (lf 925773) (lf 927853678659469376) (lf 925773) (lf 925773)) (node (lf 70926084186217) (lf 1062968272133914712) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10805715081) (lf 10939269160) (lf 7453367402570055188518) (lf 10805715081)) (node (lf 101717107957911) (lf 13825065000) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882133) (lf 1117024657037197396) (lf 66526426882133) (lf 66526426882133)) (node (lf 2039929) (lf 7748461248061741924360) (lf 2039929) (lf 2039929))) (node (node (lf 6107144219) (lf 810727102059282448) (lf 101162049568824) (lf 6107144219)) (node (lf 68723570810909) (lf 12080119860) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053766813) (lf 1004423673115541524) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609204256988) (lf 882803388063301644) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10805805200) (lf 688152) (lf 990899677141106756) (lf 10805805200)) (node (lf 118760746287240) (lf 138555109113976) (lf 118760746287240) (lf 118760746287240)) (node (lf 62129453998121) (lf 1004410480989077554) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440927) (lf 7453250299084138692628) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110510650499207) (lf 3178857) (lf 111055640952868) (lf 110510650499207)) (node (lf 133602945179827) (lf 810733699129049116) (lf 133602945179827) (lf 133602945179827)) (node (lf 102158438020456222074355730) (lf 1135039055815114816) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662515) (lf 909801896485683208) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161436819) (lf 16912769148) (lf 9002812842170206535722) (lf 14161436819)) (node (lf 31339772813337) (lf 100059853537320) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526426767385) (lf 122604673794056) (lf 66526426767385) (lf 66526426767385)) (node (lf 136905641107641) (lf 882780300735184904) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 33537319477261) (lf 7600977371862391160848) (lf 8117540271112959230008) (lf 33537319477261)) (node (lf 96718788228421268288241696) (lf 138550679928886) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942183) (lf 122609640030244) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 129749620326412) (lf 1958111) (lf 1958111))) (node (node (lf 30239724199943) (lf 900819985864507416) (lf 1098993765584797778) (lf 30239724199943)) (node (lf 1053962173398221003) (lf 981883680853590068) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 8255266859) (lf 1004421476508172344) (lf 8255266859) (lf 8255266859)) (node (lf 3408175) (lf 8707691946493453205524) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155653) (lf 3309875) (lf 990873288056471572) (lf 155653)) (node (lf 127005875364007) (lf 102258876825624) (lf 1062968266563846232) (lf 127005875364007)) (node (lf 1679437) (lf 8855337974269622157364) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 107764957872188) (lf 15906726059) (lf 15906726059))) (node (node (lf 109960357789828) (lf 3178861) (lf 134148203708452) (lf 109960357789828)) (node (lf 8929061901273753084066) (lf 9297969746852769595420) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 119861130453138) (lf 8855355999663247949896) (lf 119861130453138) (lf 119861130453138)) (node (lf 16309182643) (lf 666607514057605128) (lf 16309182643) (lf 16309182643))) (node (node (lf 46730922074117) (lf 112155823800355) (lf 8117396148228301717546) (lf 46730922074117)) (node (lf 31339772715033) (lf 1116992771199516712) (lf 31339772715033) (lf 31339772715033)) (node (lf 136354006221000) (lf 1004423672310235144) (lf 136354006221000) (lf 136354006221000)) (node (lf 1121531563521802424) (lf 8117513223126915891208) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 51131384569869) (lf 9150503874056812068880) (lf 8707854095871248138296) (lf 51131384569869)) (node (lf 680003) (lf 12482936890) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 14966128676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 990899676335603724) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1335443) (lf 3178821) (lf 8707809040083765051412) (lf 1335443)) (node (lf 10920940896786378424328) (lf 927853678659469336) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 7315496973) (lf 1116992771199598646) (lf 7315496973) (lf 7315496973)) (node (lf 132507057873101) (lf 972885284470063172) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 42333143932939) (lf 3449251) (lf 118754235842596) (lf 42333143932939)) (node (lf 33538930286613) (lf 8043681221830785957916) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133264076821) (lf 9298239987019668127816) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104664576181) (lf 945830694041714696) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1677910035) (lf 702640712344371216) (lf 7231952437086679138354) (lf 1677910035)) (node (lf 16644513974) (lf 1080973869248479272) (lf 16644513974) (lf 16644513974)) (node (lf 121510733373595) (lf 122609103093772) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 909808493555515404) (lf 16846119099) (lf 16846119099))) (node (node (lf 10551816850932691550222) (lf 900805692213133336) (lf 990907372917112892) (lf 10551816850932691550222)) (node (lf 14430101705) (lf 13422461000) (lf 14430101705) (lf 14430101705)) (node (lf 7047258149) (lf 945860936248999974) (lf 7047258149) (lf 7047258149)) (node (lf 3260675) (lf 1098997064119549964) (lf 3260675) (lf 3260675)))) (node (node (node (lf 107762072748165) (lf 3277139) (lf 990883183660941348) (lf 107762072748165)) (node (lf 25841409253391) (lf 1117010363385823256) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040714443) (lf 9298077849736501100602) (lf 16040714443) (lf 16040714443)) (node (lf 16175194347) (lf 972892981051457618) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 3539327) (lf 7969822193439333613606) (lf 11745222795)) (node (lf 1098979476296319124) (lf 1134992876326518812) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14564384979) (lf 9298276018015710412876) (lf 14564384979) (lf 14564384979)) (node (lf 7986667575) (lf 7453250292487068925960) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945329673) (lf 102264245534736) (lf 8117513246216660074546) (lf 48929945329673)) (node (lf 1126004372998013082) (lf 1135024762163740712) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 68725718605853) (lf 1004400583371014164) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245789) (lf 828753594659684364) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1318945) (lf 131948911853592) (lf 909834883848290372) (lf 1318945)) (node (lf 57730333745221) (lf 14362001492) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911015) (lf 882810541734133802) (lf 16040911015) (lf 16040911015)) (node (lf 3277077) (lf 1062930883167944724) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13745036271623) (lf 3244381) (lf 1098976173398310948) (lf 13745036271623)) (node (lf 1966224) (lf 112160655638556) (lf 1966224) (lf 1966224)) (node (lf 925713) (lf 1135019264605519936) (lf 925713) (lf 925713)) (node (lf 17248952557) (lf 1062972122370768988) (lf 17248952557) (lf 17248952557))) (node (node (lf 3422773267) (lf 12080144436) (lf 9002893904764476096550) (lf 3422773267)) (node (lf 100617327796375) (lf 16643981352) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882121) (lf 122606687084582) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528305946681) (lf 9002839845076273135624) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698127515) (lf 918813493921579024) (lf 7969876246530466807864) (lf 14698127515)) (node (lf 532543) (lf 131953475846196) (lf 532543) (lf 532543)) (node (lf 1135028616763637916) (lf 105014500835364) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105591) (lf 909828284765110284) (lf 2105591) (lf 2105591))) (node (node (lf 1368227) (lf 16912449560) (lf 9003074065242245660740) (lf 1368227)) (node (lf 99740291179273090748661770) (lf 7379517383576880857140) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807751456828358694338600) (lf 122607492726834) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227941) (lf 7969795161945964691476) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3522871) (lf 7748515297854340235284) (lf 155659)) (node (lf 1035927981061849222) (lf 113254932676632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5167996941) (lf 8855355988668131672116) (lf 5167996941) (lf 5167996941)) (node (lf 16846250155) (lf 118760074313788) (lf 16846250155) (lf 16846250155))) (node (node (lf 1006739467) (lf 3342701) (lf 990899676335603748) (lf 1006739467)) (node (lf 1482805) (lf 8855274910680699322396) (lf 1482805) (lf 1482805)) (node (lf 51133264076883) (lf 8043708267617806041160) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528306159669) (lf 666607515668217864) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 83418980732527781374738436) (lf 117653516222499) (lf 1062942977796046890) (lf 83418980732527781374738436)) (node (lf 35737953542169) (lf 109955995140136) (lf 35737953542169) (lf 35737953542169)) (node (lf 51133398278219) (lf 105013292728332) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 8117540244724680163336) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506840682645) (lf 8855364976076177129488) (lf 909834881834975292) (lf 121506840682645)) (node (lf 97926681079912863791333380) (lf 138550948364346) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 134155384815652) (lf 1876131) (lf 1876131)) (node (lf 1056881) (lf 972888576092618764) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 9002983966861419020308) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 1080976068271767576) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 59929625468941) (lf 918834385179476022) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104396091597) (lf 122608700686404) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9887797105876965343236) (lf 3187075) (lf 129749620686884) (lf 9887797105876965343236)) (node (lf 64325255864341) (lf 8043699236229295472668) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327672045637) (lf 8855365009061525962828) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664461493) (lf 1062924286098178056) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838659603) (lf 810727101253877776) (lf 882803388063383602) (lf 5838659603)) (node (lf 33539064422427) (lf 112155823800360) (lf 33539064422427) (lf 33539064422427)) (node (lf 138003407790235) (lf 122610042732556) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889558109) (lf 1062930883167813644) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1564833) (lf 981870486713761816) (lf 990910671452045372) (lf 1564833)) (node (lf 14430052487) (lf 138551887888456) (lf 14430052487) (lf 14430052487)) (node (lf 7852564549) (lf 990896932522786854) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 134148204068876) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 828755793682972708) (lf 2617319431)) (node (lf 11745452199) (lf 810733698323644444) (lf 11745452199) (lf 11745452199)) (node (lf 647241) (lf 9298239979323086733370) (lf 647241) (lf 647241)) (node (lf 16040943823) (lf 1062972121699680338) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 89620666974236) (lf 9002839861568947552294) (lf 13892968591)) (node (lf 31339772796967) (lf 11677319208) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384919) (lf 9150666037728258162766) (lf 14564384919) (lf 14564384919)) (node (lf 16712130743) (lf 801715504489578504) (lf 16712130743) (lf 16712130743))) (node (node (lf 84628054252200188107210772) (lf 113259361976336) (lf 1098976173398753330) (lf 84628054252200188107210772)) (node (lf 68723839311931) (lf 102266258800686) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389369933) (lf 122605479100436) (lf 8389369933) (lf 8389369933)) (node (lf 141304224653533) (lf 990883183660941324) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2214797329) (lf 12080021528) (lf 945863680867319876) (lf 2214797329)) (node (lf 5973286921) (lf 16912449620) (lf 5973286921) (lf 5973286921)) (node (lf 66528037642343) (lf 1004423674591936554) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408153) (lf 7231871355800711905300) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 945857082320945188) (lf 40133852274697)) (node (lf 32439284424723) (lf 119857237147676) (lf 32439284424723) (lf 32439284424723)) (node (lf 63228026200147) (lf 1135020364117164096) (lf 63228026200147) (lf 63228026200147)) (node (lf 7852679219) (lf 1099008066416705644) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403094675) (lf 13423108168) (lf 9002956955159259398182) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 900818886352863272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 14966128703) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445145505848) (lf 990866690986704904) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698111115) (lf 1134986279256588304) (lf 9002893914660080746552) (lf 14698111115)) (node (lf 1564859) (lf 12214337590) (lf 1564859) (lf 1564859)) (node (lf 1827031) (lf 105015708942372) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 1062950674377408524) (lf 2056439) (lf 2056439))) (node (node (lf 10773132748219717271556) (lf 918833285130780696) (lf 8117540285406610391122) (lf 10773132748219717271556)) (node (lf 113813212455051) (lf 837768492375031860) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449976939) (lf 122607895019576) (lf 7449976939) (lf 7449976939)) (node (lf 3162407) (lf 828743699323617300) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3277117) (lf 8707745989688981749780) (lf 1138821)) (node (lf 31338833174537) (lf 138546787123224) (lf 31338833174537) (lf 31338833174537)) (node (lf 59929625469003) (lf 981883680853753908) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930637) (lf 12818645052) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2885804043) (lf 3178869) (lf 111057654333476) (lf 2885804043)) (node (lf 64325255864371) (lf 927827290380304412) (lf 64325255864371) (lf 64325255864371)) (node (lf 51132995625029) (lf 963880277192114248) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528305913909) (lf 8707529810309797806088) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 99516339626117) (lf 79169132363792) (lf 7969903260431649685546) (lf 99516339626117)) (node (lf 66524279119897) (lf 117653516058664) (lf 66524279119897) (lf 66524279119897)) (node (lf 50033349713947) (lf 105014500835340) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599027) (lf 9003001974662858768392) (lf 16980599027) (lf 16980599027))) (node (node (lf 120957017759898) (lf 1080943082922999824) (lf 107759119401020) (lf 120957017759898)) (node (lf 112713432342661) (lf 688192) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 860288695038050342) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 1098989367538040844) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 1098959680724336660) (lf 2483134469)) (node (lf 129204361715851) (lf 1080977167783411736) (lf 129204361715851) (lf 129204361715851)) (node (lf 130306960629957) (lf 9150512902146787754038) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218402152652) (lf 1099000917779185732) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5301739535) (lf 3416479) (lf 765703200144965670) (lf 5301739535)) (node (lf 64324987297813) (lf 927827290783072284) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 1080976068271833164) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1117027414004498612) (lf 7748380183268449107976) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12282159239) (lf 900799095143464976) (lf 97863514685490) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 113255335444520) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029609626) (lf 129757338238988) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 4026826764) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1564827) (lf 98959536488472) (lf 120953259130940) (lf 1564827)) (node (lf 117661570236550) (lf 119860458373196) (lf 117661570236550) (lf 117661570236550)) (node (lf 15906676933) (lf 1062954526560845862) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 828743699055018004) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3408215) (lf 945849385739436068) (lf 11208302727)) (node (lf 16040452263) (lf 918820090991149084) (lf 16040452263) (lf 16040452263)) (node (lf 647185) (lf 109956800512064) (lf 647185) (lf 647185)) (node (lf 16040714415) (lf 1004423677678944344) (lf 16040714415) (lf 16040714415))) (node (node (lf 18143082815497) (lf 548904) (lf 91266444918822) (lf 18143082815497)) (node (lf 93696104730989123407855638) (lf 524328) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 1135024762163740756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 828737102253850632) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 136349106503696) (lf 945857082320977976) (lf 1269787)) (node (lf 35738221977629) (lf 138550143057966) (lf 35738221977629) (lf 35738221977629)) (node (lf 105181121517887267174711324) (lf 1004418175557320724) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1153060609606975708) (lf 93465468026892) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270353) (lf 13422362648) (lf 972885278631592004) (lf 270353)) (node (lf 13490495625) (lf 138553095848026) (lf 13490495625) (lf 13490495625)) (node (lf 66528037642341) (lf 1004403883919212594) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391773) (lf 9002758786880050085908) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79791760605864921497911300) (lf 3162467) (lf 1062950674377408548) (lf 79791760605864921497911300)) (node (lf 92487031319405306755432466) (lf 6641611578635998052380) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102158438020456222141603906) (lf 136347495596096) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896691) (lf 828737101985054728) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 14631067738) (lf 1062940778773151782) (lf 14161207443)) (node (lf 1515577) (lf 963869282075574312) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 860278797419986952) (lf 8120901705) (lf 8120901705)) (node (lf 136905775325369) (lf 7748515291257270468616) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15944730714125) (lf 8043681215233716191248) (lf 8117513249515194957880) (lf 15944730714125)) (node (lf 70922862567481) (lf 12214501430) (lf 70922862567481) (lf 70922862567481)) (node (lf 843877) (lf 107764957872164) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 118753161871372) (lf 2023663) (lf 2023663))) (node (node (lf 10773348927598900822020) (lf 981883680853491736) (lf 8707854110164899299410) (lf 10773348927598900822020)) (node (lf 120410416439435) (lf 927840484519837748) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960523) (lf 1004413779926663224) (lf 7449960523) (lf 7449960523)) (node (lf 3244331) (lf 7969822183543728963604) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 9002920916466635718676) (lf 1204359)) (node (lf 57728185999397) (lf 963880277192015896) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315497029) (lf 900819985864589366) (lf 7315497029) (lf 7315497029)) (node (lf 13429788193594314408012) (lf 909834889686761540) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 11476885643) (lf 3342709) (lf 115455700910116) (lf 11476885643)) (node (lf 29140480991253) (lf 1134992876326354972) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 1135017065582329928) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434528969722038816768052) (lf 828737101985251336) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 98966046916740) (lf 1116971880478343184) (lf 8707809052178392956970) (lf 98966046916740)) (node (lf 66524279021593) (lf 138546787123240) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510733439179) (lf 122607894986764) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 81366276538380) (lf 16846315739) (lf 16846315739))) (node (node (lf 270359) (lf 85764591550488) (lf 990902974870536252) (lf 270359)) (node (lf 112163609419908) (lf 16643981376) (lf 112163609419908) (lf 112163609419908)) (node (lf 1876069) (lf 882810541465698342) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 1098993765584617484) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 91263491948580) (lf 4630814725)) (node (lf 1053937981793255562) (lf 119852807913496) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 129757137707210) (lf 918836583665762362) (lf 129757137707210) (lf 129757137707210)) (node (lf 1957999) (lf 1004423676739420234) (lf 1957999) (lf 1957999))) (node (node (lf 9731956875) (lf 3359103) (lf 9002812839971183280166) (lf 9731956875)) (node (lf 134702591025301) (lf 963856087936303132) (lf 134702591025301) (lf 134702591025301)) (node (lf 1540295949653041234) (lf 9150548943038434689100) (lf 1540295949653041234) (lf 1540295949653041234)) (node (lf 8121147507) (lf 8707610875103090622472) (lf 8121147507) (lf 8121147507))) (node (node (lf 13745439023113) (lf 963849490866176016) (lf 8117450195821876772914) (lf 13745439023113)) (node (lf 138001260044443) (lf 119852807913512) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241869901) (lf 122605478903828) (lf 6241869901) (lf 6241869901)) (node (lf 114852675792889672658288700) (lf 118753161674764) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1826967) (lf 112155286634520) (lf 134148204068924) (lf 1826967)) (node (lf 1646665) (lf 13825114190) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 1004400584847409194) (lf 7449944167) (lf 7449944167)) (node (lf 3244301) (lf 945837291111481364) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 972875381952888868) (lf 11208417415)) (node (lf 1425552) (lf 100066027552796) (lf 1425552) (lf 1425552)) (node (lf 630801) (lf 112155823800384) (lf 630801) (lf 630801)) (node (lf 7584194665) (lf 1062972122102333528) (lf 7584194665) (lf 7584194665))) (node (node (lf 87970662170760) (lf 10939433000) (lf 7748515307749944885286) (lf 87970662170760)) (node (lf 135802102669491) (lf 688168) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106603545) (lf 1135043453861691476) (lf 48934106603545) (lf 48934106603545)) (node (lf 66528440393833) (lf 7969822176946659196936) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6107389979) (lf 810727103401459728) (lf 1062950674377441336) (lf 6107389979)) (node (lf 11658630518499585720348) (lf 109963242962996) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 139103053652125) (lf 122605479460884) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056887) (lf 97863514603532) (lf 1056887) (lf 1056887))) (node (node (lf 303139) (lf 14362001432) (lf 8707854102468317904964) (lf 303139)) (node (lf 1663051) (lf 9297969756748374245422) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 1004413779524010034) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490079) (lf 8707628896098669903892) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110510650499205) (lf 3211625) (lf 118753161871396) (lf 110510650499205)) (node (lf 102816485367955) (lf 7379508363183486566428) (lf 102816485367955) (lf 102816485367955)) (node (lf 133605361377491) (lf 1135043453861691456) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 945830694041518088) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 98966985769012) (lf 828755793951522858) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 900819985864507432) (lf 66524279136309) (lf 66524279136309)) (node (lf 136903762043081) (lf 1004410478170505224) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956054201) (lf 9002893888271801679880) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 51129505521677) (lf 918813494458548240) (lf 972878681561825336) (lf 51129505521677)) (node (lf 11806492703664705601568) (lf 12482773050) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 843843) (lf 118760074313764) (lf 843843) (lf 843843)) (node (lf 1958079) (lf 134148203708428) (lf 1958079) (lf 1958079))) (node (node (lf 56628540203047) (lf 918834384642424856) (lf 9003074072938827055186) (lf 56628540203047)) (node (lf 981897982156300426) (lf 1080962874132135988) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7181262891) (lf 105015709335608) (lf 7181262891) (lf 7181262891)) (node (lf 3440943) (lf 9002839851673342902292) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 81370840268820) (lf 548869)) (node (lf 819750800901554310) (lf 1135009369000722456) (lf 1098999263142936668) (lf 819750800901554310)) (node (lf 5167996997) (lf 7600977391653600460852) (lf 5167996997) (lf 5167996997)) (node (lf 16040943819) (lf 122608700391484) (lf 16040943819) (lf 16040943819))) (node (node (lf 109960827576454) (lf 3195245) (lf 909834881834975268) (lf 109960827576454)) (node (lf 8929043885775664726162) (lf 837755296893321244) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 133055269986450) (lf 9150503904843137646664) (lf 133055269986450) (lf 133055269986450)) (node (lf 9224480056519836713138) (lf 6124985639985762959368) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801155093) (lf 1080976071694614604) (lf 828755796904312874) (lf 46732801155093)) (node (lf 66524279136297) (lf 102258876825640) (lf 66524279136297) (lf 66524279136297)) (node (lf 136354006221000) (lf 122604674154504) (lf 136354006221000) (lf 136354006221000)) (node (lf 1153058410315055288) (lf 945830695518486536) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85837127663781805736280084) (lf 9298077826646756917264) (lf 9003002001051137835064) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 119859250413626) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 129749620351012) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 107759119400972) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 729663413244969092) (lf 3195205) (lf 9002956945263654748180) (lf 729663413244969092)) (node (lf 1400875) (lf 112155823800344) (lf 1400875) (lf 1400875)) (node (lf 59929625468997) (lf 7600959378354602573878) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127639757) (lf 1004421477313478724) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42333143965709) (lf 3473785) (lf 1098997064119549988) (lf 42333143965709)) (node (lf 64325524332597) (lf 8855337961075482624028) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327403610181) (lf 927853679062138956) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028069) (lf 972852292208590856) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3691192343) (lf 8043483056850111528976) (lf 7969822200036403380274) (lf 3691192343)) (node (lf 16644513972) (lf 1117002666804314152) (lf 16644513972) (lf 16644513972)) (node (lf 138003407855819) (lf 115461539381260) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 945837291111350284) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319067) (lf 918820090991050776) (lf 115455700910140) (lf 1319067)) (node (lf 15503843529) (lf 117661166649416) (lf 15503843529) (lf 15503843529)) (node (lf 7852630117) (lf 1004418176765280294) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 120953259130892) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3293523) (lf 91266444738596) (lf 1105927)) (node (lf 61026049810471) (lf 1135026961187029016) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893197967) (lf 9298086856935755857978) (lf 13893197967) (lf 13893197967)) (node (lf 16175194343) (lf 1004421478253002834) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 10939924496) (lf 8117396146029278461990) (lf 13892706443)) (node (lf 134152566751380) (lf 9298140883638609985564) (lf 134152566751380) (lf 134152566751380)) (node (lf 135804250415315) (lf 963883575726997582) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130803) (lf 7748398197666958622728) (lf 16712130803) (lf 16712130803))) (node (node (lf 48932092846101) (lf 9664200720) (lf 8117540267814424346674) (lf 48932092846101)) (node (lf 9224227823600260169882) (lf 1117024657037197352) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820749) (lf 828743699524943892) (lf 6241820749) (lf 6241820749)) (node (lf 139105067180253) (lf 91263491948556) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2214830105) (lf 136347495235608) (lf 8707773037675025088580) (lf 2214830105)) (node (lf 48933166948361) (lf 14630469716) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023655) (lf 1004410480452206634) (lf 2023655) (lf 2023655)) (node (lf 3293461) (lf 1098959680723779604) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40133315338247) (lf 3318163) (lf 101159096746020) (lf 40133315338247)) (node (lf 1466419) (lf 113260167282716) (lf 1466419) (lf 1466419)) (node (lf 12396716463577138528272) (lf 113255335444544) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 140753663541484) (lf 1099000919389798492) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5570256915) (lf 12215148598) (lf 909818391173873702) (lf 5570256915)) (node (lf 135801968418983) (lf 16912449576) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106505241) (lf 122608700391487) (lf 48934106505241) (lf 48934106505241)) (node (lf 66527500640313) (lf 882780298319200264) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627475) (lf 927820693310537744) (lf 8117450199120411656248) (lf 12550627475)) (node (lf 516155) (lf 136351522422836) (lf 516155) (lf 516155)) (node (lf 1135028616763637916) (lf 122606686879780) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105583) (lf 972878680487821324) (lf 2105583) (lf 2105583))) (node (node (lf 1400995) (lf 819754091852234776) (lf 8117540281008563880010) (lf 1400995)) (node (lf 99740291233316286277107722) (lf 9297978767246163886132) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 108807751488355205487591464) (lf 1062972119552196658) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260709) (lf 801722104512135188) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 7969876226739257507860) (lf 286739)) (node (lf 31338833174565) (lf 5637668888) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132458688581) (lf 9298077846437966217268) (lf 51132458688581) (lf 51132458688581)) (node (lf 15772246187) (lf 122610042732604) (lf 15772246187) (lf 15772246187))) (node (node (lf 1812045835) (lf 3285391) (lf 107759119400996) (lf 1812045835)) (node (lf 33538930286643) (lf 9150422815860589019164) (lf 33538930286643) (lf 33538930286643)) (node (lf 48933972369477) (lf 8855365006862502707272) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867109) (lf 7231790284410349322248) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 83418980840614172431630340) (lf 79167521751056) (lf 7453367404769078444074) (lf 83418980840614172431630340)) (node (lf 66524816023605) (lf 112155286831144) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398278171) (lf 122605478772748) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389615675) (lf 972852293282758664) (lf 8389615675) (lf 8389615675))) (node (node (lf 87971467575444) (lf 9150512881256066826256) (lf 945863679390810172) (lf 87971467575444)) (node (lf 97926681115941660810297348) (lf 13422362688) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 860280998456541222) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 990902974870536204) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 990873288862040084) (lf 2483101701)) (node (lf 10994736881380117200906) (lf 1117004865827602456) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121509793849541) (lf 8855355989767643299894) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104127590605) (lf 1062957277017636932) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9887797112474236461066) (lf 3219847) (lf 134148204068900) (lf 9887797112474236461066)) (node (lf 33538661720085) (lf 8855355975473992138780) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995510293) (lf 9150512914241415659596) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461982863588) (lf 1098953083654012936) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838921751) (lf 819734300642836496) (lf 945853783786094642) (lf 5838921751)) (node (lf 32439015923739) (lf 1080976068271767592) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675210) (lf 122610311200780) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889558077) (lf 1098959680723648524) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1826977) (lf 1080949679992307736) (lf 118754235842620) (lf 1826977)) (node (lf 15503909071) (lf 113263388508236) (lf 15503909071) (lf 15503909071)) (node (lf 7852564517) (lf 1004423674323501094) (lf 7852564517) (lf 7852564517)) (node (lf 3178761) (lf 1099008059235991564) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3424597) (lf 93462515236900) (lf 2617368583)) (node (lf 11745452175) (lf 837755296490520604) (lf 11745452175) (lf 11745452175)) (node (lf 7583948873) (lf 9298276008120105762874) (lf 7583948873) (lf 7583948873)) (node (lf 16040943791) (lf 1098993770618060882) (lf 16040943791) (lf 16040943791))) (node (node (lf 7600842263877932630150) (lf 10940022812) (lf 882796790993616934) (lf 7600842263877932630150)) (node (lf 30239992635415) (lf 12080021544) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 9298239990318203011150) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880279) (lf 7231925392399170682888) (lf 16577880279) (lf 16577880279))) (node (node (lf 84628054252196339615170568) (lf 9664364560) (lf 9003074055346641010738) (lf 84628054252196339615170568)) (node (lf 33539064504349) (lf 11677466670) (lf 33539064504349) (lf 33539064504349)) (node (lf 6241755165) (lf 882810540257738772) (lf 6241755165) (lf 6241755165)) (node (lf 139104664527069) (lf 91266444738572) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4362346521) (lf 12214255640) (lf 8707809066472044118084) (lf 4362346521)) (node (lf 7047028745) (lf 131955757547606) (lf 7047028745) (lf 7047028745)) (node (lf 66527500755017) (lf 122606955855914) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424537) (lf 7748380189865518874644) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40134926016521) (lf 3490145) (lf 972878680487821348) (lf 40134926016521)) (node (lf 63225878470707) (lf 131951865233436) (lf 63225878470707) (lf 63225878470707)) (node (lf 63228026216531) (lf 117653516222528) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896979) (lf 666607512983797768) (lf 7986896979) (lf 7986896979))) (node (node (lf 12013707411) (lf 13691543628) (lf 8117540261217354580006) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 918833285130780712) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 122604673400840) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955257345633878072) (lf 74773770502152) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14698373275) (lf 7527172381168909221904) (lf 7969903268128231079992) (lf 14698373275)) (node (lf 1564855) (lf 109963377180726) (lf 1564855) (lf 1564855)) (node (lf 1827023) (lf 122607894986788) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 1098979471933243404) (lf 2056431) (lf 2056431))) (node (node (lf 10773348927599102173218) (lf 927840484519739416) (lf 8707836095766389784658) (lf 10773348927599102173218)) (node (lf 129207314784459) (lf 9297996781644673400884) (lf 129207314784459) (lf 129207314784459)) (node (lf 8255283307) (lf 882810542673657912) (lf 8255283307) (lf 8255283307)) (node (lf 3424553) (lf 7231952420594004721684) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 9002893894868871446548) (lf 1204357)) (node (lf 57728185999399) (lf 918844280247222296) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132458688525) (lf 1080962874132299828) (lf 51132458688525) (lf 51132458688525)) (node (lf 110016824881924623630630988) (lf 14966128700) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5033517067) (lf 3195253) (lf 1098989367538040868) (lf 5033517067)) (node (lf 33538661834789) (lf 85767544635420) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327672045651) (lf 981894675970031688) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329169461) (lf 9002677715489687502856) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 810733704834072708) (lf 918813493921251344) (lf 909820590197129258) (lf 810733704834072708)) (node (lf 35737953443865) (lf 119852807749672) (lf 35737953443865) (lf 35737953443865)) (node (lf 12765696388745191374922) (lf 122606686879756) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16980599019) (lf 1062924286098735112) (lf 16980599019) (lf 16980599019))) (node (node (lf 120956816408724) (lf 1134986279256752144) (lf 1062957271447273532) (lf 120956816408724)) (node (lf 125907571875973) (lf 14362001472) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925283) (lf 1004403883113906214) (lf 1925283) (lf 1925283)) (node (lf 17249018097) (lf 972892974139195404) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630618117) (lf 3260747) (lf 9003074038853966594068) (lf 4630618117)) (node (lf 129205167022219) (lf 1117005965339246616) (lf 129205167022219) (lf 129205167022219)) (node (lf 1062970472097464516) (lf 981884780365381686) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1135039063399416012) (lf 1004418179181199434) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 5301723147) (lf 3441021) (lf 7453250308979743342630) (lf 5301723147)) (node (lf 101716973740181) (lf 7896134290838605381660) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632852) (lf 1117004865827668044) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041812513980596) (lf 7969741112153366380552) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14429642887) (lf 918813493921382416) (lf 1062947375842558002) (lf 14429642887)) (node (lf 102816351084699) (lf 1080977167783411752) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 134153237331980) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 107756703219724) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1826971) (lf 100059182333976) (lf 1062970465587003452) (lf 1826971)) (node (lf 126457663258758) (lf 131955086458956) (lf 126457663258758) (lf 126457663258758)) (node (lf 16443547845) (lf 1062972118746890278) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 81367887282196) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122439) (lf 3424599) (lf 1098971775351734308) (lf 1122439)) (node (lf 96218744414351) (lf 85767544438812) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583948817) (lf 1080973869248479296) (lf 7583948817) (lf 7583948817)) (node (lf 8855513644349823500462) (lf 118760074444888) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140957193) (lf 100066497314856) (lf 1062940778772791334) (lf 1140957193)) (node (lf 93696104730989123407757334) (lf 13422362664) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 1117012562409111636) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 7231952413996934955016) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946378251) (lf 138548129792016) (lf 972878680487854136) (lf 1946378251)) (node (lf 68723839311925) (lf 100067638165556) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053766861) (lf 972882532805312532) (lf 139103053766861) (lf 139103053766861)) (node (lf 1153060609606910172) (lf 828760191729549324) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 532513) (lf 13690830872) (lf 8707836088069808390212) (lf 532513)) (node (lf 14564270217) (lf 136355548954736) (lf 14564270217) (lf 14564270217)) (node (lf 66528037642313) (lf 122607492366386) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490077) (lf 6789167512429386874900) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79791760605869319544422404) (lf 3309923) (lf 1098979471933243428) (lf 79791760605869319544422404)) (node (lf 102816619602099) (lf 6715425576528734748700) (lf 102816619602099) (lf 102816619602099)) (node (lf 102158438002440724053245970) (lf 138546787287104) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846332147) (lf 74770817318920) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013756563) (lf 16107462768) (lf 1098969576328986662) (lf 12013756563)) (node (lf 35737953558581) (lf 1080962874132037672) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973286937) (lf 1004393985495842824) (lf 5973286937) (lf 5973286937)) (node (lf 141303956283609) (lf 7969876220142187741192) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 51129237069837) (lf 8855337954478412857360) (lf 945857083797553208) (lf 51129237069837)) (node (lf 11806208975238779568160) (lf 131953610063926) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 876645) (lf 122608700391460) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 120952453562380) (lf 2023647) (lf 2023647))) (node (node (lf 1368103) (lf 1080962874132037656) (lf 9003002015344788996178) (lf 1368103)) (node (lf 129206509461643) (lf 98961684168756) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449960491) (lf 1004418177973239864) (lf 7449960491) (lf 7449960491)) (node (lf 3309867) (lf 8117396136133673811988) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 7969939277134040809492) (lf 1335431)) (node (lf 57727112224777) (lf 1080973869248479256) (lf 57727112224777) (lf 57727112224777)) (node (lf 5167947789) (lf 918834384642506806) (lf 5167947789) (lf 5167947789)) (node (lf 13429788191944845590604) (lf 1004413780731969604) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13624369291) (lf 3252619) (lf 1062964968028782628) (lf 13624369291)) (node (lf 64324987412517) (lf 7527172387765978988572) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158293) (lf 9150548940839411433544) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676543674628493180980) (lf 74770817515528) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 810733704834072708) (lf 1134986279256260624) (lf 8117540263416377835562) (lf 810733704834072708)) (node (lf 136901614297269) (lf 918844280247222312) (lf 136901614297269) (lf 136901614297269)) (node (lf 138003542139091) (lf 14965768204) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 828743699054886924) (lf 16846315707) (lf 16846315707))) (node (node (lf 221207) (lf 10469212184) (lf 111057654333500) (lf 221207)) (node (lf 1026932878649892996) (lf 16912449600) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7315726437) (lf 1004410480183771174) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 990910671452045324) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3162451) (lf 882796790993436708) (lf 10000343173)) (node (lf 1053944578863022218) (lf 131948912214040) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 129757137707204) (lf 927843783054721082) (lf 129757137707204) (lf 129757137707204)) (node (lf 7584210991) (lf 122609103339594) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956871) (lf 3383707) (lf 828753594928267302) (lf 9731956871)) (node (lf 101167217918100) (lf 981870486714220572) (lf 101167217918100) (lf 101167217918100)) (node (lf 1540279456911474710) (lf 8855419052257054507084) (lf 1540279456911474710) (lf 1540279456911474710)) (node (lf 8121147479) (lf 9002758780282980319240) (lf 8121147479) (lf 8121147479))) (node (node (lf 31337759301653) (lf 1116971880478474256) (lf 9002893911361545863218) (lf 31337759301653)) (node (lf 855786745484361882) (lf 131948912214056) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389369947) (lf 860278798225293332) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672121417788) (lf 6979616780) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564815) (lf 113254932480024) (lf 1099008059235991612) (lf 1564815)) (node (lf 5973286981) (lf 131955220676686) (lf 5973286981) (lf 5973286981)) (node (lf 7986815079) (lf 828755794152849450) (lf 7986815079) (lf 7986815079)) (node (lf 3293453) (lf 972858889278357524) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1237127) (lf 3440987) (lf 990889780730806308) (lf 1237127)) (node (lf 1966254) (lf 102265050841116) (lf 1966254) (lf 1966254)) (node (lf 925769) (lf 981896874993221696) (lf 925769) (lf 925769)) (node (lf 8657969261) (lf 1098997069152944216) (lf 8657969261) (lf 8657969261))) (node (node (lf 1204243) (lf 136350381572136) (lf 7969876236634862157862) (lf 1204243)) (node (lf 101717107859607) (lf 14362001448) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 9150566962934502342742) (lf 5973401673) (lf 5973401673)) (node (lf 70926621122665) (lf 8117396129536604045320) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537361555) (lf 819734301314039824) (lf 1098979471933276216) (lf 10537361555)) (node (lf 11658900736126696767540) (lf 112162266251316) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 138553297944780) (lf 1062930883168165908) (lf 138553297944780) (lf 138553297944780)) (node (lf 1007735) (lf 1098976173398310924) (lf 1007735) (lf 1007735))) (node (node (lf 319523) (lf 14630469656) (lf 9003002007648207601732) (lf 319523)) (node (lf 50033081294923) (lf 9297996778346138517550) (lf 50033081294923) (lf 50033081294923)) (node (lf 108807751488355205487820872) (lf 972882534818578482) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522847) (lf 9002776801278559600660) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79174032212100) (lf 3228009) (lf 120952453562404) (lf 79174032212100)) (node (lf 133603213615283) (lf 7527082315773431414812) (lf 133603213615283) (lf 133603213615283)) (node (lf 120410953375891) (lf 7600977402648716738632) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 972852292208394248) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 1135006070465912884) (lf 7231952432688632627242) (lf 1220629)) (node (lf 35737953558569) (lf 918834384642424872) (lf 35737953558569) (lf 35737953558569)) (node (lf 136354006221000) (lf 1004413776705437704) (lf 136354006221000) (lf 136354006221000)) (node (lf 1153058410315284696) (lf 7969903241739952013320) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 33537050976269) (lf 7896125277042280857616) (lf 8707836081472738623544) (lf 33537050976269)) (node (lf 11806492703664705568800) (lf 109963645616186) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 843811) (lf 122610042732580) (lf 843811) (lf 843811)) (node (lf 9445859000902036996286) (lf 909834881834975244) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88859811084653856798556166) (lf 927841584031383576) (lf 990910672257384536) (lf 88859811084653856798556166)) (node (lf 1053955576194228362) (lf 1135006070465888308) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16040960235) (lf 122607895380024) (lf 16040960235) (lf 16040960235)) (node (lf 3506479) (lf 882786895388966932) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 1062930883168141332) (lf 90119)) (node (lf 1035927981531652258) (lf 109955995140120) (lf 1099008059235991656) (lf 1035927981531652258)) (node (lf 6241755211) (lf 918833285667848244) (lf 6241755211) (lf 6241755211)) (node (lf 16040943787) (lf 122609103093820) (lf 16040943787) (lf 16040943787))) (node (node (lf 109960827576452) (lf 3244397) (lf 945863679390810148) (lf 109960827576452)) (node (lf 8929061900174174208146) (lf 7527109337371195686940) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 133055538421906) (lf 9298077857433082495048) (lf 133055538421906) (lf 133055538421906)) (node (lf 2007157) (lf 6272559592575707807752) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 1080976068271767619) (lf 8707691958588081111082) (lf 46732801187861)) (node (lf 66524279136281) (lf 102260219002920) (lf 66524279136281) (lf 66524279136281)) (node (lf 16644776136) (lf 1062972116733624328) (lf 16644776136) (lf 16644776136)) (node (lf 1153058410180837560) (lf 8707809033486695284744) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 85837127663781805736280076) (lf 927820693713305616) (lf 1062950674377801784) (lf 85837127663781805736280076)) (node (lf 97926681115943860034904130) (lf 131953878499386) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 129757338239012) (lf 1925349) (lf 1925349)) (node (lf 1056889) (lf 1062957271447273484) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1089541) (lf 3227973) (lf 8117540251321749930004) (lf 1089541)) (node (lf 58827831894059) (lf 963882476215304216) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132458639373) (lf 8855337975369133785142) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104396091621) (lf 1004423676336767044) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887580933094851559428) (lf 3506553) (lf 120953259130916) (lf 9887580933094851559428)) (node (lf 31339638464533) (lf 9298059818845317169180) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 7896134317226884448332) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104933028021) (lf 990866690986508296) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5838675991) (lf 9297861653864642740240) (lf 828760194950823986) (lf 5838675991)) (node (lf 1531963) (lf 1135017065582231592) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 122609640030220) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 972858889278226444) (lf 2072701) (lf 2072701))) (node (node (lf 1319063) (lf 927827290380009496) (lf 1062964968028782652) (lf 1319063)) (node (lf 13893181575) (lf 131954818023496) (lf 13893181575) (lf 13893181575)) (node (lf 7315693637) (lf 972882534013272102) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 1062970465587003404) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3342675) (lf 1062940778772611108) (lf 1006706695)) (node (lf 11142328850567594852366) (lf 1117024657037197336) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998050958) (lf 1116994970223018042) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194319) (lf 1004423677276291154) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222791) (lf 10939072536) (lf 828753597881057318) (lf 11745222791)) (node (lf 134152768102548) (lf 9298239962830412316700) (lf 134152768102548) (lf 134152768102548)) (node (lf 119311441748119) (lf 981897974504915022) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130791) (lf 7969759126551875895304) (lf 16712130791) (lf 16712130791))) (node (node (lf 48932092846089) (lf 109960827043856) (lf 9002983983354093436978) (lf 48932092846089)) (node (lf 35738222026805) (lf 98967723868206) (lf 35738222026805) (lf 35738222026805)) (node (lf 8389369941) (lf 860288693830090772) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719085) (lf 882796790993436684) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4362346525) (lf 138546786926616) (lf 7969939303522319876164) (lf 4362346525)) (node (lf 57729259970569) (lf 16107044948) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 909832139498405930) (lf 16577781927) (lf 16577781927)) (node (lf 3326229) (lf 6789149498030877360148) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40133852209159) (lf 3375457) (lf 882806686598234148) (lf 40133852209159)) (node (lf 32439284441139) (lf 10469670940) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 1080977167783411776) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 129757338239080) (lf 1990771) (lf 1990771))) (node (node (lf 5570453523) (lf 12483584058) (lf 945847188192903206) (lf 5570453523)) (node (lf 135801968320663) (lf 819754091852234792) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882073) (lf 122609103093823) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445950812216) (lf 945830694041911304) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698111123) (lf 79170474868752) (lf 882806689014251576) (lf 14698111123)) (node (lf 516151) (lf 138550545711156) (lf 516151) (lf 516151)) (node (lf 138553297830044) (lf 122606955348004) (lf 138553297830044) (lf 138553297830044)) (node (lf 2105567) (lf 990893079265738764) (lf 2105567) (lf 2105567))) (node (node (lf 1466531) (lf 98960341893144) (lf 8707854105766852788298) (lf 1466531)) (node (lf 120410416455883) (lf 837768491032854580) (lf 120410416455883) (lf 120410416455883)) (node (lf 108807751488355205353373736) (lf 1098983324385181746) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309861) (lf 8707664924895688933396) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 8117450179329202356244) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 131948912050200) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710789) (lf 8855364995867386429492) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 122610311200828) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 3482023) (lf 1062957271447273508) (lf 2885787659)) (node (lf 31339638579237) (lf 9297996768450533867548) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610195) (lf 9150512912042392404040) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867093) (lf 7748299118475156291592) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 83418980840616371454885892) (lf 9663873040) (lf 7969876238833885413418) (lf 83418980840616371454885892)) (node (lf 31339638497305) (lf 113254932676648) (lf 31339638497305) (lf 31339638497305)) (node (lf 67626206978123) (lf 12818087948) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255266907) (lf 8707836055084459556872) (lf 8255266907) (lf 8255266907))) (node (node (lf 990879889489084564) (lf 963849490866536464) (lf 972885277557686332) (lf 990879889489084564)) (node (lf 97926681115943859833552900) (lf 13690830912) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 860285396503117862) (lf 1990887) (lf 1990887)) (node (lf 1056833) (lf 111057654333452) (lf 1056833) (lf 1056833)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 9003001981259928535060) (lf 4630585349)) (node (lf 102816082649227) (lf 113255335444504) (lf 102816082649227) (lf 102816082649227)) (node (lf 130305886871749) (lf 927841584434233398) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167116) (lf 1062972120760156228) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9887797112474035109892) (lf 3375485) (lf 1099008059235991588) (lf 9887797112474035109892)) (node (lf 64325524299813) (lf 9150503880653881835548) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327672045589) (lf 963882476215369804) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298276040563618513076) (lf 6789149491433807593480) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12282159251) (lf 837748699420753936) (lf 972875381952970802) (lf 12282159251)) (node (lf 67623924949035) (lf 1117004865827602472) (lf 67623924949035) (lf 67623924949035)) (node (lf 8191345281055680184474) (lf 12818645004) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 91262015537164) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269911) (lf 1134992876326060056) (lf 1062968266563715132) (lf 1269911)) (node (lf 14430101639) (lf 13690896460) (lf 14430101639) (lf 14430101639)) (node (lf 6778560549) (lf 105014501376038) (lf 6778560549) (lf 6778560549)) (node (lf 3211529) (lf 747678904554389524) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3539285) (lf 882798990016725028) (lf 9597689991)) (node (lf 16040452267) (lf 85766202261532) (lf 16040452267) (lf 16040452267)) (node (lf 5302198289) (lf 918844280247222336) (lf 5302198289) (lf 5302198289)) (node (lf 16040911055) (lf 1099000918718709842) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 327715) (lf 972868784883204134) (lf 1187857)) (node (lf 65424633258023) (lf 12214255656) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430134423) (lf 981902372551442516) (lf 14430134423) (lf 14430134423)) (node (lf 16577880247) (lf 7969795155348894924808) (lf 16577880247) (lf 16577880247))) (node (node (lf 84628054252200188107210760) (lf 117657408552976) (lf 882806686598266936) (lf 84628054252200188107210760)) (node (lf 68723570860085) (lf 11677630510) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389369885) (lf 1004410478975811604) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345131228) (lf 909820588183601164) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270361) (lf 12482723864) (lf 9002956971651933814852) (lf 270361)) (node (lf 57730333745161) (lf 138552827412566) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500754985) (lf 1062972119015325738) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490073) (lf 747678908983590932) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40134926082057) (lf 3514795) (lf 990893079265738788) (lf 40134926082057)) (node (lf 92487031319406406334308386) (lf 136349911810076) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 50033618214931) (lf 119852807913536) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332403) (lf 74769206706184) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161191059) (lf 13825761358) (lf 972868785957175334) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 927840484519739432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865737) (lf 1004384089891045384) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775554777) (lf 1062924286098374664) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8043618171440365453450) (lf 7600959357463881646096) (lf 909828286778523704) (lf 8043618171440365453450)) (node (lf 1564847) (lf 112162400469046) (lf 1564847) (lf 1564847)) (node (lf 761945) (lf 12818284580) (lf 761945) (lf 761945)) (node (lf 2056415) (lf 107756703416332) (lf 2056415) (lf 2056415))) (node (node (lf 10773348921001831055364) (lf 98961684070424) (lf 9002984000946279481426) (lf 10773348921001831055364)) (node (lf 120410282221707) (lf 900818886352961588) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315742795) (lf 1004410481391730744) (lf 7315742795) (lf 7315742795)) (node (lf 3457321) (lf 7453313349478921994260) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 909808495569223700) (lf 1335429)) (node (lf 57727112241161) (lf 927851479636181016) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 1135006070466052148) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788193594314408036) (lf 129757338239036) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476787339) (lf 3277173) (lf 972892974139195428) (lf 11476787339)) (node (lf 33538661834773) (lf 1080949679992602652) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995624981) (lf 1080973869248577608) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389332) (lf 747672307484622856) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 85771907383428) (lf 79170474541072) (lf 8117513241818613563434) (lf 85771907383428)) (node (lf 66524816023593) (lf 131948912050216) (lf 66524816023593) (lf 66524816023593)) (node (lf 12765696388745191374874) (lf 122607492284428) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16980599003) (lf 1098953083654569992) (lf 16980599003) (lf 16980599003))) (node (node (lf 120957017759892) (lf 8855419019271705673744) (lf 1098986069003108412) (lf 120957017759892)) (node (lf 125907840311429) (lf 14630469696) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990819) (lf 105014501015590) (lf 1990819) (lf 1990819)) (node (lf 141304157634800) (lf 115455700910092) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 2483200005) (lf 3293515) (lf 801731996492808228) (lf 2483200005)) (node (lf 837765199679471754) (lf 1135020364117164056) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120960038027460) (lf 8855401025763917086774) (lf 120960038027460) (lf 120960038027460)) (node (lf 1135037413930598604) (lf 972888583004946506) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5301723143) (lf 3506557) (lf 6789203551122010554406) (lf 5301723143)) (node (lf 134702591025331) (lf 8855364982673246896156) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400518164) (lf 1135019264605585484) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135043461982748852) (lf 8117315064743311228936) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14429905047) (lf 927820693310341136) (lf 1098976173398392882) (lf 14429905047)) (node (lf 138001260109995) (lf 1117005965339246632) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 134155384815628) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 111055640756236) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237135) (lf 4295295000) (lf 1098999263142838332) (lf 1237135)) (node (lf 126458200129670) (lf 136353133035596) (lf 126458200129670) (lf 126458200129670)) (node (lf 134156258156740) (lf 1098983323579875366) (lf 134156258156740) (lf 134156258156740)) (node (lf 3178765) (lf 882786895388770324) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 828760191729549348) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 1134992876326158364) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 630857) (lf 1117002666804314176) (lf 630857) (lf 630857)) (node (lf 1974385) (lf 122610042863704) (lf 1974385) (lf 1974385))) (node (node (lf 9731956873) (lf 102265520603176) (lf 1098969576328626214) (lf 9731956873)) (node (lf 101717107957927) (lf 13690830888) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401685) (lf 1135026961187029076) (lf 5973401685) (lf 5973401685)) (node (lf 9150697582724241866934) (lf 7453313342881852227592) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3959660571) (lf 6715425569931664982032) (lf 990893079265771576) (lf 3959660571)) (node (lf 68723839311901) (lf 102266661453876) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733389981) (lf 1004421474092253204) (lf 121510733389981) (lf 121510733389981)) (node (lf 1139548161054703836) (lf 97860561813516) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10805813393) (lf 13825064984) (lf 9002983993249698086980) (lf 10805813393)) (node (lf 119310502109321) (lf 138554572243056) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642281) (lf 882810542271004722) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359007) (lf 765693304540315668) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79791760605869320014209028) (lf 3342691) (lf 107756703416356) (lf 79791760605869320014209028)) (node (lf 100617462112403) (lf 6862999529118679597084) (lf 100617462112403) (lf 100617462112403)) (node (lf 102158438020455122562727954) (lf 1117024657037197376) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662547) (lf 882780298318807048) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161240211) (lf 16644333688) (lf 7453286339975785627690) (lf 14161240211)) (node (lf 31339772813353) (lf 1135006070465789992) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120901657) (lf 1004403881100640264) (lf 8120901657) (lf 8120901657)) (node (lf 141303956283577) (lf 8117450172732132589576) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 18143888187405) (lf 9298059812248247402512) (lf 9002956965054864048184) (lf 18143888187405)) (node (lf 11806492703664705601592) (lf 136351656640566) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 876647) (lf 122609103093796) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 6979813388) (lf 2023615) (lf 2023615))) (node (node (lf 30239724216359) (lf 100059853537304) (lf 1062964968028962898) (lf 30239724216359)) (node (lf 129207314768011) (lf 963869282075672628) (lf 129207314768011) (lf 129207314768011)) (node (lf 8255266891) (lf 972882535221231672) (lf 8255266891) (lf 8255266891)) (node (lf 3359023) (lf 828743702276407316) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 8117513229723985657876) (lf 1204363)) (node (lf 57728185999369) (lf 1117002666804314136) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315628109) (lf 927841584031465526) (lf 7315628109) (lf 7315628109)) (node (lf 13429788193594314358860) (lf 945863686705791044) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13624500363) (lf 3375481) (lf 1098993765584617508) (lf 13624500363)) (node (lf 64324987412501) (lf 7600959364060951412764) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133264076869) (lf 8855419050058031251528) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104933028083) (lf 882780298319003656) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 98966516703364) (lf 702640709391581200) (lf 1098971775352242218) (lf 98966516703364)) (node (lf 12416630964) (lf 927851479636181032) (lf 12416630964) (lf 12416630964)) (node (lf 121510733439131) (lf 107764957872140) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250203) (lf 81367887151116) (lf 16846250203) (lf 16846250203))) (node (node (lf 221199) (lf 837755296490422296) (lf 1062960569982206012) (lf 221199)) (node (lf 125357748953220) (lf 112163608428616) (lf 125357748953220) (lf 125357748953220)) (node (lf 7852597349) (lf 909832139229970470) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 118754235842572) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3195219) (lf 909818389160312868) (lf 13221568645)) (node (lf 8633913991695749628042) (lf 136347495596056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 1080966172667019322) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 1062972121162809418) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745239183) (lf 3441023) (lf 7231952430489609371686) (lf 11745239183)) (node (lf 134152768102578) (lf 1080949679992766492) (lf 134152768102578) (lf 134152768102578)) (node (lf 12618104419557713788950) (lf 9150666036628746534988) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147447) (lf 6789167505832317108232) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945346069) (lf 1134986279256391696) (lf 9002920932959310135346) (lf 48929945346069)) (node (lf 1126004372998078634) (lf 136347495596072) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241869853) (lf 1004393986301149204) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792886373586534460) (lf 129749620129804) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1826959) (lf 5637472280) (lf 7969903274725300846660) (lf 1826959)) (node (lf 7047028805) (lf 136353267253326) (lf 7047028805) (lf 7047028805)) (node (lf 7047274535) (lf 860288695306485802) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 990873288056274964) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1368199) (lf 3490139) (lf 97863514603556) (lf 1368199)) (node (lf 16107552912) (lf 10469507100) (lf 16107552912) (lf 16107552912)) (node (lf 598033) (lf 1080976068271767616) (lf 598033) (lf 598033)) (node (lf 13577380161132323242088) (lf 1099000919121363032) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3422724115) (lf 11678277678) (lf 8117450189224807006246) (lf 3422724115)) (node (lf 135802102669479) (lf 14630469672) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901719) (lf 122605479125012) (lf 8120901719) (lf 8120901719)) (node (lf 66528306077785) (lf 828737105206640648) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537361547) (lf 819734302656217104) (lf 7453367412465659838520) (lf 10537361547)) (node (lf 11658900734477227950108) (lf 12080283700) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 121510666272924) (lf 1062972117538930708) (lf 121510666272924) (lf 121510666272924)) (node (lf 14093889000144529899582) (lf 101159096745996) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 352291) (lf 16107044888) (lf 1062957271447568452) (lf 352291)) (node (lf 58829979639883) (lf 6863008549512073887796) (lf 58829979639883) (lf 58829979639883)) (node (lf 108807751488355205487820840) (lf 1004421476105519154) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178789) (lf 6789203541226405904404) (lf 3178789) (lf 3178789)))) (node (node (node (lf 900799099506311300) (lf 3309929) (lf 6979813412) (lf 900799099506311300)) (node (lf 133602945163411) (lf 810733700471226396) (lf 133602945163411) (lf 133602945163411)) (node (lf 133605092909203) (lf 918844280784126024) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315731) (lf 74773770108936) (lf 16846315731) (lf 16846315731))) (node (node (lf 29139004497941) (lf 927851485340483656) (lf 7453313361573549899818) (lf 29139004497941)) (node (lf 35737953558553) (lf 927841584031383592) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564376776) (lf 1004418174752014344) (lf 14564376776) (lf 14564376776)) (node (lf 1153058410315284664) (lf 909801898499457032) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129237020685) (lf 8043699229632225706000) (lf 9002983986652628320312) (lf 51129237020685)) (node (lf 565315) (lf 112162668904506) (lf 565315) (lf 565315)) (node (lf 942187) (lf 122610311200804) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 945863679390810124) (lf 8658067577) (lf 8658067577))) (node (node (lf 88859811120682653817520134) (lf 1080963973643681816) (lf 8707854113463434182744) (lf 88859811120682653817520134)) (node (lf 1053962173263995018) (lf 7600959377255090946100) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16846266603) (lf 1062972119954849848) (lf 16846266603) (lf 16846266603)) (node (lf 3162419) (lf 909808493555843092) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p37506 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e6e2138f64823b3d9408e879b22fa16cc20e916283df162424c9268823b1e6c8be8f650b3648cc8bf81ef0b66458c932925b10561ea43f388270f421eec836928303b6022400f8013015e49540f98171023a3fca3d2c5f124c11e6e30881ef246616dc3cd83d30f491fc62c18883115621ca3d2c5ef081248b23cdd16d03de184491985b70032004c2c283d3076a0fac1cd41efa46645fc2cd858b0b0e015483681db2512493c8b185b3007e45f401292791fe600dc94987f1218616fc0f787df0fca1e6c3d28873112e4a5c8bc8843070217bc2c147f1a46645fc02a858b20da4a249279163007e009494992791fe600dc2d9917d03b6166c2c385852522497c1049101048217c40f987df0fca1e6c3d287f1112e08ac94b809522f2210e8b6842d10854a4e334866b22e203e48925291a0da49e47f98037246645fc02a928903b6166c0f887e50f4a225c3f187a1110e493c8b185b322fa4a4c2019297252245e294bc72f095e1a72949d06d246645fc02a9289249e458c01f92989087210c1ff527980aa162c919917f20da4a249279163007e009406e81db0b36161c07691250cd649e40f687df0f361ffc1398327252e440411f92930496430a949d23322fe015483692890b16493c8b1803f004a03b489281db0cd6166c2d9917d24f207b43ef879b01de45c4949849522f221cc1c185bf0b0617bc8b6842d25330f4c1cd5297a0da076c919917f00aa162c944924f22c600fc01280ed224a19ac06e859b0b6645f493c81ed0fbe1e6c3ff8271059203bc8b88873070616142f885830b7e082c86141ed83b607b293cd06d00aa162c2c28df71bf20844861820904a249e294ac1db006607ca949c7e50f4a225c93b9154a52310b48b6865b251f17bc30c52898b160acc14e8ff3224a00f4942c0ed0049493e9448403246645fc2c3928f0fbe1e6c41e9285007a3d947f98411084e12c48b69179249e0ffa942d28f0fce1ea4415906d00760dfc02a923322fe166c2c58025250a3fcc25883bf07194a1606e87e70f5220ac3ef879b107a0dfc919917f0b3603b4077912522e219ac24c8475071a12e4942528fa0da00ec0ed859b03e54a26836803b06fe076c919917f251200f47f9925910561ea43f39254a51341b401d8055246645fc2cd858b004a4a2441587a90fce00ec8aa928d83b64a2e15781f2a5130dfc92c838f1fe612640779170a50f17c430c52858b0a0eec1db52838b6641b401d9162a5031cc48aa527f904e49f644e8886a4f7195c12f526da4da07c20f7c1dd0b3641b410881eea4ef0abc93ac7310d3949c632d85e0a46716c48be927124ea48cc83685b522c600ec0ed85b122fa166c2c585851bee37e40f992130516084410e90c31db6014c92f820b0412440412892791fe60a6c89282e324f6009407a9277038149ee2f8837f0b36162c2c48015050e3d941938429011e08b41c59263a4c61fc293cc58b007a009491c927781b201f293ac5b5077e458a92fc58b0b0a084492f5233a0da16d48b1803b06fe16c48be859b24e648cc932838aa46741b42d8917d011200642da91630076076c2cd858b0b0a208c415879b0f521fc43f392130422430c104824b048248cc880527388523d92938c7e70f5220ac83685b522c600ec1bf859b24e2106c1c552718b6a49948b14843908612bc24e926fa2f2146c8b848439086225c927869d0e5e45e2936c2af22a949ae36a813705d949a68b892678a36121a932c3bf22f520be41792639156208a930c65b0c31497e861824b041148b62d9917d22f6166c2c280890702196c92f8619245a0f8a92fc01924bb10fc1da525b86fe0e2c01a8f64a4b316ac01c84b1071d495e24e80e1021d49562d682b303e5494e36a813709a549460e481a30ae21f5c45e8866a49f142428d9171070619a40708476a49b043c925c7e50f8722343e148a7905e22ac3db4805824e1af40a786eb0c3f1f3c43788a6823f180c2cc411986ce049435f82d50dd6201445e889e810f047c00a8118810b021c00880848c37187c2ba861aa49348e408a52478c1a027c1fe52458e420cfa921c5770bc148e607580e903811fae2f18759a4721faa223c653088d1d5e3ab87610eb149060f382b9244148fe2b68446a47b092c12f523b915620ba91cc8ab10f148de45587f0823b0a2c08e5235803e0472919c5f1045548c63d28842a45f10cc1d0487b8f3a21ea916c82f1156220a915c5b5074148a6076811c906f1ea441b480191561faa3f9c801113a1fca31cc131026a009231ac6390b0e18d2913c133025e0092457c71702c614c235bc05f041506862b483e7088d067e0d0819f0e1a0ccc39e880d117a22ba1bdc36306f51ac635b85890d61489627684eb09ae290a5c2d225068e2e1429c8b82a44b2e4c29c8b96a447488c245849f22c1488e8b1849322e1488607686790509487e0d381af032532ee51684e1197548760af816307fd486e0d481b103254866255849322ed48561e49192a427076c0f75211a426485490852179eae3ccc14e8f7aa42b4854841828f226d484e90982a5051a0a84831521585260aa482c5211a422484e9098299055e415a909d075052a44a2908d06522420a748ae520fa2b2196c8ad520d88c625b2905c45b12e94826904920b005200b478d520ba4123a0c0198e6ca41300ac01880371cdd) (ReplayFast.packedGroup 6 0xdac19e420b83c6082a103c1e3040d08f60f2823c8503079c140428583ce0a12102c1e30409134e2b584d285d30db417442ed86da0bb2144c1e705110a0e0f38282850f079c143423f83ca08fa9afc647034114d62b485348a6315a4298452f8ad214ba299c5690a654bce0f292f2a4a715ac9294c1d83ce3072935c36d24d54d76020922aa6b700f49898114a6b3052c9abc86b0f9b228c3e642098b9208229aac51f03811fb645187ec90af21bc42b48079146201a9a9d34b0d354d460b0818ca69f1a6c9a6c38d269720ac44c50e381be43aa7e5cfcb21c54d261268097047548be2d9922ea68f18843138598a68b017c2e483b8a687079c38c87130511031e06380c300490e361bf838ca6831e3c2b852a788b24a9a99ec451177d4a8e3c784ed0a92040499692a326794c0699886649f9b3f3424784a9094a402a80ec349267d3f367e6849d093240327e6d01d0962471a57dcfcd260226e417f8afaa6030c5498050db8e2e15643a94fcd940e306c1818b0a9f973f2c7e684b121b53f2e24e84991f954cfe2a4931aa67b071c1a4815703094cee24e91c890b712c424e91ca90a705ac05d81c08e231e1c388846910b2216c45e88b310ce214c968819b097d4c6e0ea931a8e23056c388933988d2145a99bc719067d4cd6118833ea6074c0c8438fb7092e422a999c03f073d4cc632286430b314cbe43588a191462282996c1c90a9215c24dbd32d265e26dc18089b4a65f0c641838af8a65b0c6c182831713ed4cae0e38b0706924c6a994c053264f00f403e5325849608e2991d01523ae12448e75321a05e477424d91f4a1d70dfc01c810d1e260e3258cc6832641284658c8a1097132e2453750e39fa643ac24d90e2a35340248d4849b232d4c8607c8484a4b71e4c92d931fa612166298ecf711e3e126c7b7531b8f1e15c4944837aa63318342cc4b8997360d245c4434186d60d02611c42d07412c6658c831505fe2c0a58ccb190606308a508ca01138a0bf4508531781de121a98ad30926194c4e00d807ca62315ac280530f85120094117816906854c36029820aa61715a42b58480a613171c2e1877c84e307841384c479582311c1a48c72a60f03bc24253058e320d02981d3031f76124c7df5303895a126c84c525b8f26496a980c9f905fa281a97fc87f0f6721943d952fd807a020a97dc2ef0266020a97cc1d70ab64bd21a1c36b06854bde1b5871906854bd60b08192a5e7183404f823ca5e31dfc348873aa5df4b8c97352ed8b42178a114c1df011e08a2975c6510c9a16621c4c37f07114b9e0ef808f0459104e97384131f06103c7d34413a5ce104c2068f86a5d30f1c2d0838c8827104c973cf911f1a10947be52e58842107420591c0a5c748dc3db52e18ed61d8438252df882a10448ed52db806a4b6a96ec1df012a08b296dc5a7071d4b6621485a70be20dfc0ef808f006a08b4931838e9057219441552d7a49604323e2c8650f893c4e41687c7902a1f1a781cf031e26126477b52d5a5aa12bc24b8f08a5ab3c0c24e8f128d6f172435b52d38ee21db43b5820305e206dc12b52d189d615c2967c78306f14b361bf841b0b4e0e2a965c5a5005a4a32964c08f24594b1e2d287310c394b162d485f103be023c94a822b258748dc3ef52c1a5421e443be52bf8ada15ac1dc52bd828612a408652bb84ae026406583fca573025411547ff91561ffa95bc0c101b54ad607c848885a70d9c16952b383de2092958c4d709c22892941c36325054abe017838aa55b016406583b88413078c02f825304114aae16b86b6a553135c2708a4084ff0094913827f05d94a9e231845112f11fde45e87f6a54b06ac0de80daa54721a43e9c8b30fa54a8638a929f8e26166294ec6050ca94a6e0f182088d6f078c35b52998e2e15643aa529382b21462223c56d0196111a948c6010c654a2640e886d90de21b2941c1d506f94a06388815b066149b61b5872124b7190c3be52338ad20dac391877c983b1a0c07c8284832f19cc2cc86c70d6506560ca81a5032d242614f84b101be043a483c31506063072443c5a303e11ebe10787a9a4261e86039879b8fc207be45687ae823b45ec08e8edb20da08743cd859b0f5216cc8be92130fc61e8444381ef22da48cc8bf92810bde196c30b47a9823a3b6c836821d03b61e6c919917f0b3649b408e8edb22c60f1c3cd81ef22da0e042cd87e70f5220ac1c584111ec91c1e38c877c8e071c1c3b187028f3700b483641ef83de047476d923322fe166c2c3879b06fe0e0c8b191710b6641b48be821d25060ffc28d852522f21cbc20f865b1212241c3c9874e8f3707bc08e8edb246645fc2cd85870f36458c2d9906d22fa087494183fd1eca10fc10e92130f3b1f843ce8839079a108c92d5283880610b48bc872f0cb6484c30d9279a4fa1f8a3cdc1ef023a3b6c919917f078e1e6c41587a90fce047476d923322fe166c83681db043a49b2937c851117a1f2292fc41d1ec9496e06a865b08c91e6e2cd858707160e3420184ab093249bc1ff41ef823a3b6c919917f0b36007c7b2802924be458c1bf83c724f2496c1c6879b03de45e293cc11d1db63d94014859b10561ea43f3906d24d30874909525f823a3b6c7b280290112166c2d9906d22fa087490987e30f421eec916524f8e5e10ac30e522d8052108c421c0d50155)) (q (ReplayFast.packedGroup 6 0x5b43918530a84702ec05e8024a8431b4c178541f824e1af425f541d88a2275aa0dc54f16815066913802504ee0bb2650cca108ba11446474ab788ba112c55b541788a22a92a0ac307024a1afc16a540ba3663ddc0bf9004a803500451f84e9143d286ea058a1aa82706040c18f26a823503c5e9853f14e1503e29e854f14d5502e27a940aa81b14f44d74c9d839e053a50dd40d193a13dc50d540d89be138450f537b839e4deaa05c4f309ba290aa04c6bd0dcd479e20988ad238210a48f3540789ee32eaa02c0f701e60702a01c19325ea057c11e4c9989ea13b464c540189e613ac50c484f8a9615342a28ac2909327642a4899c829312d4424884f10b21f4428b819d0291263622d844913194ffe1b5816103814ff60b083429997151c276931a994332842258ccaa77f08ec32593bea7eb010408d4cbfa7ea32fa9fdd3d707154fe6301823aa66b075499a53f78892116c22b896ea7eb116422e8c84a6ff0584982496185ea2582404c6790d650b4e9f0816d26fe0d0a096c12d0d86068c40482d2a7e716c435753f1809607fa9f7c1b705e12abe2a7854b155d01fe01e807ea7db04bc17453eb824e068a9f3c547039e4f9a9f4c0ed05014f9e276857125f61cea9f2c2d310161d7a9f1c16103214f861f7816b0a654f7e29981b1247d1f5e3e687d6a7bb00d41c593db81564f663df882ca7af178c9eac87b10494eee3c993baa79f065490d8193279e036a9e9c4ed26814f4602a92fca79f00f403c93b0a79b48e408d53cb807a4b4401253c9a3624004258918ea78f4b4403e53c5a5f615c29e1c03f07354f063e6881b06cd4efe306923ea77b1e4c31593b2a777191c9dcc62b0cc94ede01e811aa76b161c2c986b2a6ff08ec11b860d26fd4ece3aa876d0cc9061e1bd81870faa207236bd387071919f633e86d6a76305740af8024a75f19dc98353ad83820b8c12b53ab82c24bda9d4c7630ed61d529d3c61d274b1efc44553a38d9a1df29d0c67d0ef9091e3208246a73f178c9cec87b0fc14e6e3908342a6f30d5c9bc463f86a218fa9ccc77304ad4e5e0ab870d0665307660e8340a72b180c11c53938b6a0e7a9c8c37b271f1cf49c6c897103121d643a938b90aa13029c4c1f1270f1fa4416538586f21f3c0a75383a44e0bba9c0c7230a69495636186c1825a130231fc70d02ae0d942a787810392219c434880d0fa6225c1998331030a061c39e873b24aa023c2f8866b01be029430c8883246e1ffc2c1822b04e21b0431f8872a6ff05b4299451982b614629bec5b307314dee093814ea6f31e0c1bd537782c614ca9bac5c9076d4dce0d880daa6e31c2c28c536fa6c249e430e536d87ce111a9b5c16d0e4614ca9b4c78d06f54d9e3248664a66b1e3c1bd5325888e097a991c0c126bd224640f88908f9f1f3c40e42498c82092298ac70b0a2d4c3e2b8873d25f7225c43452e990561f6a96fc43d08720f9c2b052db812e027c91f52d1809e01440e052cf834621da95ec5ab269d4ae63238664a55f1c2c94952978f024a362a78570a4ef3a0c24e8eaca4b703e43418286a4ab1cec2d2873ca49f078c92d4a1183ce4c3a13fc36d04fd1c4635e8710936f0db497d490983c64c523d7c02d0f5d2016273880491873f3499148c180564af245fc78725a104661838118823f079408f48bd8b4a4a5a45dc5ad24ed22ce2d2924e90a715a442948b186de4cd2456c41725bd22ae21492da914700bc974489d83c64c92447c9b714210d8e1b192ce910f0dfc957486f8bf64ae2432c03724a9217e2d6928c9043076c443437d807224220f5c1db03d50d9e1b1837c848f0da4123422d83be08b2115c1df04550b561b382d483ff07740ff41fd83ba07f2124c36904910f8e1c083e285a30d9c16841f183b607c20f9c1db03e509ce0f0827284df0784137437986c60de21bbc36306ed0dd61b1837487170dfc1c5438786fe0e1a1c7c37f071d11d61c1847488e70e0c2394479870611e23ecc8210fb1207e410881e90232084408480b9042202a3e8c8210fa1068e43781a28fab21bc3ea481590de217a3e7c86f0f9d003e40a800e8fd320543f447bf902a1efa3dac8150f691e9e43287a68f7b21943de484590ca21123f7c88f0fdd2136451884c90ab228c42a4897916622c2425c8b31095203e459880e90e722f443947ab917a1eaa42cc8bd10b1214645e8850901b22f4406488d911a225a409c88d1025218e44e88629077227441d4833913a20ca3ddc89d0f7520e645688388b0722ac2c1479991561e6241ec8ab10791d7e461875e90ef23043af4875917e1d7a439c8bb0ebd160e43985828fbb21dc2c147db90ea160a0d1c7db03451f663ee81a28faf1f640d147ab8fae068a007c7ab001d1e9e3d3800e8f471e8c007479f8f3e003a3ccc799001d4d9621e83fea517076c2d2928aa6c701041d0433186ca0cc2199c36506650f861c083e087cb0e041f24477870611da9a4c1e526914d060ea9340a66f0dac99b530d83c64c3298cc1e526314c161b59304a557172495552838f1e4a0a96ec5fb25b94ad634192b4a4b30dfc92c53618b524a52940c365250149161b59244915f1564457425786de095a11bc1e5046d08ee0f2823a8473079411c452d8ad214b2910c1e724410bae1b682ea85df0db417742f186da0bc21a2c36b06890cfe1b5833e867b) (q (ReplayFast.packedGroup 6 0x3aa433494e383b611d469ecd3d10c953863558750a9bf027404f8342a9bb0ec41dc805507b1536e01d81f29cef00cc0168e76a9af039c14a827329ae07ca404c2b9101153662d6866b03e209c4a6bc7ff0fbd53565418e29842238a20c3c1c7030d534e073867108ed53466b18876a99f1d34a66c5b10d69532e20785ef0c391f7654181dd06d60dbc0fd81f90fba1e642f48089047d53261b594c796ae2d641a48a58a98b050c03a54c38302299aa60c6010c6d52fe1a58b58a97b1be435848a9903e22a2a5dc78906cd2d2e5b48093969607dc568404d86ae2e2a007c1dd0126013400754b981de045a687c58717bf164c3564a7586d60db45ef8be1069229d2685cd0b1a1d52de0a083c721d5342ea498d0aa4eb0e3c93f86189c9b03747264d3586d60db433c82b7050534be24e866924e9342e6858d2e844f07ec11385829a4b16242c986369a1751e4541836b06da084468f803b1a164904a4693e90cce0a2c15a88210fca22346928d351a321264370869a9a17342c68f94b700762a0c10888210fce20aca3c8d2509360efc1c654b786d60db414582b3050619e469a48b38be222caa5ac50b07c952ce1df838aa9630f1c1c554af83da52b693c8618a95701cc97f85e0a8df051408653d1865251ba541ca8328764a949e854a980220e7aa53c67709095296070810ca94707c4a50d3870715527e33b85989c9b03841b5836d28f20a2433c8e4ca93b023c0488dc31b5e386aa4dc02f071a4acc0395499843e00bc41688250f6a21ec03a830725d9525e183831916d552562c68636a927524c2d185a11ae5524e71485af1b0152462d886ad0b2618baa47c5850b1a18caa46c36b06da521e0768288a90b049ca0494838c3e052aa3ec5b10e9a1ab2a22d44515cd438e25890e2a8d3164c35754578022501e00d811aa73f1b5c0f84db786d60db471894691bad36ce04780aa9b5f0dac1b78dab8c1a027c11f4d9f881218626cdd39d0bc132ee65d9407144d0e76008839c9b2f17ec1f14cbb8972137c65d4d8f8b464e7c4104d8d8f36484a6b1c0b90345028e3ef87e70f321f14051810e9a7b21143f347a78f4e1f9a679c5c9040d330601b82a70282515a541cd8f1a7a2a0c6d58db71b3601046798cc1083e36cc689c5b3074133066c78d3d1b6e366c67980410742363c69e8db71b3633cc9ae8a830ee21dec3b485b31b5e19946d9874f0cb6365c6604cf39ac633cc0198d1299e7100c6db8d9b1b1a36cc2d9842f1a26367c67994831ac533ce0488db71b361f9c3de80ab01aa33cca1ec3d3266536362018d8d1a25365e5418d971b5536366c68d630b522a0c6d5943d05164d843f1927d0c3a365e39a8d96a7a30dbc12d4db7950636ac20c93d09507363c69e8d63287a0a2c5418d9b0b5e00ec0f987e7105636dc5418d9b083a344a541cd8f1a7a01049178db328fa363c69e8041245e36cca428daf0cb636341cd93630b36358ca1e828b0c32222c3f481ed043a2a0aa42cd8f1a7a358ca1e828b080652146cd8041245e10b46d98d9f1a2616a46c6803326c2024422ac7df0fce1f8c91d87bd24fa0f8c05584550c31521620193d19b1e34f46b1943d051616bc01d81f30fce20ac6dbc38b07760f049e88cf29b4f1b642834d8fa90e363c6db84b11b36369c2d98db31b1a52146d787e324fa358c2d6865b0c3251f62118d129b4f521c6c78db70962366c2548da728fa0f441cc548b81aa01caa3ed4871b1e36dc2588d9b0952369ca1f8cf3095e36ac68994850fce1ef4a454d9380aa0eda6c7cd8f287a0a2c6c98d63006e52143f387c528fa0422a45c42d0866367c6d99489812248b26c9d4871ac600dc0808d931b4e128c25381431b56366c67994850b6a00fc3f38d1318460e843de8d9f0806368e04880ae9b27364c1b686f90645364ea4380fd287a364c0a0814519e6369ca208d9b0936368ca3c82bca90f363ca42943d0516358c01b87e70f8a51f40874c4986920d5c62454859ac600dca41d4830b4636baa41cd63287a0a2c0f954818dbe12a434d547f86a22deaa3ecd9702fa344aa3dc6770d59363e07080df1b46363ca3cc36b06da51de07c8683051151d6300862ea8c300fc1ce4d8d8be251846c6547383d651c6a2d80aaa8df0004001822d0fe609caa36cc77060e3082a35c36b06de4e52a34c6790505519e1a48beca8cb4e940575463811e02baa30c36b06de17a42f7823f013e367aa2fc32928bb17c4973545b8f761f8aa26d44d03e12a0e1e98cf294ef29e453b834b1505516636f8b64a8af04349258820a8ab15dc2ef54538b6610cc1cc5451806e043492581f0a89f130c98354418b6a50fe1eb9332a87b50fc6c7943d2881513634d944b911a1f92a1fcd6306da50fca20c36d16aa0db418f9440a89319ac34d5441a88251146c954478cee4c5aa22d44505fa0c0c4f3544593660bfc574544386da0c7aa20d43d1b1e0db46b1943f851e0c7c6c9543d86d60db414193e90cf234f46db82b31ac550ee1b6836f283f014c102497589ce507a439c35506c50d961b2870d10e525be4ba846308a225ba4bac97508a63232a1cd38724254e8634093a0a86f1c3439e5435806e07aaa19c1d7032550c61e192eca85f00b410c85ad055201d43cd81f0a85b012c017807525660e22a15c6bd024e073ca14c14b284f1f2442884c0a84b) (ReplayFast.packedGroup 6 0x49f40cf857f08f3108c930419fa6c21f8c93e87df107a03840bb8f0107fe14240cf40638022004c00a802700ce127439e80631f5a12742cd8f41043a161c90987e110f6161423c857924e111e610e92130fbe0edc25c87e324fa20f407084790a120ffc0bb8f9280c700440098015004e019c24b8491093a1cf403190af215242946c48d8b0b0e166c2c288bd212a0ffc29088c1043e085c83a8d5d2091230621183cd163922f6a4488bb8f7e222c0bb40638022004c00a802700ce127439e859b043a484c3f387b30f7a0f3406a807700e6001c0808063014d22d621180d501611cf62c38585240e42b47d58f1729da1cf23cec091082e02aa39ec0110f3a4d843ef883d1002076c070802700260e0c39e90f500961e640478091223e47a41ff8509116a09040fe8579033d22d6009823a8e7b004439e479d841e43d439ed29b0482092c962911e80cf161c033903120663f047488f2929d24d843ef87e70f7a522480b83ff0a123ca441e86690b0a22f2168c507108e1e543be419fa9d611e2033c585033e3a4c7418e951cda019c9b087e30fc249f443d873d0cb60b4239ec2111d0a4a6c120824b258a3a1a168c59b0846186c30c868f28a9067e2c485870b3616140cf82d10e7a22d47e2901b043a0ff4909843f0f3922d62c3859b0b0a123c24a88b51f723ef47df83ff0a42142469c86690b0a34f445d88831182222269ccd3b1a72087c10b8fb31f5e3576105929b04a60b7c3be86fb0a0d34f643c887f118320f43de88bd876e12e4a7284789177166c21183cd0cb6186c34785e6916f15740b18566916b087490987e70f7a22d4003922c916b087490987e70f660f34a4548478a0e1b2427f480b8f22141a39ed0351f864064334821d24d20ffc3ef87e70a1220f43d983b7097211e41e680d5001201ca168c38301221cf481a8fc30cd2076c93487df0ffe211c2bb85f30bee17ec7ed82d11fce0a7407382730f320c9c025823f04963f42168d0351f8649a43f0887b0fca22343ef8801043a076c3348d5d07060994168804b29f61e641648129050a0b1c179880b0dba1b6c9f242d1a06a22d410e8fd1116e0b44405c3cd0bc50b467e882651aba1b8436e86db0d1e3fe43af82d710160b445bc48b7a06a1c9c34c86e12a023fe245ac2af200d211e93487df247602441da843f08160f8a401c789259d1cf639e923b110605da39ed25d034515963de922c833f166c7958f1b1e5a123c2b28f270fc221ec10e83cd0cb6369c2f341778bde196c6cf40658b0e16140138013002222f40328177033e3cac78d8f2d0cd215943ef923b107a1cf479185ef076a0edc21f84b908ea002c20483e28e7b0ffc28494eb08e515969458f1e833f161c2cd858529ce40d40cf8fc285ab1f7c909419f843a19a41db84b924260b543ef9019107a067c1ff42d588164b5a0d1c0910bde480a0cfc50908e505de7498e831d2a39b4334806726c21f9444688bb1d15019e1578e8a80cb166c2c2802700260044a7a806500ce3aac7378d2f1d3905ce393813b82e21592033c1db1a7a53c2032c66901c2161c2cd838329f2019c09d81db056608740f887df0fce1f9441e87c50f7a223423a84771182495c34e869b097214240b8817f0e4e1b6428183ff0aca47fc03291e48277166c2c294e70cd203841c18d8520c20a7c401827104e653dc44c869d0d361dfc38686db29e2211c3e39257021a05f40bb817302fe04ec39e88b5116e201c0d1819f001e1b8416a4803900653de42294f080cf166c2c2806729ee087c10b94e720e654048234d2f856234bc0be88990f8a495aa78c66901c253c2033c0e10706076c159821d00cd53e633480e129f253f410e81f10fbe1f9c3f2883d0f8a223423a84771182495c34e869b097214240b887270a861b642b285031f3953f6a7c8f3f29fa53faa80c2d7041553fe44d8d2f1e6553f679f866929f203843e388c11e763ccc6978893107a11d425c84fea9f716fc9f854f985660ac479954f5a9ea53e47405271879a49c2a7ccf41043a53de1e68b20a9eb03842cd8027070653d48578f19043a53dc15691bca9ef42bc0ed8f1900cf019c0f854f5804e539c75694f301c23ab49b087e70f8a043c0be8ef0a9e70ab477840658122105c3cc80ab00ca31faa73c42325af0f3463f5203882e0f8a051c2d70509019e3f387c5021a028c0338b208147028c59548bd8b12161401380150022539c96b88bd240e42b47d5920329db0ab48dd520381c2009c9b087e70f8a043c0be91ba917b03842cd80270cd253b490190a303b60acca77886508ee1f9c3f285090f8a223492b869d117a05c4393856523f953b62c28027002253b485581db1a7a19a4070801129e153b62cd858529d953c6a758474a9df076c69e54eda9da53bc158907ea9df53b433480e129d611d4423883d0f8e224c92b869d117a05c43938567214d53b633480e103b60acc43287df0fca20f444684750d3612e436c8502a9cf40c48198fc11d223ca4a7494e729d712e41db54e9855e4012a73c66926c21f7c3f3883d0f7a11d4a72c00b24594b5e26a8467076e12e492994e725ae3c54a729206a9cf3eac73f94e58286539a96bc0e125ae050ca7252d781c2539c85694e925ae4d82a74c28b05360a148a554e781c219a423a88470f8e0434145829f05660a1482f54e59e2e)))) (q (q (ReplayFast.packedGroup 6 0x1dd472b86fd09be3352954c38f270e536a93bd2751ab549862b585690ada0fec1fc801f0b26122288fc01f0905335e2b48ac30a7e335a522c5690ada28de04f860d080127ce33c8286935710b44d449198e4e158205bc0b71cae447c0df856b035a15a427f88731c9234c41ea80db1a0a035448c8469122d21ce2b4930b0ad6120c2c7801b257d02de51b9261016e15a44f987270ac206b40da818d0eea13543b389ab0e0a447c5228a3710e602da522c56909ae28ea439c2bb05e61a1c23489ef10e6283251bc4d50ece1dd437e89aa946349d472443c58ad615b41dd83c50766015468243dd8ad2157205bc0b707ba27cc88f876f0ece15a42ae8989145228942348e49261619dc3a849899cce262471589a91c7a105c69849a98ad215b41fd83f90026161c1d049899312103c71e49a788921144515491d9446116451940b787ba27cc3bc87670ada26a46ad891d0ab6199405b92771c5634c451889a702fa3852518d11f09ae11442258e5707a2287205bc56d145e114451e40b5816a02dc3cc49a987ba447c2b492751c9226a45228469148126a64d589f30ab6021c35389a89357447c2b585011cae489451b49a98ede1d9c3a843dd93e626a41ee8403086624747158d310ab61d3401a9275010e39a4724828b0b5619a424c869d26960e3a1eec5690ada0f74518844914510f7680b8e3d1352447c2b6927507ba11a472449a99ab626a480b89ab1c790f7651283dd145d28de26f8a3e935738546ad81ad036a15a42b68d31031a05f44d289ab07ba269a4d4c9f3086638ac698891d0ab649dc70a817d1351247688f81bf035a15b451b84530896247451080db07aa4aa472b54818ad25202a73c56b0ad24ad2a72c56b0ad215b41d883b30b1a006420054b580765156a1c838ea82f109c1c74f2381da046a4f9c76f0ece27cc3a98f22a81b4c4472b4f239cc2505c730856928a927ce7308569281a27cc9f294b51e4614fc2a78a44a96b15ac2b486a70d464c2c2808e491cae122ca40ca3b0a7e26a2a2aca450a8e28ea4f9ce610ad227cc29c89ee93bb2774a0bc53d13c5503673093e5051615a469880871ab605fc4d5853913514f960d681b50325091e05c8246a7230f547ed538d8ede1d9c9b1935d0b661d429c5c03b1b054dce2b5856d198a114c4c74ca7841e360a4c4d0171a6210a4733497d8ad615b4653897d08922622653c56b0ada114c22d8ca6a4ef12c424d8e6924c347a472447b18f761ec288fc56b13b521ce0ea878f0e1614f41aa88730e774e3439d4fd19b1a01da7e1c4f31cae0f34680473d9a621cf4695911f24ee3f0c36c86e51a360aec0dd856b0eea15b41908fd1268a0bc27e8c5b110113f0e39e8d2b223e4dd49b98d311f8616847e8887f105649841c65375891a49d469353739a6215ac2b68d110422345293bd11f0e7a34ac6988fc30b421d9c3ba8d370dfa129436f927705164dcc930934ea6e715ac2b486670cd2349c96bc0ef091149de5b28d1d055e344288fcd0d1a621cf469584a700723f0c2d0838d105a1fa468e8d11055a536a830c2d7063d1cf66988fc30b423474830911f0e7a343401c9207071a209443d8fd10db200e4903838d105a1f1c93b8d3705622bc293bc5b10d621acc3a686770cf234b46938d170302038414b810e8e7b447c698873d24c241847e185a10ad606b40da8569010e14040c986d90e9a3f442ae887f080620ac1c5473da4ea349c69890611f8616842b58d3724c212641c6873d104949d62b585692405447e88f92618076344292ec6ff2621447e88f8d30a40f12c424d8d371a4e47a633b930aa23f0a2c83085a10ad634440f887e10e7b21ec39e8fd0a12b06342af50619f8616842b5856920c2346c84a828b1a2200ec88f8d0d05760ad469b8d170cd647a424c8d27240703bc24151e98ad61cf49a7511f9a3a344401d911f056e34dc258838d105a1fa442f511f81fa15ac16290af8df2140284ad09519da087468850959a2200ec68890611a3634747e185a10ad615a484a8d0d055a4c4436c86f91a6e12c49a786690cd6349c95a8d16a12b418468d8d1d1f8616842b5803d1a22140436c86f91a6e046c15780ef1a4e19a424c934ea0c3086c6885031856607c280cc6d9262134569a28d14a02f15a42b68fe78c020fe27e1c56b0ada3f0a7edc05507653f462d0856b0ada4d1468a85bf0bc63f0e1dd83c707660154676473f8f021cfa7dfc6bd024e1e2418c83672716206a7dcc53d15793e4e391816d0685280e1ab835114053d063c1870b27213cae2d392748cdf19bc38682729e4f017c9ba48bf8a8e1a3c45f932f0dcd2ade55b9417153d3c8ea0689aa9e371e5438247078f261c1a78cd3d50bc13c061e185a11d271b9410a85e29d2350142424e87834a4dca742c59f290121163e28845021a139c23a4e8181221054a5a4e6d8afe11da22ac0910bde11526d3c5930479367e3ca86fd1b131dcc3324d858fe211e269cc4670a6e34e26aec2b102fa495a69ec7170a5934e6296850b082a32c2460c50b196122f6301863290cb092c9fc473d8db2140225cc2ad02fa49340f943978c020ff21cac1db10c9067e125823b0b1a4a6a033c60d07fd01969ce921280c700fc0208027002a004c00885850b36161c2da85b3072e0e540328067093a1cf40318f1924ee3a04a7993610fc6) (q (ReplayFast.packedGroup 6 0x394a649c48f19252aee1c284369313076c6bf4925a68a36b2481c00f131224946538abb1c4e10dc481444187021102481c411006a003c2d091e91c8e02441c0856b0ad215b46638caf19623294481838f08da11bc1ef882308831e642c180450881331e20891e91c8e15ac2b48bb308d22ec255dcca70122105421b8cc70b4200d455d83bf071620b43df8549015d2aee20a8aba998f10548f4876f035a06d42b48e210a1634e42a48193155533163018630994f47a471a8e3b1c3a109c2498437157706b40da8569196214fc0c98aa8924b16d4020839f077647a40078abb185e24947238c931ca6003c0df856b035a15b426b934529e236b406d8d03042e035449d4c9381220e040df856b035a15a42b6934529e236b406d8d0303ba012c10b93730052035403989910f5a11bc3cc4925a3d224942b78e44924b142c623848b124a0354a788d00924b06fc0d694f70a922492623c50b037e06b42b4856d198e114ca7b8990985f38e42b78e3a957716d40208a3187a20e7a492c1ad036a15a40c98924931347a40df81ad036a15a46ac8d51031e354c285890b157a124c2458d4f1aae510467780db01aa2492485cd590306352a42ec5a3252919b628594d2888316e495f437d8cf203b415c828682b7381c14a8da11be6376c16b9240827f16bca6d40b78862405a007c4411cae003c8f48e49016e1d9c0d681b50eea04fc730837d0916356c3ec87050576064c043413f816e110472b84f71c2a003c09f8e2b0b6a15ac2b68d310a2610cc733815b00820e7c1dd866d02e24d14a788db11a0a329c025802901aa22d43d8c7b100e51f6627b856b09c23342336c56b036a15a4043856105721a9c9829225188d056e69884411cae385400791e91c9202dc2b581ad036a356c0c6817d0922056a289c1ad036a15a49ae9094888304fc71583c58ad6144a1bec37d0ade395a1bec13f1c56003c05b856b2882140468286f9028237f209fce151b0616bc01d800f23d2392409f848d1cae15ac28086f91bfa0f14150837d03e61f9c415838b080626221becd830b5e00ec00791e91c9204fc2498e61078a15a43a6855d080652840f9413f86fa4e2c09f437d8b5e360a0adc4e1157504fe09f800f0ad602dc28086f91bfa0f1442e81bb0eea15b49a283d51b620bbc68282130282012ca4d8d5b08a64904a7a8c2e827f0f141c68e57105a1efc411883d001e47a472480b719d61d9c2b587750ad215b427084f7198a242c6678cd10e0a3374669853d1cc215742b0840302b605c41be8e3d027e356c15d8a311926378c3388474827f1c2c3c084e1039e20f41c180e1027e11d405a866d0fb211043af4cdd816e13842b584f719a220f400791e91c921a9c6088c9308ea19c46f18a311ab603fc55d81ad036a0632518c00f0ad648840768a309927003c8f48e490ad6037407080e71ab6378c9108a3182360b5c01e8db11672329c682485d816e15ac27f8c9309c2395a1e2c56b07760f1427f8e56801f003c2018d310816108c71e90171ccd003e0078e2b29e22172430c56b07ae13fa42ecd31001e38ac42e8e690ede06fc3b381ad1a0a218471e89a901b610b421780d51cc2399c3a7872f13291e8e91887a290c321846828d31001e38ac42e81bf035a036c06a8cdd146239843bc876712f611442198665132528c629b850b1462392266ec56919ba0f4422589729463398469881ad036a49d46ad818f02fe248a430cd051a62003c715885d037e06b42b680db01aa261a42ece690ad621846ad84a910b92186734856b24ea3924247885d9cae144e1e884fe801f39a4518800e81671d9c3ba82f324b9003e9c58e690b560e3c414888d001e19a4059885d0d360ac470a437d948a0df20adc51302b638f452284311b9a399c96c8d3090bb02dc734800f0cd216ac1c78823107a02cc070940d08e920460e7866f8f0e15c499786ea86fb3734a318d30816702dc05986d9262213dc72b40b39cd2003c33480b30b560e3c414888d105a1efc34b869b06fa19bc73387311c2919be6ad87271cc20f74145866f02e2021a337c4311a62368c71e437d8ad215b428585430e5e38f47338601080234c404480ae801f02cc73485ab071e20a444688230ffe20b405b8ceb0ad615a472492b51bc649dc33587c70b560dfc14f837d01be1a7434d81c502b219bc13982710a86145c1a8812510ba218440388110fb250540079396816739a42d5838f1052223441687c70ad615a40598e49256a378c335934b1cc249d46ad829f06fa153c34e4cdd816e1d9c2b587750ad2395c37e84f709c233729a5ce691052223441687c70b564d2c393856b0ad24ad46f192750ac2356c0b8837ca69739a42b58569256a378c33586970db2333c280934a816739a42d5838f10522234411883d016e19a4239847701c202cca8194ff0d2e503636c84e72819540e05b87670eea0bcc37f84e1281953fe05b94fd824e073c27087810f574d642b840b39cd216ac1c78823107a19a423b80e101ca002c05b8473024e20a4446882d0f7e33ac3b387750ad215b4663934b039e138498886d90dfe1a5c179854f02961f243d58d31016602a2a7cc055257d28c625884991462356aa7bc0db29e315ac2b694f0a92b1614a4a54f58596378aa78c05507a60ecaa76c43329d716cc9b154e988220e3a9a5c5690ece) (ReplayFast.packedGroup 6 0x1d3409640d38b3e012c10b8029078e0e2c41687b529150036007856b035a06d42b68903001a35646a88cdf031e35841c08091082a167c0bd8d4f006a12aca0b8823105a2094400923b0f6a1efc43d83e109aa14340f083e50b0217cc2fb93450b7634fc677804b078e034c10b879925da01d40ff81290db61b8436e875f0295078628684ab0b3e00d4a0b8829111a208c1c08cdf0ad615a4285850f1aa64ad46a181e10cd6110436d86dd0b0617cc1ef887710ae12ec2b5856d0a7e2ad2286c56b0ada16fc9a28d3e888319ac34b87331a950f866b08d591a9e12ac00787670eea15a46ab86fd0dbe0f8466a417b9ac2003c3b3877502f6355c37e86df0942324c1f0c53f158105ee4398d530a160342096c5ef1abd03460df81ad0ad20f44a788cef01b60f340bd400d9206110400680d1025a0f141f044738ad613fa1f0d2750ece1dd437e856f0ad2397c7228495194d04b62208903001a034493a9019025905ee06a8972825b15ac2b4812d1cbe393c2458cda825b003c36f8e45092a311a072d3111c71034661792751c6a390424a80410ede1d9c2108a310b661d3c71f843b0e5e32da006c4411206003c55d9275001a0dfc2d08035084e03940688e351c82124c334838f104604ac2c181db1aed04ae2b5856d0b7e05ea068c427001e16841bf92750ad615b404883e119d2393c09684ab078e228c0688823105a2094400923b0f7e21ec1f280d302564d146d285bf009653ec0fe942d0bc6178435f863d024a1b7428843e1884e00d42498e81105e0e3a096d27507c10396220890315760034007927501ca38d47278091025a0f862dd8cfe825b49d406a8427095600d42d0838f105a1efc05481831c1103461e385a1008e0344a4d812b843a35e2072c57f0aee11044818abb001a109c01a800f0b4215ac2b68493071e208c41e812b19ce39043e88cfd0a1a534c23984770016002407283e1025a05ee9a28da081a7109c01a817b01a602a2096c3c7104620042138035042e53ec0fe872b293202e409643e18ad215b41f0450d878e339c21380350b42124c1c7882510f6208c40085770ad615b4387850d268a3684025821729f607f4a1685e32936178435f863d024a1b7406880d3259d1f462dd8aba8ebf1f443af45bb8ad615b49c843e1886e32a2095c44112062aec0068427006a003c2d08493071e208c41e857f0aee13543b3856b035a06d43ba80910a1619b42398477001203740958de91b160f84684803d07aa141469c86fe87c3209443d882d0fd21ed421380350b420f1c10e88931042178439580750f0a0c4ca42412b8afe240c2208abb001a124c2138035001e16841c78823107a142c23b84730256037491d809107c2209443d8829111a20b43df85770b7620fc43a86970e6633e4449c5a1078e08742f148758dc2135421b8569285628a241fc09109aa15a4030803d107e1b6c37084371452509c0a6483f8d360a2c08a883582e2114c05445bb8afe240c2208abb001a124c2138035001e16841c78823107a142c23b80dd105222340d681b50b7600f441a869b051633aa41ac56b0db21ec61ea85048b77240c2208abb001a124c007850b0ad216ec67883c7192916ee4818441157600342498427006a003c2d0838f104620f4285923b01220f84412887b0aee0eec2dd87a388a217722ddc4d5001e1b7436d857f19c21e8a006d27509aa003c2b58e1d1c6638842cf8669092a16ec36c850507aa20cc00687b11ae9003628583811d0220d441b92310fb6003423b48338ad615b42df93451b391ec6672800f0db61b742bb83bb092a142c334859f082a024467d821d0f4620fc420887b1066178422883e08f4717cc2fb887710ae142c239847702561302395c17b01a61ec405445bb9c6649d471084950cd2003c2cf8ce509aa1e8c4498dd91aea076c2dd85770bf637146ad889510f6178c108821d0436367467d8def00a60b5c394c24b040916ee24a850b0cd2167c1c08e81106a20dc44692310fb61a5c23984770b7616f4394872b025621d2449c4950cd219b441e88931ab71a5c3998e048f4738cc93a8e21092a142c3b387750776324c37f92751c4202442b581ad036a15b49a283b31b3a0044022801b00aa077467d80290f46376469cc2b519d7064c08a47a3870219b407387a295771104481800f0ece1dd437e8abb1c3a38cc71286df0942324c2858cc7a4ea3882649c56919a91446288850f259d2aee3ba89030ece1bf4220800f0b4200d46639417105a1fa46498abb0dbe33746758d01042e012c7e180d5293533ae01e8d7d04222084145829d1e46377a66ec56b0ada4d146d44c93998e39043ba87670dfa2aec66e8c930b1e33aa698c03d1a0b014c0414ceb8ad615b4a6e4cdd9cbe15ac2b48e4f19b7142c26f8cce998f12ac24f8e5e997315ac2b693451b712aee55d8e411cbe127c93a85691c9e329e2858cd4992715ac2b492d695771dbc3b385690956335429e875319b5262607682868883240c220446f8ad60eec2824441888200cc6bf44419cca49d47238669001e167c71d80911576324c4c494eb1c4e1264208856b0ad215b46578cb1194a0e3c23783df0882208a649d2751c8e003c3bc87670ad615a473184170cca196c65e8cb908d232ca55dce65001e10ec93a8e471c762aec71380410b660e7c1dd8c9307a2))) (q (ReplayFast.packedGroup 6 0x1994395865b14d91cae2f885a308f2220c44592370fd251741a693608e1f003452282d5001e1de43b78767036a35046e7870f0e560d0c6e086650cb629b45c38351069a186c93c93608e5715a4201842b0abe372a387c1710066168c522876f035a06d40c983431b821c3c3f3936125160a546e8837d1b751c3e52287bd10561c3c201842d29663712387ca450ad215b41fd83f90112161c05793630852371216ac00d202e100c019800f0b461c3c41694b305a91c3e2b4800d0ada1804200801f0112004c80b8403016e00cc00787bf0fd202bc42e828b02e2045448542d58ad200342b686010802007c0448013202e10bc05b800f1a9e389c16a86db8f7a1f9c42e828b02350b562018033015e060c702417b8ad214fc5e8415b90c233c2095c38f01cb4f6405740d18ad21caa006c00d01a205ec16a80e5082e17bc04886db001e16742b4812b0e4e187444487bd0f3a02bc0b8855f08720354a78870e82570034068817b05aa003c2ce86db01ca024420b85690ac205c445d80ae81cb1b6c00782d50b3a35dc072812b2426056c9b0412b801e1f9c415812b19fa1d7ca788e1c8ebf167421494b282571f8443d812b0b3a0874938472f878e221a072c00f1c82381c93a8e350cd21674398928b055e1f94446869d0d32123c36c80e48e5720b441387bf24fa02bc30e817112311ca62df804b042e07f2387c59d19fa05dc441888924761ef40d184530f391b6e0198029006a35d4a788cf085ab0b540198d8685ab1b6c683800f05aa20b43f48d870be7168c93442d58db6341c71f85f3001e361c10e85a305aa18f4048838103b6168c3cc80dd02360104717841129611b6e36d8e3e8dbb168c90946db807a17cca03800f007a024403e80cf081602ac3df882d29e238bc34bc5a1296517ce048838124ea392c007828b0be60ad46c38de503b600cc42e80e70fbe1f9c3cc87bd008a18f4683803d00fa033c20580aa8c7b15ac2b6804b0bef4d146da45f3851649d4725800f03761dd46ff85f30572385c6c382ed1bca076c2d1803310ba039c33894d70fbe1e6419487ff008a373c13882cb0e5236d22f9cdff051649d4725800f0ece1dd473586ff0b3e19a43708d8710ba1f94446869b091e4c4472d4581878e5262288c07d19e107862d1851082f7003406894ed001e07841ef817b0a2316846ba43df806a35d20bdc00d01a207841ef882d001e1efc28894ed24ea05ea2b1c603047914462b4874d0a2215842018171015e02446bb43df83c253b493a8d7507be144420183e08a2315a43a6855c87c3003ca598d7483c30784a769275001e15a42d1803307c21d342ae8561080605c4288882d296638746ec8e0501220a54057945b10b9144601985a30f7e1fa4057921310ba02440adc21b0422056a1f0c033001e168ca7683e11c8238cc048841107be20b43df87e90156484c0678211043a36e49948d0887c300cc00785a303c253b41f083df105a1fa442e82af053a37521f0c033001e168c0ed81e129da1d9c3ba8e1d1c4220cc6ec83810122039c338829d10ba1f7c3f387ff0f32160c41582730bd217ec1938dc5113a3674108804b19f60f842dd86fc87bf14441ef8e35093239021efc00f0ece15ac3ba841107be0e2c37e83bb09fd144620e838e8a1f16fc238d3451ac9078623794e729da003c0f0817b8ada35d46c58d791aee168401a849901221044a748bbb105a1efc0bd446f8cf20ae4a6743df88220e741c5846f07bd0e7620883c307150786019800f0b4603b4a7394ed03c20e7415a850f08e2084410e8d9d1b7236946d08cf508221264048803d29d2045441681710f7e02ba238c2b50a1e539ca7684708a1f19e4a674471801e168c01992130fce20ac17985370ece1dd41f086fd09aa11ae569844183aa1e3c1b3928926810f862b58add15c6137c98883df9c4a38e472f8e45093253a21cec033001e168ca7381bb0ece1dd417792410dfe0e746f78df51be63654700841104221264a2a439d84362b3c571830115a507862b5856d268905ee22980aa825b4f641c54129835a06d42b4909481a33544006800f037e06b406881291a9e53c4677812d1abe16cc219817b07a2355c06d80d508162454270897c82f715ac2b6839d076504b62b6856b268a34fca788cef0096085c01488731aa6077404883810a1a16742f7812d10f249c2096c79908e2160a094c00d1aa203442b6856b268a34fc0ee80910702003c28685a1006a1044069838b105604b46af85ef02f61f6c39386672616354c2358128825b00d42d080d30716209443d882d0f7e15b42b593451a7e14342b4812d0bc207842b0817108c602a20f0c0d30b4200d41c5882510f614342b6856b268a34fc09685e30db21d346b086df2622355a0bdc82724fa10442d085ef0cb61852096c2111a7504a60068d51001e104401a85a1071e208c91d809107c620b43df83850ad2184421c88350ac5034e2b5856d07760f1c1d9805519dd03460d681b5031a15a40688d4f29e2157c677800f0ef206fc3b381ad0ad210cc06d8d5f0cca035432d899681a3003c0688d570122168401a841107860e2c411923b07ca17bc6af8d57001e1d9c3ba85690ac21d346b086fd0dbe129466a40d18ada15ac9a28d3f012215a42dd8cef005203446a78411078e034c2d0838b1ac2208c91d856107ca) (q (ReplayFast.packedGroup 6 0x15ac2b480dd01c2122448c450f8ad615b49a28d650a1e47a42bd80d1123203842b6856b268a53c46ce85bb19ba129c2d0803910c212e46cc457b81fa25f2287c7670ad61dd42b68cb9268a16eca788cdd0dfa367436f84a50fb228fa23ac56b0ad219a43358919256a042a1eec0e1092251ba05ac5b90b7e02d4a7c88b2816b02d410e850e816b02d423a85bf02860f7407e81ad036a21840c6817d13350f762df8876816b0f742df80b51972143c1578876821715ac2b688ba816b16fc66e87d10b7e0f740dd856b0eea15b443a85cf197202d4068850f051e4d1417792411b2102d62df8875028216fc2e78cb9043e33742e68833078e00bc2e885730af615f42b4856d23d24c4448c86d9093603841c68a2f1476208c4168825016a1f1c3da887b021601d42f381590a7e01243c592508b9b16e42e645cf87ba0aa428744758b7e25f21eec5bf0b7211d466e83dd106617362b5856d07a20ec2286c21d03e10f762df85cf07ba12c424d850d19710f761ee85bf08ea33742e68cb90df24c4466e45cd8b9e00e42e6850e8ba315ac2b6934519c517362b985790b99173e2df847519ba0f742b9857901a2143c93a87d10076246465c84990b9b17349a7838d0b9e4e222e6c5730af217342e8944c88eb23042df847519721b7c26a87750ece1bf44818a3e91831dd426a876708ea1bf448187d888eb16fc23a850da3d2246223ac9030ad6143423a84e1182111d623a94f10a1e16fc45985730b7200b410e81f10fce1ecc460410d806e0432286c47512060f742df85730576143c286803701c227c408687c30fca07c410e899693e3050c4cbd4f1116511d641983c3120616fc4be85730af2038401c90eb071a208c41e84e108e9240e2df8903132e32e2481c5bf091e12a44818918932f16fc8f48919092225f21eec5bf07ba25f60068860920749d406848bba68a36421eec3dd0b7e337443a81450eea1d9c38286e50ad6290c26b8a3e87bb16fc43a85730ad6240ca7385bb11660f7448c84ff1176038424d94b6923315ac2b693451b490f761ee80d09217086c0f849038b7e21d41ee850d0b7e15cc2dc856b0ad215b49a283b1257e16ec6c88cf507760f4400d80df028220cc875849b09063692460c56b0ada0ec495f83bb008a01d2459c56b0ada4d1467a43dd8b7e21d407e850f043615ac449931109fe1b641ef83dd116600ec45dc3d1106522ce1dd857303e21f8443d865b0bcd224e3b3856b0eea1bfc28048778ad615b49a28d9890eb15ac2b693451b2921862b5856d1a29215e15a8f22907f20043d648358422087467a47db80764e7a287c56b0ada143a0adc0d1001a056c69647d18df24c423d7c56b0ada3f6a39ec73d051e0a846ea473d9bd60a546e9470f81da345a1efc0d124ea16c400683df02b634846938d2d00824d74217839f0e1e348a395c493081a2302387c3d11a56122c623451189be13dc4f843df801a1cf20f0c73d1a41056e39e94ed1a41034e3e7837881a33434006c00d148a034c0689017085e34ec1ef8d6702b615a42b68601080200640448013202e10bc20180b7001e078434b882d0f7e144405481710ad215b430084010c3b007c00981168a23033c28843e188a62f020f0c4031c4e38140c194630f7e20b4201800f03c20f820add017085e100c05b800f037e06b40da806101b6056c3df882d0d2e389c06a8e050326060c490415b81aa056a134c183015d056e80b84031b65034606880d31a75034613480d3001a003c0688d7f02b60b562b78d7c82b7003c5228d6701a235fc16a8d750be2167423c88890f7a4b240ad42d5885617c4047859d06fe00d416a8d8b24ea35e424988ab25b2208c4168827064e20f43df927d06fa02bc30e8d690a86534a068ca451ace26ac0688d748db70d0c1be40d1885200d42ce94b30be2023c214803501a118f69ea92ec8bef0f0ca18846da7aa0e2a16ac37f095622cc93f88aa84d3361c069c00d001e0b5438780d31abe0f7413492751c950f762b5856d0b7e17da134c26900660f74683863d043a17cc3f387b329150f762b4856d03b6168c23683dd0bd20fe42018401003e004c13480330db6484c3f387e10f7a21ec6d984630bc11b6e2018033042236d499480cf0db636ca236c08f0066168c2b4856d0f6e1f7c909885d0be608441458d071b6a00f499480cf1b66029c2018171246a0fea1eec383246e160c97386710cd20c9c6f2837d1cd509a61dd94e481a71c3c16a800f0b46076c2f883dd0a1a034c6a9800f0ef21d9c332846c82f7012c3d740d387ba1c3c00682d5001e1de43b3856b035a06d42b492b524c2350c20180d31a9e10b46ac818f0cb619940bd8a6c81a7143401985a306fe09a4069838a84d317c40ed8823105a48dc2c187e928ba09a49b0446d870615ac2b4865b1b0a2f342368bd087bb1c3c006872b07b91d7e41687bf1b650f762b4856d07f6007c009800f084617c42d183dd0fc649f423c43dd8be200cc2d181ad036a4d84145875f0c3a1c9c1ee8cea8ebf22243de946302e20452395c70f0be200cc00785a308061cac0b8875e8e57100c38785f10066003c2d1872b0ebf518c3df888b08f11cae00682d50e1e1cac2f88033001e168c3b787670ad21f443aa8e0f0ebe14fc5e947d1880610b4702847924fe52ca3afc569281d1cae00787790ece) (ReplayFast.packedGroup 6 0x28c2a06c27d0681501e536835717ad404e811848d202550063bd87792472045a9f3c35914bd49ce8be927322c51a4e082869325ad4f56269813507694f4e0f386830b314f3e275922113b14f164648598a73f23dc2cc539784f20bb282dc29f20b54d6627681cf02024d6499653918baa176c570538d9bc6272c376c9d9020e2672374c6ed0eb61ba29c5c163090d4e262aa8532a70b15142a38bb8a6f3252c2258946a5e321ac43488a1112e1b9c3ae92f0a6ef025c11d4ca9824a32a2937d26f193939260938e48a6e71a545b2534f8892115c628534ba78a50da997c35519d54ba6974932988ae112c5d6530ba6160c6418689caa61727441898b58a5d32e842248b9e9b0b073c45f868f0eba361296cc55926ed4b5ea4186e699cb09d49354c15826e0bc255fc45b19c91cfe9e2873e9503305455f8a80982b03fc0808c14957f041455f4de3a5ae378c52c52d781fe04045af52bf88c611444a552bb8f02151c2b844bf88d212fa61cc31905fe30e2959c1d710c54aa6937814ea513153c1ab8cea9673007c0af8b38a4ef09d4982527184ea4c14934c1af05e149863e78840a4bb1af4260525b824a052a92cc4fb2689494601d838ea49b48e409c52319796152c5d7522189da13dc5e44fd1805a3f423ebc7d70295034e0e680ff06a6034c0a64fc381ea07027dfc16d02ca121a30fc4f70f0e053c30f86e69e7f04dc1774f19807607c2277c4ef0d1e1bb227cc03b1e31046627c81189e3350e46744f0180663a046d94e91806602b4740d45b242539de2248b2c833700dc90941518eda1d94a70414d82a2066c0a64185833a0612736c2b31cd312c44e04e679c7a017c3298c2e92bb257417d89589cc31e247244e5788a22c3a729c31b141d392e02d820a9603270c58b82ff160139260e693849c7f496c1784dbb9b76423c20e8f3e99b3387452384ed19b1319e62f844918cd38f602f929a9c6b112c6334077a56601da6ffc05b1bfd38ae0258dd08eb316fc39487590bc1262e4c584491301387627b84eb1479385e02e84cb076d326664c94009c2b004c00c80829c1f1be42db4e0786162b4a700c4df13b537fe16e820a9bfb2ea418c8b8c9be704140a54ceba6824a246754de596be2f2c3488bc89bc704145334ddf8df2141a058c9b109c22b72056c0b1000202b26e8c02f1ba1376e97492589bb3114c5de4dd589ea27426e8c0731b9f4acc4434dcd82c20d026e2c45117213706348830d22b92e2e6e08355068e2e2a6e0cb7b069e2e726ddc41b08463cd26dcc6950d262f626dac02f078e012c394883f907e01ca6d8c1d7031936b601c84b10cd64af26d4c0550769369678c838a9b472b94524835715a5250e490894306a22552038c02d00e117de2d085f69b4316a4a574d9d8ce2535a6ccd1e91d2111562048454995313d465445538926154a134c08f04d10e7601a839c9b2b167493844e389c63efa6c8c29d29b112e601984b8917f1dfc45f4d2f8b4a34ba45ac029116911e62ce84789b0b1e049f342d38e460b4a388c4df0e212426a1d89089b070dbc95d4ab581ea2ad24e0c5af138114362d1850c9acb00cc90945cd806e17326b1c03529d11c1e1b587069abf156c9c64d5d8576510a6adc5bf1e0135460188d5c9a8300d4a0b4d3f8b4e532a0bbc59d02ed34e61b48d62993313dc64c4ce98b5e33a22f9c02d0be5345e10b94fa9a2b00ec73b4cf5838e4de2458c721116122ae1bf88aa91470dfc451486f83be21ba675c78f06ed22be2b488ae99d300ec1c5472f8b421cba673c5af095a2702672c4531651338e04785f10455338628d83fe99bf165c1d5802499b714e49e94cd583ae4f3a664c05507aa4bf2485c5a10076242a623c679056e1aca45fc4eb117d25be623896e9983058c2984cb9854e0aac7564ca980de0c0c64e4ca780ba0eca0c7c1af034e063a649c6050801311e22f845d0896262a617c5c107692cf602c81c092f3115c22f844b12f1290622f845d08ae2602517c4e909ea28ba510ca41193613b45104a4189d213d45204b398236063a560c1d7017a070255dca83042208346fd4071841e36340384ab5836a06cc521d3a1050d218e2b680c1038121060e6814a8cdb078c2e492a08aa71034285866d0aa6218c4204a3b89da15248134a0d9476290c5fa80ff1419290e083810113cd28ee4d08a79020a2a52518c64b0b3128a633c86ac93e3027429183fe938300ec95449978eca1db43a749938f221bf24bec1d7256d246656d8069129921de24884a9094e21dc719490385660a7c6b448c1a02e108c73148bb88a22e82459c4df1671227e33c80a290ef47a47104873806e49340f84861854e2b32419c00d1a411f660068cec8ba32ccc2288b3c8b9f214444f45cd854e07c22becd7f030235c22bdc57b1ad20ab46ea457b85360a5c6b8450f9992114c4c944898a1639b47404129886604a2238c4a3092e3912085c10b08e111d6522876f0ece06d42b4856d0eaa0d0c3008287003e1002238c56b0ada11c2085c97d0ad615b42bd8cdd021621cc48c849d093632e49a28d9d07a216d4a5483b28217042c2bd8cdd0a1e22cc016821d0b4615f40f887e5111a330443a87d1197211d480c869a8217038406f848912321a0c085457d8af6337415982a719721f4443a457b8a1e22cc0a1821d0ad6270426b89be8913))))) (q (q (q (ReplayFast.packedGroup 6 0xbc40f382790eda1d943a985370ca64bac31684d50882319a36bc13f0b5e00ec36b4eb99d720c8aacbc5ab2159424e4dd8b2f06322c3281fd093042e40fa823d047042e42aaacacfed1ff612647f850eb81c2126c8755387827e4e1c6745593858e54d415f5583858e3ae616b82c49d2f564c75c8ea91d2e085474d4eb9ab06086c1068eb8ab07560c76f5593ab26087c10982192089564eac99039042e41c2ac9c21d041e431a80ed32b15a6292480e8ad0ab23169c2d090aaab1f168c2d485af23bd56362e1929aab17084401d8d8eab131db43a855878ca60972ac2c5c304a64a6aac1c2111d5d56062df957f8422363aabec02f257936d610b8db4aaf755ec258849b22ed55ee8b5849d22c13a36abd8e8d1d1e126474a557baaf612c424d8f08aaf73bec24e8ef2aaf3126c84f532b94aa4cac5885559841e55626e0c41b1b8155de177888e9d3f423481e82171d3d55d6334869c905f20bc7768e9d04223ac2417c82f20fe085c81d482f841e087486943e3905e0f8aab9cfcb042e42b442d8fc0aae3421c7db849d212155561079554992f325c2288c88aadf168c0bd556d857e0bc41914071809601c2ab5c6a70a0d2a36546825c920b1aac482524f8ef61db43bc8773249d55a63b687650ea20544482c6a32661236e46d88dd09d6232a46bc45708ba2412465c8db11b2232c80e88d6aacf4c6c5694a15989e0c5450a4b239646114458f4c8d88b21124646556589e613d44e25563963a116459155618d4e264a642cc7f09d63212aafcb2509d62c82aaec25304b9556eaad8eed077e3b92aadc3cd0782464a4fec30113f9556602587a0aa67181c11c95330b3155560259554aaaf16a42ce90a2aa531d943b99528aaab16a43d055539f7a050483647a1805a1e840f8529d88864a7203bc887005e01da4acc1e712b155462f7936eaa9f00d49d3554d8d06246aa39c08f28e5552e2d78f00a74f17c404793a70155552677791b921024654017872f270e1432546c76d0eca1d440a88a8caa8f1aac2db4b7d96fa2e32aa2c76d0eca1d5262fcc5f08b2117462755438fee091a658c53f19612df6530834916f9509e0889426983f0c1c60f52d7860e4b5a556ccb30a922ab2aa0cbb709ee2752a9fc34916fd4d563bd877924a604dc9aa48a98f1222a41b35527aa4e29b2a9ec7730b824f54a824dfd9bfa274a80fd01f0932403a62ace3518a3314462a4e3588ba38d2a9dc117058d54e62d18f00aa6f1e341b344f98b5e13e2613c45118f930966138451184954d6076811698a31144628553384fa520aa98c55b2a5f3a1ca194a3b820228ea62fcc5f08ae3152a8bc78906ce0dec18c95232a2d197e3c6865eaa5b1d943b9952b8d4e1bfa668ccd109c228faa94c6a70e01549e1a48b869c0313dc7005483a66e520c9825525834e06dc06d55238692273aa8bc9a308ba26b28cdd50d07b1462e8cd8419080e462a8cdd19b080a46428f3d5170511313614482c4951b1a8c97548ad915a0d2c1ab8a8c915b2b241a48c4c8827104c8f388ad0856109c8e248a991521ba2946c77f09ee4a32a37c31309ee51baa90c6a305892a6e1a6834f153525a63e3888092c33fac890829b20c9257644b873692b3545c012491b81f2121a488c911123625a4189891292370c2c186891a92232d944ac83191221255e4ab895d12d1255e4b0830d0602255a4b0c96116c9547e9fb897912d936366c68074aa3b09e4342551ba73a07b2a58c45d29614d2e2a7934aaa331a8c13c82beaa2f1dec3bc80f11f855456283811caa2716442ca86549887310c558834b150d310e9448349188531161a48c44aa233dcc8cc8411231d543e2e083b8aa1b0e8c280550b8cf20a123d4c02d0f5151b64ff8301141d30e661c946c986f1af435f8c36aa1307540e481cf1341325629f85491929541e00f8286aa0b17041d854ff8b0a53fa61fc29722512a5e63c8a9706a230faa81d15d1fd60a7c8904a8f868e0d4c1aa8a8e98530c346144c6798ce114422c8c58a9ff161c32a4dc18b4e374255fc3551b810ff630283fc926f2afc49b8449126953ee2258936a9ef01641da54f58c0e08eaa74c09b038153962a48ceaa9c3126c4514a3989be28e2a6dc275260a06bc176534fa69e31642258c4ea9b304dc9e982f0a9af190c11c823b01364f3aa65c31909e20612a5bc54b0a7a3022a59c60704711a4e09386bd09e20c4c3494af19496040457854b188a2285a21ac3d70869373613e8dcc8fa715243e954af8c9a19443b993d325d6078c17844e989da13a44e954a984f2522a475c8eb0b3152869d58ad08f571e043d5549b88be4de2997c47b0d091f567c9855e8aa3151c9974363839a1e243b6876525ae1a1c3a84185820207341ab855106c6206c40e87cd0faa061296bc1250d7e4b5aa4cc30b16c9297652e8a5906922d5a52ec353068e2972a45c2ed05d604cc94d5485a512299aa41c169047551be3c080ff0a9e1f4a9e7c76d0682079c13e9330a4434f3c91089e0a8ab324c21c46918efe072434847ab839e13b408285470f5551369ab8570a86317f4318542d82c209d41a052f183c6079c175469186b21a423e9c1c50ae221ac43487cd0fa606160c2814a8d23153c34892f10ae150ae3b687650ea1509e3bd87790312044ca1181c0a82f17f4319540f805a1e842f94a318c9e) (ReplayFast.packedGroup 6 0xc6c5045513a2ce169c7b491052a9e459a8f3d1e70836108c7b051e7a2d210747b551e5871633a401a8f309e6f1e1c2b84411a3a23e7420891e48ebf1d7c1c548db8cc201142fe88f52a5a01e48f386ab0d461d3431988dd2aba035c06c825d0ca2194ca8983d30ca6011403d807911ea10dc46d92eb057a008479b8c932657058ca1951e7808a17f403d88f50eda1d948f382bf0ea60b1c076932b2aaa18cc2ad953aaaab23d416382bf01da011403d80790eda1dcc2c285892aba09743298a111e7e5372a89c77329b2543a912d06d21863d948bd910100660844a3951e7808a23d43b687650ee6035c06c955d1d6a0afc3a982c70a023cdc79f855b2756479c2c49416a087085410d9042a18b43148c0821120dd334618a8a2c9237005400d808291eb23d4179891b2a8a14dca8986a724421104aaa4a39a44a334427b8a38aaab23a4ab45513a856246e33088f5923623d4022948b2a261aac3518a30a8ab276427a8ba29237544c35588f5008a4ccc48d95451c2a4ba42aa945491eb01141e988f4aa4f27642708bc2aa2f2dcc0fb8b4ea08f135c27689da91ef16649e284e111e123d6823891b008a193c32582f300c2551ca8986a30d4e16641d188f7278a234447a88f10f0e175c0e78804aa271d9448d9588a08f246c3b988dd2ac255748238322a9bf2eb42288bb4a08f011403c9047026e543a8e2cb8f2a7e298a7c8cf91081610748e24f919f0e10147c854d9a9b2494aa51c45d08ae112c655548b802e0074041542788ba2b829aad1ad077e463a80ed18f2802236483d491bab0e246a480c4511201246e022891b18e301546174a0f98e213b45074c5191863f34253848d2049246e80e955d18a21dccab0832304ba4cac3a680bf0ca619443b99561008a0364a6e9253026e4d54ab68279123550068d690cf042241ea80ed55d008a01e43b2876d0ee61d4c3538323203a04dc12e93cf8ca6543a927d2f3086d314646e956b18a2097286bc03f245d3cde01e940098a32374329876d0eca1d4c29b84d505e656c42208c50968b16cc9994b35829e1f3c1ba49598b82110c6d4490580a6563246ec3d50089236e3b6895929be479a46cc5af0076528a46ac4051e6d232e8fc849b2065231e46395791f89231e24c84b11f751de641687e9027d197e8dd90d70422420a31dd0cd20ee08448c943639e8e3cd41088f84840f2cd422c863a808b081c0229525168a1dccab086610c8a0a2c06783631cce0bbc4478e970ef2430c32f917d20da555476d4779aaca557a1b1c0450cc21db43b28755008a081c1ec86450c9238f47438b450ee6558433083630ab605449b18db086c73a5c0a89569279e236a103c0450cc21dcc3bd87791d0e549426a86490c8a2d14a9682071b622b04a1580fd057256344828e972916237446388d911aa223c1b14207808a2d1474395250cc21354324924f040e05449e78e971195493e3b98661272e0bbc0a8924e968b0114330876d0eca509c5a28322a84f01143309525208e078cab45047863a411a465c8cb2ad13ade75b95a1043a083c878501da03a0c8a103c5c3040d30866108303141d4b8e13a9336a1e74894855c9bf09ee2cfa45dc8bb174d411e3b687650ee60c8c3a8901d856e0bc2738ce7f042a39c257ec9bb161a0bfc57e4ebb95a626c418c8ae29d6b093c12e4e359c6a2b82755cf0d1d6a0844752483f805220fa73bd2c51d8d2cd673b8b349c6b114456c4b298812108c20d8f7c8c7711445944045808a1db43b2863b168b1a9c3a84891a5924b8c671463b808a1db43b281510ea218ec351901c88d711ac87990ab041e3c52235c46b1d56084475d446b843a411a022d5af08d61dcc02295b32ac255745a28c990cbf3b6c1e6917a88d71dccad9956108d618ee0eb95251d0e036c95b8db1032602fca89942688d70bcc02286110eda1d9431d87732a4a3a1caae825d049e0d0c32980bf01b6070c19182f1056e1d4c29b846b105e2df45c48e350bb6549ca8b88910cbd11ae591956508d52d16a92957693872d1458b8319138556ce02295b32b6b54b428354ffa9fe505aad9c25d0ca60bcc26a80450eda1d94ad7956b0ea614dcad8c4411c6956be12e80bf01b6075c3b6824f1d0e0d0c329955d008a2c8c5be882e943b52c450e44e3839a138a613cc27190556ae2208b92808b3a1c02285b3265656bc35186a72b5556be022932b2b31365e04a8d96808b01141ec5055aa4e2e62829cb9314ce0d245c1504fa0aa413c24c9052ab5b12ac2498f089d6f3adc75382111e21011674380450d561a8c353874d2b5750cc80e55a988a22992ad3cf3d041e3d3280ed55d1d0e54943b6877304ba093c975834303ce236c17883231d2d0116aae80451d0e13543b6825d017e093c06d834303ae566429b8e97203956663b687650ea50116aae8e8709aa033c3b687652b320c7427d825d0482194c05f824f01b60d0c0eb87530a6e4caca87801b008a004408b404585160b1458c80451d1a5672995c43303fb16cca0b4045963248241dd85fd2a1e011400d82890b1218cc20181fd2ae656720fed32b00e63f2c3d681ef10021f840fe857303e23744ab855a59ce2084473f55a39e7a085c79755a1a14e085c821559f88a223d2acecbc708a22eeaacdccb308a23292ab9cfcb041e55caaccc25d05e65574a9287730646)) (q (ReplayFast.packedGroup 6 0x76c681838f29e2389a1c7cd2d006616bc90987e710561b6c6b1838f1c751b6e36d8e6523d2391c24d800c8db712c424c96091ab10e3e1c788ab08061eea0edcd2d0db639942d681db1c76581c01992130fce1ef45228dcb1182405c9648e62918329146e584031087035478047bba02e398a3cfd3db110d076e36d8e650b5a34b4b03809107021e7c01981db24261f7c3cc960300191b6e36d879f8ad615b402589248db734b436d879f081638ea3cfc40311811b6e696876f036a1eec71d8a451b96023c8f48e4707061e7cb0180e70db635623ddcd2d070202443cf96032c091b6e36d8de08f3f00cc0ed879f0f76210ab05c3bf001d0f8e20283e319d1582693a8e46ac07038406f9602ac0f003c108810aac0b003469656039bc2539c72356018e9a3dd239fc7810e7d57fe070849d0cd211daafec5b328e91ce61b786510ef9059e0b5816686f70dec39c55fb8f2a1e4c35655f9aa1a141aafbc3d12bd918be2d8862e917305b49c08b19117157d60b688b98e460d021bdc8b9103e0deaaf9c5b10cc957c60d3818cabdf162c2cb86acabdb16d41cc55eb8312045aaecc5b12bb14e3eac886770ce606e4269416782ce00921bcd38f06f157a622a9360a70305b49c055e78c2210e238dc71b0e3e1662af2c647247d578e2d684950e660abcaba55e180820e7aaefc4c30a3633842c98480abbb092c42255db8a3610e2aecc6010b31575e330877cabab130c27f4831907220c2ae9c6472ba31e5433255cf8f2a1b2437e55bd80aa56f2ae6c01b022d572e01f83d321255726009807cab8f0acc28655c589861202ae1c01f090d570648d8116ab7f033c04255bd87a6020a43ec0ef004920ee41d887cab7719c413855b989262702a8fc5ef07c94fde01480728b0316fc02588230b0220049f852db8c8e4b6c9fc46178e62169430b4c7daa3e4fdc2298c7cab6f1a7c3528a30ab6b0db4365877c80cf027c03355b180be56c2ad9c6c90dfd56c62e483b4a5874b0c0f953738d1e4dca33dc67f0cf61df2ad7c495210d426624c9098ab4320ec41355918cea19cc3be4df98222044c0634249817209226fbcdf91bee0702ac6c3192b131e3c0ea83671036561e42a925caaf31b1c3628598aabf0c54aaf55778f2a4d1c362869f0dfd55b68b8917f0932458aab2c6bd09ce1baaaafc069193a55763e7928292eb049c35e878906ce206c3e68855114221044ba849d0dcd497609384e724b955563e79536aa9f1dac27d89930d4a4bf61d492a0a23f0c6494140238f26191c9dc80c112fa01540118647247e1e4c3328621243a4bf46d84e2383ae036a011c6470f2619941d283a3074e191c060923f0ada1e4c0eb862b0c42189c71184d512fa0f4c01185992542447c3be836d1caa0c8c4478cbb2657346420e8dec9cab1a7c4c94e238f26191c0eb86270c4218ac1d283a3074e030491f856d004616649508e5501b6075c06783d307aa447c3be8daf1af6524c7118dc91a521074780511fa43a1ddc33d86cf038222bc09c801f07fd39561d2862700464a8431085990f26191c0eb862b018248fc90e83a3074e15b488f88af07fe007c06d83d51caa07043be86cf027139565418d7b0422395288fc6210c8e18ac1d180c1247e4cac88f83fe8047191c31580c1247e18841d1802107fe22bc2cb802309094cae2ac932aaa771e4c3325533899e01741db40d38616034aa96c113032954a63008400aa270ec4a8294d78b8a1df2a5fc43b086e52be2d9839ea953124c25591f88bab175457a53ad83c6095a9ccd2f304ad492e9cc82f080b301641d94109806e07c49258108a72f476424b91ca97bf16c45ef8630a6d319dc24052d997262d7c1a38b829197232c8f052738b0a16343185225847a095a8f2cb57297e2d9a849c05501013e46020839a8233176c08c4e3f8bfe18c2407c76d0ec219923fcc13724a6211471f43338ff21fdc4078817066606649b44f3f8216003a3d3c7a703d529361a58a4c987b22dc6d8856695272a4c61e835118d52c165278b1b06a22c12563c34b158d31e63c5878118f10e762d0839c9a5f00c469747118a721c42733c5af2b2138f636793968a1b00b42864dcd8b523592649c71d1b992a3638b92d891eb1b5479f48458b9238f21fec0e1108905461b793ac808b054402283fd007e236e02a808287fb01140a88a8d07fa385421e84390aaa3ad464943fd808a054470a88f511b654a454680cf1d6a0ff45948cd11932399a75ac6530c8e0972733c727023a45ec7b2927322c645f42ce865b006a4e9c1df91011906093ca6b45c38b86399a546c151008a198412e86530ca236a246ed17b20da084486148db82a223d4ada48899112086c10a90409113428c10690ee82a3236c47a952d0ee6054444792f12ad21dcc44792f115190546444804511ea54b446e88db00f601e414580cf2b0a054420183911d6a1924a6b8f909d6b3ad47c8d221244905460a883a0911323d4022952d1112223c46e88db00f21dccaa38f911e7e49ac92981372b1a09e4a574f918ee64bc4aa385c129ba194ca548a309113236c47a91e7008a01e41dd87270516033cac28f912a8e170444481e5049e54ca444d5130b3a196c30d8889111620ac3f491e51ec24a548334f91877641cc8b490c911b208448c34b2996523e42668d0932a763344630553b862e) (q (ReplayFast.packedGroup 6 0x39742d6836b02760db49f48ddd0cd60a543b8876906de53b472c87511a521cc45f6803310be160c47e8be517b609ac3ef87e90fba372209dca83037206f40d581b3051604ec6ee94791c8607447288e0b03f6355415a82b91af637dc72e820d2bc616b444d87e903d907ee6bd813b1bba51e472181d11ca2125c705818101c20a2c54181b9037a06ac0d98037021e1f0c3e287e51132578c72e8d351bee0834a1a41d19c16074472e813b1bba51e472180e3012634a40fd8e5929da35540188d510f861f9442f8d7a83f7074472e813b1bba51e4721828b01c6024c39885a51a5e3554020948d1af616249b18c230806554471b41d18276377414580e301260dac1b685b50cf234a41448d7b002a48bc6118e590cce38da09dc13b1af505e63c78e1a82770a2c1b5836f02763724a358dab1cb238dc3338d288277382c541836b06da0dbc1948b4a81c7038c6bd840f1bba00ec2d781fb1cb2382c694813b03a20a540f987df0ffe48dc0478329045a367496e857f1c8638dc13986770a360374243413b9ca235ec2078ddd052a038c01d85af0ee206cc21381f32b72339c3f38e431aaa1ef4a2382690a6636bc6e440e39af6103c6ee803b0b5e07ec72c8a8306c2397414e866b1a52382c42f87df0fca48dc3ff888d102604ec393869903a219ac1948e3125ce08a4139835f06ba0b3416785f50bf2090c0718179100504ee2078ddd053a12e40fd8e5902760746a358dc8827716bc01d885f0fce20ac5ee8e510fca204c3de87df0ffe48dc2078ddd0cd60a740fd8e5915060d8404783291c624b9c11492dd04e60b3416785f50bf2090c71b80e303a210c4814813a97bb12ac6a0440f86d60db42078e5d17ba0a2c15993e91aa92f76a3c8e43081e397424c83851a1612e620e89c0881f51e472183851a1616bc1b5868706fa3554726849b0972382a0fdc38506d60db40fd8e5d081e3774a3c8d0b06fa19e46bd8e4308523554141849b05162702207c40f1b9234a46bd8e0b0b07517c14a92370fbe4d82207c40f006a34a2207ce0b06de0dac6d58e37081e07ec72e85a70b0634a46bd80af812217bc14a936126de1f7c3f3923b0f7a0f94057850906a2511c6ce8e428b07382c1b7836b1b5638dc6aa8297081e169c694809102fa02bc3de87e703e635ea0fdce0b1af600ec84284991c8651e46ee91210cd61a1c2d3861106fe2a0c0ee877106d61da41b7873125161d443ef87e30ffe49f469f8e371b5e37242f883291c62160c0fd8bdca2430a647055085883635ec1b5836d13820a2c159829d1aaa4fa46ee5029893212ac721851b1ca1099e1339120a0273cfcac84fc38ad64e8a7d6d3a105113e1e128929a89a313441dc4a4783ae06424d3cc39148d21f601e887c923b269c48e484b835e0d0225bc571096e212c43441878f0605642a181869ec71b3c17782f104f20c92732c21d2b4d398e38e940c9ca716142c786b49c8f156c3ab4e3b846e025ca744e318cd60ca41374e2d8a3a1202333c5a90ccd38a6abd9594823307dc08c4dcb9b963eb420d8f889c4f0f5c9e142218bae088270fce1f293228b270fc30d063227aa70dc14d039a4f02701c421083e3e1a6f6c0e72b753786205919c9baf102c20e90849b97107421191e29b87107421191de9b6f18041ff4d7f839a25d26b9d24d038135766ae8f61080a3d8a6aec41d0816457a6acc41d1a9b00d41c593d9015134b621b95290879230620d88c09a3f2ee41a58b7e98ef134c0e080ef284504b61df841d02592da62d785a322cd2d562d09596969312342528f9a968f00cc0f9945b014d04b609680ac956b458c8b8849b1fe5238e211841b1f011e9e18b8e528e5b291c18a8c768ccf00ccaf4438383ca4eb21add2530d6d0cce42288f484db0db40978fc3044f1b2c17641f9a76206320e8c35f014e0d6c39681d1259d024e6b9836d0126089c68f949d00660ccc6a681f91bae36dc1598b6916a907e6541836d053609b40fc8b54866735cc68f8033293a089c0498a8306d60db49f48dd704da07e45aa829d051e38c46ae8dec83f30774135826703ee07e447187a684db0db41b78b4704ce2d22113cd1f051635cc0198227292607ca113d49d06da09b45b5836f16920a2c0498d7306d61f7c3f1923b24fa089c6e192f328d608e470d8e2d0bd22ad42d481a326de547c30c824706961c2c1994227844e375c04983291c0509b61138dd70516380c049826d04d635cc1b5836f0652370c979946b0472386c7168d1f0bd20e0455a85a926c200cc9b787df0fd20d2c3ee8b4c844f0a2c0498d73150607741b5836d06de51dc6858e1f00660e0c6968d4d056a523415c8ded1c06199c2c98e31041a08e42d681eb1b861f7c3f2888d1ab235fc1138b4c9aff0d2c18086989ab30a2c1b68b6b06961a64a4b89cc9a5b0db41458b69159e53546b94b699ae62a0c714836d06d651dc70f83831ae62a0c6858033293a03840ee836f03d61f7c3cc81f91595024e5b48a8306d60dbc0494b6986da0dac5b44d038b5252b46e64ab586d64bcc70d84171a3d24962df85e09183107420c8fa690f348e49db47bb8f7640a48ea849b23d91eee80984a709224732165c339156909c6554854f196d07fe2df82cb042a178c43c88010ffe07fc004827083b7076c6bf46dba74a518a0edd60703b50e3e00c95c883b7) (ReplayFast.packedGroup 6 0x49a60f381e303ca0cfc19e876b24d1187e093878106361af430f8c9d0e665132a4bc1e303ca42cc107904ca4f7090493d48dd91122372a3ac3610a01237e46f947504b2525c462549d89d64aeaa4bc8df286e524e22988eea7731e4c9dc548da192461ca3cc21120e551de861821122f551d646f94372b3e23baa37c8f7280151a6466834911cd519e73295a51cdd511e7a18f31041e39caa1cc1b704ad50de0658653070550d61089108a26346dc83e829d22610d160b68344a81b193412b53e9a5ce1c0c365831ea7b307242a78f36a793130c79353c18f2a4c022e7d5650b9e49728dfc4e1237d4eb6125825ca7471bbc37a877c916713ac4594fcd895a126c8b94c518b7e168c10885e291871dcc3b286fc8e77118c22c894883733f3446181b918a1020601f808086ef1e0c39d8376a6e3129424791c8a6df128424f848b239d0d160f381e50e460d129abc5350a5e1c5c2b3534da69a0d541a98ac2a69b305c1ab8a7ea6832954588928916814bfe0e6955510814beeab98e8ca5cf1e5437e52dd8d963c6a957c74d0c6d376e3c8952a9b9f1b2c17746e78f0215c2346c02f1b9d1a2634686891bb51afe35f83010dcd468e8c8849923454aa63b587529ca3394497d9340a5174d5c79b51bf824e21028bbc30f06362d924aec3172511190632094d090d325744344bdb97b61294246917681cf19c40734d638b5e358a892c1b50ef93c6615d811a8fe716bc78c42738d960baa073c0e7065209cc3f992dc951f058419e44118b5e52d2071c0e3151d1036208840d237e10547c04f8ba24a0a748bf484b805a16a4a569212881b10342138f8a85d309d417582e90ed6212a877d0ef041e428a820c21d042e4102937c53d29f949362d3861924fe221a6e7cdcf00e93146815849b23dd06e626a8c50835706e40d551ed85be082a8f1cecb053a3a72732ce652b45477e90d8256a39b47c424d902ca2eb47ac8e884992401064613a822682bb05740888190a2e319fc240512189f6573a855c1270f9a2154420849709792afe5698ae515c62afc56640e386ae038a547c0e3151e519a0b7c19502dd425e18e8ce4a11f16c43195085a10a0abc0d55085a10a3f1414c8fb0a10b0a5c1589062a0531df4292822c9fc71d2c3a2877c9f7b13cc27b89e89f5310c491f4fa3ab4211927cacff722ce126c8ba4e938d521c0a733ca5325122cc272ec275064939662e286d51b2539461a594369c9b14ec2a685451579390e27f87049c6f17143648d929c63152c2a28b409c17191c6384de186160be457c4ddd8752527c44d4dd98bfa17fc3be4dcb883210847c0491fa512247a6e4c35928dd2f9e2d78be69b871b54a6c4dab96661124595473f8d2a13b439f4d7b8cee1ad26aad02b1f7a0a747f1473f8a8e1cfa6a8c4eb215527d62d886772bf526b654089ad020e27d26a0c2bb064934fe3c887049897146c2b04ac78d5216da54bc447059d2a2e54b8ac715160d5c6254ac786922b1a69acdd912a134be53986df1b951b0e2c394688d831b0c09392a90d8134a61b08d0b81f2494a60ad089212e126c7de4bfd8cee121a5fdc0970132183a5fcc7730eca1c121fac0c507e92fdeac78e67211e16748464bed8d3e1a942cc4be7807650e41c64be5a1461b848524bdda7922f747fe84a520112f7625384a9232d030e1b780c3013a0702597c9bb09ee2cba5edd161091e45aa5a5d0150942403a5a4cb491f2a12647d14a9b847608dc542c60b068129e604f843894ef171436483b894eb107401a838a94e7370c7d48dc308363e1247ec3b90b1a100234ed34d0d3923ee36582f091371b242694813812202aa401cfc1052e417a3eeca29057911fe1d4813109a611fc2cc47db883a3da23e1c41d1e611a6601a863d8b4216fc6d245f9a0e21b7c83a45f59bc23dda2c1c24110890ff624883fc87eb0fd491f4575886251d228cc5af0fb5145601a808f01561edc3df9237105a08ac2ba838a89e31d3431744df89ce049c954925c8973137c18d812724de4972207c6472a1d018e1cd8063073107fe06095e48333279c574825917f606645b283250bae0c6c1ea917b09e22fd20ccc6b70406279c12c8bfb06de23ec365840f08b211445f88bf30ada111c0cc83d503fe264a207c4ed17e907feadb86a525810666060856d17fa0f6c1f38bf90e1614f40ff886b10ce1f3442c8515255e4dc428c8a79033a06645f381d712fa4ffc0308bf508d22fdc09b89e717c2053c1818ae883ff0f9c5fc8bfd0a7a1e042b881cf13cd01b6335829303fd01ae207806b125201bc487406b80da01ac4d8440f95aa251c03489d286c31b5460a435f878e18f4397435d8b7e3a4a167c35b26890b3697f85e284d7182429083fe84d3027c306823a845b19ec24341fb8a12019a0e8c5b50d6906f633b926683730a7415782b31fc106ae0d5829b055a44da0d5d009052a3fa209dc5870b261ad2057ce0b035606cc0578d55031a04ec0be8d28827704ec0dc8a7515060dbc53981f7149506e60578d55055a35ea071ca77151e2a6c54240af9af60dac09d836d27d237740718093008206e42da935d080606f472894ed184639646948e370b5200cc05741bd8a6e0dac09d836d27d2377414a81ab0366064ca6441b986d604ec1b693e91bba0a543b887691cba06e472887530e662d9a0dcc0e30126)))) (q (q (ReplayFast.packedGroup 6 0x240e00f823c8e7b240c3ba87670dfe1cf42b581bf037606b40da8a390a0237da481c73d0af6374c0dd87751e7e07d41779241120515ee2bd8297052a2aee0068d108af709942bd8999801a347239ecf3f0e7a0bcc481473d85e61dd40dd81f505de1d9c39e86ff26220bcc3ba81bb03ea0bbc39e876713322ace3808a458ad628e239ec2f324821cf46b4828d1ae1266672f82a91af90a7e14f90e2891348ec41e84889207240c4cc8d490542352a4ccc2a7055a37aa481cd6d1a760a8c6b847af9af2529469d47a3837e06ec0d681b51c5d045601e8114868b0ca41a2476f879a1ebc680457d8ad615b471283cf1fb633ea1c4c039021e3c4c1c4450b81aa1e7a23acb610a7a2d9a238c5690ad6240c95a8abb1aa50f7e334866b07be35e2212c5ef0be235dc5228d6687bf539c6b442d587be335c3e88f3f001e11d466b83df001e02d416a8471158a266421284030ad615b46f785a10a02349c27f86d90d4e0eec7098087070e034441280ff10f61e8c5594475842a1dba1efc3df1e7e003c2b5876f042228e46be43df8ede335c2388ac50d4e384c34f86d91e7e003c05a82d523d2266421284030a6e15a41088d7d1aea0f0c2d08387104a21ec2ee8fb907be15ec2be84750a162af27dcc65b1b0d38be6fb8d010282355a710c00f106a3cfa70fc143028a33da693c4711332520216ac00f1e7e0b54108876f88e226642b4876e85ab0f1416a483583ea20d410b8cf08edf295429f8b3a88e31dbc56287670a6e11c43aa4cb3801e3cfc2c0872e88e3335c8f48ac5084a06fc0d6856d0b6218ac70f8cb31c42349ca1e800d01b611c41e8896e9967335c8f48e1f095a32ca70fc49707be335e3b3876f0a6e1d4c562c999158a387c66b4ac58a7215a42a485471589387e4cc85690a9e3ee2709c9990ad2304c29f8a7e9bd300dcabf4d6f8b564d4c9284d438a1a003a65ec013003e046a659c00d1a4d2f165e5853d17892f4e2a3853917a5266629b93e4932326442a389988a1735dc2858d7898c3387c6308a0906262fc2212c569084a2ebc29c8bb2944f4ac451384ed195d32c665e853919653036a5b8c0c9577393c1598d789207240c6b08d3b053a350a481c9031bd20a6c6c54aab955615246584aab955614e455449a98b2616243194425884a101c4d44425a02e10924d4c4211a4510ae025810a884b26a42128e2f08563482212c425084e34ca501c39b073200442c283b491f32aec47c49a19506384c1088d6e933f280c4cf834b134144961a58ceaa173198caeb50b38c4618a42cc50478ad2011435387910e2e1d3c3be90138c4a18b4abc4d518d521a842cc4b3f9aa22cfc27689c49b8721146e14c8f991e13dc50b4e4981da0ae408d469d8b5e00ec24c869c89cf139c7244fe786c20ee27d4c55702c6291a78cd4cd0df939868239526967b017459e4e5582da1c8ca128b190681061ea168275244e061a728d083053e4162716c0c9004937ce42284472b61367638b87508bcf1dcc3b286fe8bcb041418584db024e49841ba45738bce15cc2f2402b805653126ccc5c129ad36062768df28a2314445b24c7d88623f9a63ccbf92ba12d560f381e3063a09ca480c3bf14e923fe48088fe966b3fdc1088fb292f301149dc48fb839a2cd2010c021087123e65418d81042a35aa47bc6c909f63c6a479cf4304223da2478c1b3224923be3c18e5091db079c0f188fa89df072427748eb89424dc2474c03d1e31239e0608fa891cb2a0c809458184261602470c56b271d23464bc8c7c8487165c1214191863a0642268c5c509a1232633f8e2c918b1c5c9c4485f8066217a40ac5af16a91dfe21795fc8b231b1472a45438f1e31e21fac64b07e9031e12088df018d13be3c0934a86ef00cca3943658776526a197c21d281d0cb63bf84ee84ff0c6473042678cee3662121c6cf04fd07a60e2928c830f1dac1784021887a155c2004017830e0ddc00b80210046099a010c02103d223b2010c021118a524c1bb93bb030d00860c383770f26005c31592990ab600842ca8023080210ea00ec0c1247d005e00b81e703ca061c99b946911d1005e46681c903ce07940c3933711ce055c00e81e304ce090c85c832f119a237c0f1801711d24cd440e8817102a1fdc12488ef01820ddc0ff83db065a23cc9af88ed1e8a1534211841d21a2435491790cc865b14fc949424391d2234499a82431039099e46f824104b500760f381e5030e4cdc46f81e311d22344a3490b3292e07dc76088e506c20072122c34705ea099a0f4c44911dd061e0c388df0482165c0f3858b0b2a078c2c888e911f2234447387830696075499a881b103a205c3e687f704b607a412488ef048a0d841d188e511d632a49e2424583c620bc00ec01d0b220edc2cb858b0b2a078c1ea946e83d3033c0f2943503ce078c46f81f711ca0d8447885970b1616542c8824506ca1ae435e82f105d64e7c09082f304860c7446488f7065a23840a7905903d201bc0bd424391be0da40f381e303ee090c472836111e24fac464437791be090412e418791f2079c0f2833d02c223340c3835711d10d1633893d11b39061e46f9269030e07dc468418783c640ec0f390b903ca42cc19e8161067e1c241a2832711d2234447988cd05fa150c0e3818706ee3d04019829d0b5a4b0ca2e5269a4d22392a1ad4352099) (q (ReplayFast.packedGroup 6 0x492205bc009247102d6004877c807300240e0402b888e4efa007c009167a0ed2001c00b000602aa006c00903c61d043a38625263d0026004800d001200ac166856b007234349ba8d2b262213fc36c83bb001e3cfc05a958b1a2100e6688800905aa00e40ad8d32807300ac166841b13810026084802b0072003c05b8697104e49f4412887b105a1f1c2d080b5025206b407e838506fe0024166813f0bba042c0ee82111b0e109430a85bb0d1235f46c5887709ee47a43d7413f805600e400780b70d2e209443d8129035a196c2eb8d8718a2042a084c13f005602dc0d6838500120b342dd8d7d10ee06d46c5810901c20e240f0817d1ae106d60158039001e02dc34b8829111a0b341ef8e84827f00ac01c800f016e1a5c41687e9059a04fa05bc02b083a1014691802b083a106c16a81db016e34ca094c1ad005600e4094800f0b4229d4903838c825306ec36c8129001215ac2dd81b48377209443d81ad0056003c05a92ec836b43cc6be41adac1600aa094c02b2c160b3401587f30fce20ac2d78a75240e1462084c00f23d23cfc6bc802b059a084428c40d1a8e22172059d361006651c2015c02b1a420034059802b1c4a15ac51c802b1c4a003c2be80b51e7e0b3436c8de91ae902ce2dd8008805753c4004c1bf025200ac00480d10165002601581bf04320b3416a81db0012100c08483cf11b23894219842d035904263ba802b05e61d9c0688ab280131dd401582f30ece034438081bf04320b3416a81db0ad615a451c855d0abe397c1e781710b5a06d42158d57285e002408441b58e4e0b3416a81db24ea357c7228e250cd21a72068c1bf005608640dd80d1036a03f468e800d053e348420d8d32853f32cc41941b585aa076c01682cd29da01044d585b5073e0eec0d6800f016a19ba0d6c2cd053d03460dd81bf059a0b540ed81b5035a144c219842d01a20a7e72d8e390cce34aa068c1bf059a4c440078f3f01a21b6405a8de8836b15ac1dd84ff079d06b616a81db005606fc10c82cd035a06d42b4829f11b2100c84a429f837e00ac6a7814108e106ee0dd81bf0056051c23841bf80560bcc3b3856b0eea06fc2c08d7c837f33c40158abb02820f1414f800e805706fc239802b078a35d2015c4731a2233c40df802b059a16ac36c86f9001e00346c583c707be12c4abe45aba62206fa239c129005a06fc166800f016a087498885ab08e51c3e6758b5882530b3416a81db19da1f6407e870f19f626ac67e81290cce341a094c2d50252076a387c7d919da0b34387877905aa076c6b188ab19fa02dc683470f8962126c68491e919fd19be80c8d8e8b570eec36c8d8e853f0b346ba85a1078e43ac6bc91e929ce362c14f8d688adb073c35e866e837f06fc2d58e25079e34046be802d059a0b540ed85690ada1c3c69580d50e7a38e405b842d07f6396c04480ab28b64d8239ec0d5059a0b540ed86671cb610cc2898e5f0b5a556466e470f9a560b540ed85690ada108c2058e5b18fa38e22d5c3cf1a0235f416685af19ba556406a8d2a879f0eec3b7800e837f06fc1e783c9001d0f3e5228cf1059a1b640078f3f1c4202d46288d8f1bd2220401d8cef0fd233ec67882cd05aa076ca768ced26c2341a0dfc02b148a16ac0df87670eea0f3c06882bb0df90f3e1e78143001e042c41a89be879f06fc1e78d8b23d20aec6bc849101a10f3e0df82cd05aa076c38782bb079e26aca768e411a6e199c735470f837603440a184708b571d9c3ba86870df90f3e43b83cf1c66358424692751c9d0f3e43b84a5091e331c6a741bf8db206ec16687670eea003c37e80b5021647a441a81ef1af22aec0a18491037d07be0168d8e837f0b344f741bb879e003a015c1bf03761d9c2b581ad036a1dd401583bb08e637dc3828a1a805706b40dd85ab19ee35b40df81b503de387c6fb83c51bde03f4007802b112507be166870f03de1f846a1470f99ae21d2238c2cd001e3cfc238850c8b57003468d45818e0a28e214fc5ab053d10ae0a387a287bb114c5874075862e22b2015c10b016a47a42b580390b4200ac67b8cff07ba085424d84ff0a020eec67c402b8b4200e405a856b08560f1c10b802b0b02140436c92ed10fe1ecc41580751146050424d8df48b0306fc0dd81ad036a37dc722858129c10f7601c82cd19ee33fc6808d5b12d20f722bec3bb078615f22bdc42909f111c63cd8cd6859b1cf42bd8abd059a2b1423882ad01a2003438788e888e32af479f800f158a08442d1873d059a1f44238856b1c1226647068037092253c470283c3071a209443d88b318a1347616a815a99f31b649eb838c958b1cf455e82cd0fa235f42bd8d690cf20a2c55d8471001e0b540ed94cf29e235d41e18d870b3a35e43e88d7d092202d46ba8039071a53e4412858510f6311c36c865b0bb90b361668cf919e20ab43ec42cd859a2af439e8ac51a3a00343e88d2a9a3b2af439e856b055a42bc7064ac5957a1cf42b590af1af90b360078abd1e7e085c2bd828b05aa076c1668d69157619e407e94cf005616746c342cd801e0f3c79f8217016a168c16685e311021fa42f942cd842e15ac459402b801e0f3c21580b50ad603440158e0105992af655e8d8b1c320ab40068d36957b2af45624cd7805a012c1078074958b35c41598998957b0abc1588aba88e3119c8f4927508e1) (ReplayFast.packedGroup 6 0xb423e3c7c7192a2a9a3b4c7690ef6199280fc5a31485405e80b83cd0782459a805c64303ca53d400c950f185e13ec6cc900b22414066322864304b2211406c80551c16543c03d83d52242005c3bd8d510c2a36926c4c7631b11405e76a83bf1dbd402e2da8ddc9fc716341dc4e5d85de39741784fbd807e020a204c4091f1d3e3601d85bf1f193ee602283249f5b0b2418f4fa38dfe51043824f8d84222912521c21714853a8681f8ea0966f26f459b8319161d26de68289b69f1316142c786ac9e7f1004291843c9e2702740b384009d0b0f047154dc187823702740c41b1f464b32715c5af041e38aa735d2270645397e18d831518ad3706025820f1b81370e3048724942b285458e410b8daa370c08587f8906311045f841a3834620c42324e438d960c747214e4f8f2a1bf43bb8e4e90670dac19a88329cb7026c0124e51866e346a551c009154600e2727c7950dfa573c7274d07864a341a727c76b05a139161b681370daa00e419d80b49c770db471d4e41a146087c7524e3b826e1c0493549af933e26ba71cc7930ea138ce16a81c1058938be3108627254237aa712c93f0a8e24e266fcd3305e111fe23f8cde8dd71e1437546b385aa1aca710cd3b205d342e685926a9c3f0dac05a8d678216359a70cd5790df92a063c98a810169384e2028f8c9c1b15a43184833807203c44194e098ad21c92702c13700711b0e2d886c30c61380631686251a6537de16a93f29beb16542c586309a3b006468e4def80120ee2540c581076e1b349a34a3d87d648fa4d6ca81135a28f2102c4c90a01016e02d82049bd734cc05a4dd9863a354437f4dd38b1e12126d2c8c317f2354418f4d9987b213eca874d8b8d960c746ed4d878f220b32496c92d121935f6324824111be0dbc3ca9579016924b617f892c9af7056c1054d79816a056c699820a9aef0b7c05a4d7583b20c8c16e80389ae731bc29d8c5a9ae312b434b4d6d8d2e12c4990495f92ce245c17f895e9ad317fc6b3c71d0b3135567e186d10b3101b68eb91632272474c03690dc8fa735543e9905b2149265628395b309fd248e49189672512265262cc45318b11cfe0e7873e9ac7192412088df06de189c55d4991932214e429e89949227073c4894d6197da179a6afc36f0b024ab26adc451130d355e38d932e9aa710e42ab8a368dc33e243708f849a9f06ec2424c4b8ace312c21c4d4b9a9612b4257916a9a97459425891849a9312ac7fa4d43896212bc8e84d3b894e12a425191dc9a6f16041da4d338da61b3c2cc4d2b8e36059c2994d2789924d124c5d2a71315348e30480b49317116c4c54d218de21bdc05a4d1d803e04e268dc6f30df602d260dcc1b05f6315a688c44b1571343602294309a13025c0664d0791ea1412680c581268d33c66788d0123761b8c8d64d018dc21b948d84cff877e453a67ed29f0c6d33ee8ac83cd1da533e63ca8d5119ef55e437f4cf1a2ba456436f915480db1b842cf806c99df15a4239863699db132c1ec4cdda48e2ca266bcc31198f1dac6ed4cb38b8e47b24d3c9a71eed31f655d863098ef07d454181c105ca30e62b4859898674d5c2af4c318d4e2ffe3c8875082cb059401c4ba184164ec49138038967b1dac3b086fe963f3ae41924ac5827200e2560c5b1255d2af68ae82b31fd52aeeabc812895671d1c16a4aa389960eca522c5a11b49290e02585bf295526ae1559082934f1b847bd49999e361c0c2d895788a2f4ec401c44bb90d6219c42a8859097612f43ae819d0a2d25a62da8d7a92134bbc6d940fb836206dc07d436586ca4de2459cfbd16c922ae04e80389147059c298487788ba21da449c0f1027121fe61c946d134d21e663482ff186521de2258c3086cb0d942298ba090eb16b401b9030906b20d497944778afe17a423b8509080121760198e81102700cc4094835a84a28da419c1c105091f463e8844b0fa2117460746698cd244b2294c52911e11cd639a861a90530cec11e47c19266114c58f44898e3614ca087c0e102fe00c424487c1021d1fce04880b28fb3059c1f780a08fa73554159829b228d14be1f7852e8fa3300c2288bfe8f8f153c29e8aa28f6705a43d7c16500491e8e22f94fa8f3702741ff477d825e03ea3bcc0d51de106ae0d58e511f691dd6276810506161e3c1a987d28edf4c6430184388ecf16bc928473d818e095a39cc24b04d1016e02d80570071142e017841d0a151c1e06c80388e030cd401c469d807a042234bc6970d3a4094255900a8d3b124c24a90148d2f407c8174689813600e233dc0392762042209dc5b1299a04ec33986750afa18c2337c6c909f61c1230ac6d5026e1fe46948025284605a401c41478c2a19bc0a381431f6519be74d81451d051856aa98ea48b7716a40f6400980122cf22d5c009278d16060048d988afb002485c456b80124e8a061c009018515a60048dd88a270024814422d801208b2239c0091fc511c60048d72885700249e64425801238ea1efc00918ed0f3e0048fac878b002439c438d801221e2136c00904d90e260048a4286ff002433d42d580125642168c0092a250b3600495b4853f002456041e180121c1a0edc00905a1070600493a0837f00249ff41bb801250120dac009279505460048150835b0024968415b80124c2209fc009121104a600492c08217002493641098012))) (q (ReplayFast.packedGroup 6 0x559c56e8adb0bca15146658acd15ae2b949c493b884cb0bcc0ce82cb15a626c40e68375102e20349e8827f15c60c8c27b84e715aa138c1bd8add0daa132c1b08e5d04ca2b449408adf0596112c22b8ad926462b5a273c2f3059626c413f832506462b8c27b8ad3039a0dd49e8881b10aa559c27383d10a6e497456e84c306c22b6c15a82b70d2e12bc8d444e787760b2c4d8827f15c613dc9e8819d019e139a13fc795059609fc30acad5033a556c165844b08ae2b6456b81ff085e4ae21bdcee9079a46b213fc2cb05e626c49e8819d019e0eec13f837b07a2139e77491ad219e55bc83d437b85960cc65d289b084ff2b4c0e6837510360f6426a84fb2ace2b748558ada833b0b2c4d8819d04fe2b8a0cec19d00c20b2c569831909ee1e2427390e315ba2b3c9e888f484ff0b2c56989b1039a067400b8259019e1e549e6827f06160bfc5668acf2712362c36582cd0cca2b9437f87090c221e0c343837a84ff01847af915921c62d14567914f0d963e8a0cec0610c2a0b2c56982f3136207341ba881727a220345718323064a13dc3c4827f06da139c090819d15ba1b541b08e5d04ca0adc56883310e121c342be8e3915c918561658ad305e626c49e880d701b201843ca861512362b5427a8e371c1623ec8718121159e0bc41b6831d059a39a695783888c2b0b2c56982f3136207341ba93d110361f3406c8061002e096403c807b23d213ec734831d0c2947a64d88add01624dea734c9b105e62b4c56790e3174b13b456d4b45877e107401a85a114ea20b43df80ab1b66024487d826922a1197e32f89a1934241fc10c8eec9343086c10f8e9c8cbf4564832821d1da50b2e1658259108a18ea096c035025918ee31d90652076085483f463ba562086c10690d28597096416593fe8c2b0db430a453f8836108c7b742cb859618ec29f426b83fe4dd4135463b87aa141a29fc2cb04b2211491094008767274c2708ba4859750143ca93eb274639a437c8b45063a26841798259108a19841b691e927721b2c2be87950cbe0db406b80d9207a0154664863b0a7e0ecc55182cb06c114fe06b80d926be4dd494f853f26e20efc83f82b3200947a670a91e903fe4ba28f4d1e923da52529d1c3d51cd32d144d0879504b2500448293f30cc92d1603089a10f2a0bcc12c831f283e5004a0793a327d61be4145865f168a18ec66483bf1eee41fc802841d1cd1503e12c941f07aa50024d0c25913424ffaa02d3d1105d4ffe422882e934313543ca89a127d64fce1b686cb063a4fcc3ca86fd0cc218ac16a94cca7e71e5437e93e527d74ae480c8664a7cb15f49a9c5690b621d0431b49a189aa1e5400b8259063e507c6d2866526f226849f286290c4638647be8e61207a0ea431d83bd26a54f963ca801709aa36949f286649b4b190c3228da4a7cb0c7c26a8795002e19849bc89a1292a3df4ae78e60a7af06bc449847105894f4612c8844a79b135478d86c901614f2ea3c90c8a78f1af45d84ecd9de637b476653c5a0da45ec10e8eda81a300cc0684d7f863235fa9dfd3bf17360c544f053bf862e0c6c4e853bb96a209245df4d7f95a62b8c4d88add1afe2b6a9d1cb8d16da438c4e953a1807a57029cfcad313620bfc5674149972a27445c98a5f172e0714080846902914e3eabb86c71bb54e2632186451aa2179a387cc9514c1056e541815a8a7f2d8452c853f0e1d34063c98d0125714de63c993792ac14e163c992e726f3164433286c7268d06165d589d3171a29840c28ba2a6eb191c47392b8a6e31f1c2208b8ca6a72eac4e98b8d19962e8a9a5c9d100de2b4a5dcc9d517722e3c6658baea66b14842ae532f908a0d82872c20f21c936165cd89d1173a36145c9531f885e5302988c1cd0bc948c69c29230a61f53f45ce456d94722e545cd856d13a14c262248b909cbf27545c78bb1176e073426f4a1f8a7a2e5a503ce5f140e0c5c50f52ef8b3e290a968d2e51f054b0e85f82171da94b0672e8322a56b2c9c2a78a50a56342f41089158a55f0ce401c529f802e064c0ca803d27614a4e1d483ab1a554a3683e8eeb043a46ca087c497021d2956a0d8a54a4eb06bc0509226a4df4ec4238526d802e075c66a94ed031949a613a833ca4c30b14928cb1903713df63788f7ca49302d46aa8500a48f189c31086632af233dc3a0857ca47316c4356520786da489c012803901ea0bc28f6c6631b6e47a438b8580a3d3035c06c8db71b26385c26480390a5615f279ac5b12145375e6ae8a39106123566eb88d51e693e3e2028f8ea2730b149a88288a25b153c5505125aa4a0642837cedd230208748374c6f8f024c3a636cc6d13b231d49378c6ea1d73a1c523446d8b4211b42ee50e3824a23ea583cb07162244945a04f7d8ad235426f7ce87254a4adc6f744078842101c20c8f7c98b7316c5138440a17302dc08b50af89da31fa562c1ad158942960fb82489c9b15242a38a56955739345554e7988822c342248b0e9ccb399473c50a385aa1ab284acced0a01420e1d48500a0b73a1c81fc00908e140f601f95bca0630ef4932502fa17e419c1089166a053085410d903c91ab375c46a4e67883210747b348f391e63cc265bc5b328c12aa67338b0c92bb32dc9a08c5b1552257465a50258ac234b26d6c36b007136668c991bb226636b4802400f8012366400742d1a572) (q (ReplayFast.packedGroup 6 0x17941b68325033a005c12c88190e1e1e4c02289790cca38bc1d692e88e1f5424179870f112f052439b80611c3611040c08a6f14e229842ed87331151206605784e3064a20644bc802325d1206605784e319320c8c2f2813706da0bcc12c8737101a1c3e283870e901b075c03080d70072058c220853713ba065407e8e1a89c702bc2f287f906461b541b6832505e606744068793008a25e40f080b51712138c38b84f715561102406c0af0bca1fe41918325033a09640a4880d103202bc3fc8323026e1b54192819d04b221141b08e5d06d60ad415b84c307a24bec829481984b2067419183250292203409b836d05e6005c06c80d700f201ec01c816728221102406d32f04ea13dc5c447f9864604dc1b68325002e075c14f851783ae035c03c807b0a2d1ec65348357179d0a7ea928e8701b6063414f80bb0f13044408980248e6f1e243c18bd88e1f21141b545e585e602bc51c82d304b22114280836a89c7548c4ce436b9d56410487742d1a506206c3e684410f1e0b42169c7b1033a015406c8a39088214dc94f9283103a21b40ea878f081e40f40308dcb1cbe4ee416542d19c36179464e414993c60d5c4ce410b836623c40b08e08815f042c1688b8d269605241b5879504b221140578eab0df2130c1358b93171a4ae416984dd88ae2e3a169c64703fe030471193b911ce4d7c21794111e0502be12c884505a22d340858b8d02920dac3ca801701b2035c70a891b00aa382c81e8025007a02bc37c84cb09862e4c7e581f716d60db418e82cd1cd20d82057c7950cca1b2405795cf11c24f94859844b075a2e42168c4dd05e64a0c40d87cd06d6110429b81490d92042c3ca819d04b2138c37c84c305a219143238661132e53dc9748e2310920614a088ca908960b4c5b8831d01c50b462208537033a54bc22085370f1e0b44424806f1c364b54a6144e38292573c1b580af09ba0bcc94188170fee110429b86c902161e5400b825909c6203c95c86650b0234dc97486431b4a54f46a8801b0cee121c16987f889c7573c29b86c90f2a067400b82590cc24f942d893b911c21ad4859831d05760eb427190eb0a92151c68882d089bb0dac0a4810b033a036403082f32506206c3e684410a6e1e3c364879500aa382c94f82d11092386c65481811bc60c7452d42d196fa48cc387415d97560d5c5304149821613fc179810b06d6052412c884502ba2e349a58eaa82bb1e5405782d105e6052426e815c85a3203c16844dd8de20bcc941881d10da11040ea878f015e1e540ce866127ca0b5431584dc8c2b0d541a98a7089bb1bc429b8f1905960aec875415d85e6110429b8149015e1e540ce801704b2367c37e88c31c9e1dac36386c50d9603040ff92db1a020edc859860100320ffc7c9815d1886115c5be426b88962e420a4ce1501ae036403080af0f2a38dc02a8e0b1fb61bf433280b504d61a1c9f287090e824a7c9af9411088205221b5c2f30216139c9418819112e0dac95284d506ea573c3648795002e096426e880f257219942c093d51a6e190c6d284cf0cee006c6a887f9090e402c7c944dd89ce1e3c26a83752b9e1a1c364861109ba15f21b5c4e7207a0daa273cdd517190dae26a83752b9e1e540ce80551c16020c332803d09ce06cc1b580931b620ef45be44e78c220bcc9418819112e1e3c34383750d921e5405a84dd8e121d04a2a8a210a8e1cda1bac3b309ba13d44ed410b84ca1e5400b825906ea139c27d9121015e042c1ec44e786ea09943ca82f309ce1bcc30a89d117262e543aa8a5f03ae20343b4880f0b0237ba428c449171d203600b86610f974a947438cd51b6214dc23980fd261d18561799283103a21b413284410a6e07543c784e70df2067400b87cb0eae18523e5c2f32506207443684410a6e07543c78795033a20343e582ca901b0bcc3adc4410a6e005c66a415d83ae0c7c82d8e3302ba4f8c62644e786ea0994179801704b202bc1ec884509ce27445ca880d17261d6c3aa8a5e901b1e544078d89257219946cf85810772190c6d285b50b32017433c82f08eb73a1c9364755824e073c9ac81010eb650a2273c26505e61e3c94181d50882207443685370f2a067400b84e70eda19843aa861599aa0b2a273c537033a005c66a84e686eb099430a84fb015e0dd230ac3d50c291f2e3a987170c562aaa30ac26500f201843ca82f3033a103c33286110c2a27445ca81cf024e1b0464e8b6b0f921f2c18e86cb059a214444b93e916b21c2426086870e822e2c3ad8b9d2466287c39b461580f203640ce80170f1e4a0c0ea8441103a14dc436929f09cd1796093818114d1139e3ca8665015e0b2c9bc93b90c42189c9c2819727c90b2e29b94111caa414c99692bb14e1042e1d485b505960c7408542cb8f2a0c7c6d28f7d0cc9099626a8795002e09941ec8e610d92573c2da92a52a4a226c6ee86770ad24f02132c26513a213b45c9426589aa0964730826509da0b2c1ba44e3969e2eeca8b824886eb573c3648795002e0ea41d190190cca57cc4708c3885970db4a8b8a8284ff275c85289cc84cb573c3648795033a005c1d483a32032275c33295f311c24d1c70f90b30892347a0cec2cb13620b2c569827f15c609940ce80cf06323b4c8ac8cfb27a242f4025832f20c909fe3ca82cb0c2a0b2c56989b1039a09949e6801711ee) (ReplayFast.packedGroup 6 0xbf44e640af89d25152011c157015e2b4c0ce89b103662b943c9802314920d241a98ad1159a4b8c38c9277008a06940d88d871c8a2b8c51c8d7e804702bc0d98ae515a60964565819d00462b640c28acd068e0c2c56892832756054c40b4185815e2b4c0d98ae50f1e073400b818506ce447c17982cb15c5061605781b315ca01143c98ad3039a055c1b6881d102e21b43fb8185024e2b7436a80b50e2e2b7c66d8ada8367055c0578ad304b22b2c0ce835506ae0d2c5668a4915a2075c0b0942d04ea1d843b687230e420cf456f9349044a09a4722935125ea06fc0ff8add15b603f429b812115b211a426d82470ff61f344268841096a0bcc34382be82af02bc56789b1024a2b4c17f81cd0f1e4a0c40e88170fee055c0c28a4926b22b6a0c2c259015e2b2c0ce802315b2091c69c8225065652820abc0af159e26c456982ff030a055c56a4185815e2b4c5729283103a21b40e684f525762b6a0abc0af15a60674572835714922b3c4d882ff174a1d6a0a9c2252a85048e184831716c901361a4804c82330d5c52c40b983aa088a057c0b902462e344e880af002e139c08c8a5f02a62e740fb8265277e07a414f826a82a7073c12c819d252e0d641a8886b16b22dec3e68ca9108a0ba45b54119824602e45c68119004609aa08cc12313a2073c05c84e7171a4d2c12c8b4d015e06745ce878108962e440a988451736046430f8b6b11ea2e520a9c795017202bc00b81ff02ae054a091c0b9015e048c9df8c99036609fc0c28249053f1e4c0ce80170c8e0eb495c93470c4e1c4c3668e1f1f862df45c485db1bf509fe0d995090172048c64c93bf033a225c0578259108a3a5a0d9c0b9024632649df81b3004609262208537277a4ba20d9c0b9024632649df8737088214dc0d94185815e0a7c091c0b9015e067400b879503ee048ca848149062a1e3c12486c902ae1c1426a8441030a01bc2258e1b03022992124c149062a4a0c40e886d0f620924168806f17564a5c530424989ca0eca0fbc79503ee1bfc34f86a5266223e4923866483ef1ddc9238d8882471e5405c819d02460c5418482fd0bca272c4e690971c85048e09184410a6e1e3c0d9d52f2866487c0d9880c82af1e54ad9801703fe191c1d692b90c0257cc67c88f90275054e95c860109fe2662091c0b9015e135478d86c906e902e605782590172054c5cd89d1169a13dc0e7812314be055c5ce82651e6e07a443383a303ee1fdc1248b9084cb14dc2a6827e83d32e544e881cf173613dc40c8f3682af13dc12c8b4d033a37249ec835103d22d644358b7b172a201c67281f7282a2daa091c15313a2073c05c8b9b0f0e13dc12c8b4d015e048c5ce80231722055c0fb82490ffa21b4132857084ff4ef45c7415782a602bc05c8123173a008c5c88259169a055c132c537277a21420abc9d1172a049c0e78b9b09ee4efc79b856d10d6219c3e687f7029e085c124412393a2073c5cd878709ee09645a6801702ae0e8c5c881f704921ff443681230ae107de0fa81f711ea2daa0abc9d1039e2e6c9df8b950d7a1c3a0a9c0b9277e02bc0ce815703aa4a0c220827f103614dc3e6815305a60e8c13293bd065a0dc41a9854d06d22d721b8c32d030215340a5812516dd0da61b68793033a005c02289790cca38bc36994db065a1534a9f432d94ca11245314265833a2674132835312f2272a169c0af01720a7e9df8259108a0b4c74b4153a77e4a0c40b87f7103622843e684410f1e067412c8149053e1ec41d1833302a60cb45a98bc1214a2de2196c3570e661afc52d429f8f1e46fc0c08a6f14e21ccca04427fa77e1d6a132c9d50892275a0abd3bf04b228e419983a32506205c3fb815309ee09fc4e4415396a22ddc0fb93ba817302bc00b88f702a627445ca84e102ae02e452f87551725055e47b8b9509c2073c3ca8303061e2dac5ac836d0d964e246c580b50dfe19945c98b9d0e121a1c308854725761e0443440b991ee2e5409384e1039e09645a68369033a005c0ab802305962e4c5c88b590172360408287d70f921fdc123822506564eac5bd4157973a23dc5ca812709c2073c3ca801717264aec3d5886b16b21f3442a9389029e199403084c10d721f2a0a9c0af033a005c132815702a60a7c16580870f2a110429b88491bc6351c92393b285974e3c66b429faa1223dc111c78f2506110440e886d0595055e3ca831506120bf41b88373139627349c486cb1b16199416689d90dfe278c30887090a8e4aec343886882a709943ad41238a6e3352057c0af09c62e6c0ab8b8d0bb627440378c9906460db419282f30f0e073c4028b950daa04dc0918a5f0c822e744bc84dc82472e6c5c682f3002e054c0918b9d12f2008c9a7415383ae00e406b829e824701bc0e785db0f0e20140a98163172e14f4373881110d6219c35d87cd0fda228442c8c9d029a088c19686e9262a048ca71415789c627440578b9b06460c943fc8a5f02ae2e5436a81370c822e744bc83a31151190612c819d06a22dec4228e5c82af073c3c38259169a0da41b68017024e1af40f48b9d0f2601143328e2f0da60e940f080b517222dec38481570c8107a60f48819ab0e21aa3fcc4e313a202bc19287f9172a20645ce8979004622a69848b8e90332e6c35e81cf05e61c3e45f8b928bcb278c1a589ce89c702bc2718c990646)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x110a2acc1950746494c0de8677090e51f42ac95f516521f2c68f8bb88057008c12d864900aa4c9c1c7832507aa40f41798061005654245d5898d147249845d48dcb17792636011832505160c8c1dd82f307520e8c09b86d51ec639745d28bcf101e38e44c68bc0979f008c00b8249072e0a7c5e0c7db0a3b0ba480e402b8046096c3248055264e22841c783d5207a2eac28e8bc1034e06dc9a8825725e600ac7f1823c978328e4011832305e63d8c24281b9032a14dc62d8bbd88b6259a5d6c563249514760118323074604dc92986d506c23d8c72e954d032a499c2ac851d0afa2ca43e589370fb6347ca004bab804601549938b1e975332bc51284df196926363c08d2f13192e961d485670f261ff43324b9b88962ef2573c6cb240d02e605c8b92952f4ff41444307952e2112182cb65060a2d945738307136505960b28024972f11245de44ef804a03c607884ee972b22fc31a46e987aa494a34bc023145e18d233dc1e305ba19ea169c2d30d2e12bc3744b8f8d961bf2182c31b06092e2656a8ba90bae2e9a5bccff720e20a6c8934b038b6215a43a086309413282458143f98c0a0fe2294cce10b26499a168c52905a12dde5ac89cb062a2b32581c9eb062a2fc22edd50b0cf203d40788dad050517565b285d515d6175c60145d58bb61752500c60507fd0bde17b8a0085f345dc17c8b0286130c3c18489d093ef0c3c18482f713ed2a863c886fe9433286460080ff15412d4e5f6856094130c3c1848a088c0b18146914b2daac611745964b5197fa226a519c45d18fd144e37b86f90d960db44ac8d2105aa144c9298f271b260bc42c289f30e321ad250eca1d2962112c519451b88822fd2241c51b0905110e2e493452bb2110c16a4981a54e26042298caa969b528c6134b4b980a11446054b479c0e26c2032cc510b4601925a2caef08a22bd248ec449181d05e6633817912392c267ed8d930c9e0072582cd87063d2bfe2c88cc495fb0b346bd45918b224bac0d24acb93b62e7a561c773003a29da1ced3db07392ac630586071a412aa6166831e860b0c144f24aa78e9a1b0a54ac36d0d9615a2544c6350f2222fc37e4a518f2233da0aec15d171929363c88752947f0db46f54a3b9f3a05f48134a2f808a11ca2acc5590329288e31a836d196622fcac14a218a4210e23fbc6cb0fed054e0a9939e93872e644ef87a7862a2b823b7c58d0b0e164c3b7472d93861e9c3964a1f8a364da20a9c15316d60c0c4e84a178a92151c553432b82c20caa4fdd3431861277622e8bc693b711745da49d78ed61d8437e49cda90a2f2a39dc73b1769272628d843c937b124c8f74997937a2bfc17f8b0e89cf139c57e4983a31e4e1c83d497989da26ba0d2c791034925d65448ac306962a524b3c44112cd245637b8f7c920f162431841f794922b940fb8ad091f7576421b475f806a1d7a471c5b3085e5182470c27506821dac72e48bf8b621d1c2b48632915334cc32048a1802a4c4a44bd1b1200212bc8d54869813e111a428cbb515ae175c5db484f909e0ab414a8fe4909f44cc14d900490931e541b686cb059a0c749a993e8908325342298bba8a170f04285400d8c5a00323d2c59d0f4907be10e81ee9033073c6c047f988521fe20fcc01703f113660e684d8859f0b3cad841b38ec606ca40bc4a91a8520463108d62901b008c68640bb8176036a13ec71d04f914be0e4929682d705ac2974807802e42ca268c05d09a1201628d842d0b0e0ffc00f8589090d1ff63138621002e16620adc1f502b51fee15994f28f3f00bc3cf47f98be2493226cc4d912e904b62d0812c8eb3085c3ac47f7a5e250623f9c0172ad111ee00b85c9268a0b3c23d90b28fdb111c42247db8fb6114c65684f714451f6e48a84f713051f2e62c89628f9325242298bac8f8743642058f468f6316fc6f447ab84f20af23cec7db22cd1e3e15682af1ff51e0e2018cdc8f03238c8ea841d1f411d6e9df8eba8e43127c3904755994a114c4bd47338e6634ec5a54733a3a2475c257900c8e1f1c3c7f6849122c11c862528e208e1f12342538ff08e133cfc21c44e7920e139a382c2af0532417220cc2ed25e2489a203c42108323dba14fc407053d1ba624b8d71239d1afe6688aa8859f0f541674317862e0c5451a46bd8f86419a35dcc7506b22a52320d2f12705187e1898c728c2b0c341858a3e8bcb306c17a8c2886eb399c1ba84211ec115b667f915889df03d401c427d84fa0cfa274c79d274a4a3a273ca0905fa27ea272c99b14960c2c52744e3802e508a26eca51164e0d5c58544b58f2a1bfa1bcc67906810dce76a84291dc10ba662182e886e30dcc1b843759cce45921b9cb0506ae0d24584437194ae293452741c7838e1e0c1bc4369a3a6475c7c090890b3e2d1a196c4170fe50cae04d823e85d330ec548835118c50b4e9908d6d26761a5a138c84f04e10b460dd822c84e309c42a3854915610a7e96892e51c2509fe26a8a2f142e322451d8a9e84d71b2469f426586aa2b9212cd30b13c252645cd42498c4e1e4c9a392a11f85091e6aa80b482332d9c08c8b58844b2e2c8f242238bca27420ffc61527ce2e720fbc35109dd07a64e889e3251226720d9c1e30ed634cc09f41a5aaf238643a080b4833b02741fd41858cee0b120abcceb1b0905260a489d08217058c0854153862a) (ReplayFast.packedGroup 6 0xe943c18233087a070cacd42338ac2288461e419980460972085c0e300560f546cf826302160c7c02a80d900f6005c0cc8517025e046c0fc419987aa00ac4eb88c302160c7c6c3801701c6367c12e807b01b2035c36c903d00aa0eec34e950904660b7416b93ad00720cfc0d5816708ea06645b18b6116ce29747a0865b1b3108ce0e3825715ce0e943c0809f0f0606ac21c8b4a82170f5401580e31b3e042c1314223931e245c2708966821700ac18e86b707aa230c81e80e31b3e035c06c807b04ba095c1ea88c307060c744eb85b71b3e015408580250466027c04d95790872111c5948ac500720ea426785990d0a0ad40dc959a821702dc07882c481c700ac1ea80170216008c111831f0d96038c37b85b1152a0da612e85911c19038e0158223063e1b2c085807b01b2035c01180170c220f5481e805505e6230c4eb899304ba49cc0e382dd05ae4eb433d8517067e06ac0cc8a5d17ba038a0e3cae704ae027c3c084471fcd038e5fa8beb182e29fc071870d0a9e071a111c02b0216008c11186a90de21bdc3538e0c844700ac18e810b00f60f541dd88c30d6e035c011801704ba095c3018aff00aa035c06c86b71186008c12e82570c061f0c20189d70516033c00b86d9207a166c2c4862d10920b1405b80250112027c117809b158611c41ef84cf0c3a05c41ce889906d219a427682228cd322548cb439d97962e4c5c1834b073a218c9c38668913335345a44895894a123c8c64669a32e1a6ca24866890c7226444a882b10f60e1c83b919318a24332424c0f114211f0e4eb80230c6a2a243c887530d922b0c53b89f127ae218a0d5d08503551ec620e8f8e81871f0c06188d48d83544480e410b80aa4c9c450801700561b641ea903d07760bcc03082630f2a198442486b7063e0a2c719937913ea121454c86f127ca100c08581c39cc230549c3900d21ba1ec48e9410b8cc21e5436081c302151b06a8486c08217042c0c64a99914240f41ea825b04c61e543308e330d6e018416289d724c20a246af8257066a2b140e1c1c30d81288e5e58b9306ae299a360ce6116e627643608bc293eb1e541d48f7d2b9d21263ca86cb063a212416692e70c5619d4a664983909e41fa26fcf7f1bda3d6223dc5b7058a09e498c4413a25637b48c6439da03a3ccc83c907f20ee00d41ce419d833a3e0c0c08f2086c722b454c419d830605f4807417984f254820b2c7470e8228fa061c3630422102c8e1402b80560c8c1ea903d00aa0974131824101ae036403d88df02f2067420984390186095c04f92f3244e0592061c24111be1dcc4349207026e030a209c25d0482237c1318325064611ec9398413016e0ad4012836129ba0fac223447b8482237c7008045145e49c492782568827097412088df04c60c94191841304ae1dcca188869240e1624694813724a6214c2434413998a1e042d882c4833b05e4015825d0482237c131807b01b2035c1928323207a015465982dd05ae172401c851702ce42e40ce8439087a027401281bb059e0fa42b095472a4216620cec2d72b0616c40ce9521001906763cb8e0c82f300ac12e824111be098c03d80d901ae0c94191903d00aa0bcc03084df1306067407e80b7056a00941b0886904ae027c00e8b29197605e20cec98309be00ac12e826300f6036406b832506460f5481e805500c2067412088df05e6011412b878106c211ea0cec1f904ba090446f8263064a0a2c19183bb05e6067443482570f0227d4913822f013e104a4fac24111be00e4a10816729ba27260338446833b0e8c6948137004a00e4429819c9307137c015825d04c6036406b8323207a0bcc16e80390482237c1ea806108f601ec02a816707460672434ceb52a1d06760ce8b2929bd137e015825d0482237c131807b01b2035c192832307aa40f402a8635008a137c12b88bd0b0a1aac3c082c506c202dca6e886900491e0616c80f11cb600e226fc3230056097413180d701b20c9412088df00f6015416e8a230a2e42e2209cb29082511ee72f8a390f0102e62b18256805700ac201805500464c9c450838f064a0a2c19183d5207a0eec179806104b6090432493b901720adc23d94a7131a10e4407843d0a6e137ca1695f50ac1137e51c802325e6260c11184df182a1eec9c38f81258a443a26fc96717922f0c0e584de931b198c31490a291fb0e941f4859888f70f541d483a324a60d8433b848708f6201caed40b98056008c12d86492772100c02a9327071e0c94145832307aa40f41dd82f32b060b1416d827904ea26349288a39203a02e40ca8557139210e497988fd088a095a4e4c6230e4a15f24c6c3a924a6201caa689c908711f6e669853d199d11ee21e847b1a5915662298b908a3b06bcaf8441399761472015c05500464c9c192832307aa40f4179806104b6192401582b708260d8451c8ba90cc616c471993e521461b4c3fe4443a55a5032209c5590056008c12d864900aa228400b832307aa40f4179806104a235d46598443004607641d192530cee0b442438ba51f7e1e4c4fa852708261f6c1748bb88ab30c9401582b70046096c3248055264e0c8c1ea903d05e601840ca855906c228e44c68ba98f02397a4c6c6631c6651f22acc05500464c9c192802b056e096c450801706460f5481e82f300c21564221d3451472397c22387810cc6)) (q (ReplayFast.packedGroup 6 0x15462a8825911664f142a8825911661834011869392521a4c76d478588a62efa349c0d51ec918362a882590c1a26c44f089df0bae22cc8bd460d8aa209643068cd9278a2b82306c55104b2183445993c515c62b343498add074638d2349c1cf0f0a1a4c56d48b38aa24882452c9892421218e0b786b583ae02fc06d42f985f2271417d89b485f30c4c17c45518c1a0eec36c86b517f24b84431830922f63b6c83685f30fc221ec62890c30d6e361c2a88ad2913345ec76d906d0ae64e742864895900e5742431c6b5066108c6118816e8f5f1f0ca664721849e53d22a8cacd15ca154456d46b58d6a0c249e2471593ee1c544f382fd13c91c5618a830317c11ad674b86b70e062fe4970860d1b0e398435a92528e271b2473046f79462007235dd2eb02dd1ad64b483d88c1b18341848ad5136213d476d806b0046509a306c0af0bab18349e2451795d6145c2ea8aea8a2f008c28b468586b63c9a33bc6c91e351836720821904363c322eac45d15e9145e22f892a8a2726e42768b208a0737844d8447b817e4dda1b4c0f506850d8e3ca826286a32af48324341916617548bd428781e20a1a184cb7706122d1a17bd17706220bda19fc46312790cee19f8341045e1eba168d5d104c509769d6927084b70dc454585170bae0662119c41d232906661b18c4106a231ea0c3d34d0d762fd206fc0df01c24502015c02b02f30dbc0b7c19904b502e63908732805740f4015808501b2035c48d816f06460c9405c82b7030e1a8c28382330daa04dc2698361007205e46f94233810a008c12e80d705a1061e04280d901ae246c7c485071b261b5409b84d306c200e46f9867702f3149c24340b982de0c94191802b010a008c12e80d901ae246c05c8507030e0cec16886d5026e134c01c8233088e149c0bc84868677021406c891b1c2a522c0da93a103121d5a168c0451cb22c2479392712731061e0158085064a0114191802304ba035c70a81872b060b1412b82750ac5061e1928323010a008c12e80d71c2a522c0c340b982de0c94191802b010a008c06c80d71cb2229405c833b026e134c01c879705a10cee02a8083007a2294042802304ba035c5848f2704ae4bcc13a82c4817300ac02a8083007a22940b78323064a0214011825d01ae140c26580b90466111c1d6958308f6095a119c8a51cb20214011825d01ae38546d495b10b1a397491240b980aa020c01e88a51cb20214011825d01ae3854ac18e5d0171061e01e82b51a624e847358187175905be01580850046097406b891b1c2a05bc37b8233063e229469082d5067616142c682030d6a095c38c823c867701541db8da9026e144c2234233805602140b786f90dee1bc4011825d01b2035c48d8e1529160c7435482bb0d4e1a841b492eb1a421adc12b8ab11aa208f49a8833b04662b1421e8685075a2d320b7c02b1236225418f80850046097406b8e15291605bc3068055114a361c38987150e2e1c642438287047a4b4c12b8abb076e0b74707889a8c1b05bc015891b112a4edc18f80850046097406c80d71c2a229443180230c1a30f43428b4d088e4bcc0338e5502da3812306c43d08724bcc306889926da15840b08db091333f6c3848e0490c7008c12b92ab03562d6c22e8b6282df225418f86cb0056246c9db80850046097406c80d71c2a218c44c88a51b0e11cc12b87170e320b740b78038914b3ad463848998ac6093c38c8d8690c700ac04280230f8618d4939891b112a4edc12e8da90ca64db4473848710c52256015891b1c2a522c44c8895063a00ac042802312360ad44fd88a5187a1a1456548a58056021470a891b01ae0364011825d063a225415a89fb114a10f421c8c4b0ac20f9c2918aa303721fba452d351227236c40ca858f0b2630f4986823d0e12194c12b489580560214011825d114a2252226cbbb089a2f1a452c31d010a036406b891b1c2a522c02288a5058a06d469893a104ae05842b148a58f224d0c1e7813f016a095c364833515892256015891b1c2a522c44a8899858a00f402a8024912b00ac04280230c6a49cc12e82b51b52111c9b684312a9a218e16987ef93ba2e8a3e1c593120d1e062208c528dd74d541de92148a2f0dc454585d71159070e545851708a21bac0e1897886d315a41b4470d88822d62342c8c10d091bae62489748d3b116c22489648d0b380c8ed84231f0519ee46395708cd318ac13145ab807a062c0c485aa8b6f1b2402287912a9e02d2110c2210bae1fbc45286ea8a2f145c2288a0e8a2f31942768a0a88eb4c34a0643df804618d21cecf1f08163ffa0e1c3571889042e08381051349038e20786648057070c015810b0dee038c1c1c25b26ce098a0e3d3c104c5070e015810b07aa015406b80d900f6070c18f81c7026e494c47680390376059c5a841c781b2035c0858055038e01ec0fc80b711d1071e0e1831f005601ec06c80d70216038c81e80550332071c9e783830dee1bc416e85c9268a00e42238167013a18145a99364838f00ac02a8199279e035c1c181c301b20c7c03d802301c640f40e3825715ce0e9404f87830872537a0e1c0d70046042c015831d0d6e005c0e183a91aa22ac4a06825c838701ec08582bb00aa03640fc801700560c7435b86a10d4e038c81e8ac70516035c01186d907aa0eec6a78199279e095c6908ab10b32) (q (ReplayFast.packedGroup 6 0x25a64b48aec92f3117c49a492d80ce50949794899961a2cc45298b2b06ae4cfa344c68905560a4c7f04689a0120a4489b4097801200e404b80248bcb495458945bb8a921102297caef08a624aa03ac075119d0c062f283008a07025c344430196ca2f8c1808bee8427186c93c85ba81c73db420e916a818f084c06387950a0609cc6e786cb025e1bfc4f986790c86533406385030f2a373c09988f501c5140e29782131d2e140a321c64303c11da62428e288a5f031c00b87690d02031c29787698426195c74b816f04ca09048a78ed322b20f1c3b4468182f2491a321c0170c8619146b04265959a0994569452f8a5e2cf471c452f8f2a005c34f86a52601084e10980c7051609cc3ca86cb0dfe0ae46c58dcf034e09d474b8023035e063444c86570a5d084e0bc821313ce1a0406387950dfe1b1c362880709ce008c74b845b12591a0680b80c70f2a1bfc36386c5100e1a02109c9e7018e1e544c680c70046005c35089e704263a5c31188071332265c27f83ad12f1265e1d2802312f126369f286ef015d25e64cb84531259084e4f39017018e008c3ca88990cae3a5c4c689790dde4f942018213128d263674b89e7202e031c011801705961e5444c865707b21bbc9f28403042638944c6496b84d210da497c96b08a631aa1a5c93f12620d2c4974331866e0cc24f8c92108a629924f3c0c713cb005c9c495d0925b24b449849e18f7a02b24dcc5f10e29247e498891f127d26be6a58fed1a923fea1b9c3731ce525e680b91631eca10744bc47c18a0e02ba31fc5f11e55084e80b8212818f031c283863e8f471e8c3e0499fa4fe0e2a340ce970cae267c3ce86bd0b461a0468a9212933f008c32b821312692636011865704261104498496988b624aa4b3c1b724e9245e1d28936818f031c1ec850111ea223a467c4531525224e4a289530632243a34cd50d072d084e449821301aa3b5434c8eae842739cc7b0802f04263d0a449cedf01aa3da2340c7e70fc220ac43d85e10b7e42fc53a8f42842716fc44940c782f2084c1ec86630cc2005c34084031aba0dd43008ac113e2031c4678e97157d234e7c981f6818f05e41ec86630cc2005c06388cf8c4e1d1492440c7958205e41ec82bf058e159c07685010316044c676816f018e00e2340c2130d023a5c4678e9702f2198c3308df7157d230606a89288d03084c4608680919f18ac56b48c18c562302340c68111833a5c56b4681842618a4311817907b2198c33080170a0226341d48247057e1a0440348939ed229147b0478395661d042c087fc8ed345648a785a1119d0be69318a748427203c1dd88990046005c32b838302de1d943c9876904ae06c40d489670686223c8f382f9171608941098df903191da60b783d9049a1da4a8680230f061f246a9843c8ed31da4011919b03b21e0c4608cd111a51c06449870091a7479c0ec87c911830f6421c92f3146e57d419a909500711fde14c82b11fbd084e01186570a5e1fdc4608213122e17c4461861924fe29d2467d1591da61d6485e48ad915a24e2182c44116210be6769914f22b63d7c3fc90fa85ef0be417b8304915b114c599489989aa02ba426d1671daa087483347f79dc2432410b91868f972f6cab647158b5252b40f9469d9dc60acc7444613862e282a2ecc5d905520a4c74c45d99da20a3c75645d5857e521c16342f985f20c122e9c69d0f950c3600883b68247048c5858aeb061a2c922e5c7150a07140ca2245bd89d62d922a8d14f09f24192259c0cd016d066625984f7033112ce4cf89af14260d245024199915a06621d8c5d917a90d6e5708ae50c262b5a198c60b0e490c46ad883b0848b2f9c8a7420195a62b3c566824515a107b62da947a83872c0c05a4147840205ba091c12318ae0c445f74103820639ca09eca790049040e7b4821d1e6102be2a8863f015e07b40e189b90e062b6c4d886a715ca151c34386d905162b4c22081530776073c57292bb10d6213442a854715c21e2c1ec8385096e12cc07e8103028204f423381471e1a494c6c78add0b7a13020f6c5510c7e02bc3ad85d515c63b6c570846322f6174c2e59391051641b40f683310fc221ec1ad8e3508b236542238ad7085e45f21adc45912d10cc6aac88452185070e2ea80af8aa218fc91087031cc202bc19880171d2e2fe497082632bba0d6c1ec87f707461a9c32f83a90d6e35449358d0b04ea183c15c954d038606f42938a468d2741c49c391668c7f154414587130d261b643ca8bf925c20b340a980230cae3b6c03583bb0baa2262297c8cf11a624a45248ae515a218fc29746938e26175401187130eb61a4a4eecad508be24a24e2c45315b11c4e91087131e35270e4e183151b8926e6a138ad4936b41b49c39162934b50744ef47858f0a254a4b2cd3305dd0ec647a83b1194e2592065c6530195263e4ba8b1c9313262478683bf1de926261e683c123a525e676d90c322f63d948b182170d3125d622d893292d341b48b193c511b1032e065825692cf23d40db92ad12cb1b4c1774213a88e39c410f82131e9924f674b8b3e922f4b0c8b3490789a628e2476c0112b9923a669982ea918f05bc13180bf04ad230e2d085a7230d23068828ebf042e42c2459c0f105111fde38186a10d4e3a4c31a863124e61804219839300be0c1c35b8d2b2b861fda306c7ed2689) (ReplayFast.packedGroup 6 0x249a0a6c02b064a0f6426a82f30776005c14583230592174c13c869901fa0ad40898815140a14042e483a3098609dc35f8403100e05ac649814d152627b468a81f111b21f7c3ff841303d60d2a0a6c14d16762c1a0a6c9d92b562644034814d0f9a206c229928318c91afe35f893715261d5235fc987152624da34cc5d3032a09e62e9832305e6005c13c82b50c3a0f6428086d507521a64314893f100d1a661ec85010986135434c829f12ba2a4c35f427987b224e475c83230a0228141d48279100d24fe1d18d571a5924e62e9832307b2560c138850107463adc49b45d386460f642e989390a020ea467688071ec609e44228ad9058924e600b85d30c5210c41ec893f056a010c49c493f8ba6005c1ec83230c52188c6998a050a0215842e48d57100d174e179853707b2135428083a30882174a49cc50107520eac2618a2c8da71b4c1e2492b93fa282a24bc49722c11cfe49f890d12561cfc49c4aaf955e2b246614c17811e03924b3c6cb12cd304e2468fba981b3034a5b853b1831303e7c4947b1319261e224845b130d2b26557854d15913026093955e945b28b42b0425584aa3422529d579096928867459005043a3ed2072ca75083a03924cbc7e110f615cc4cb8a528fbb1f7416348d5840609ca3d8cd5d11aa086c3d88a209197232c788821b1d4d03ee12b80fb0e79154632f8550980b40147da8fd71d163c7c2d188428c5f20842d18d9a821f46ac8d08f732332043c80045698b46546c2f144b38c3a12cc08b44dfa92218bc37a86ef0ad107ae9c381eb0fbe1ffc76680d509bd300e0209592914b22941524be186da30125aacb55180521e65f088788173135405c4b31a9462cc2075c0eb2bd51e9621187a489b30c6426c4b2f83ce4a12007c77b001d1afe59786be9743078c5d0447f8b1211fa602c7931c5d300e3658dd89803079c63b4bf38aaa411a1a2c29506892fc617f90e28597005c1654ab1956235ca5f7c721079d143e28784631ab52fae32983a714792f9e9b5871727c2158a5f1c2a51e4648425f0c319183d2f7695f8d3497b70f4421b4ac7835e06dc5634ba59782060c0c08f1c8efb2e9424a877884ef0eac26193b1004a09dc088877c97b3269c7af4bcfa762064a1b4c01324690a0e142836905052f067f5915702fe3d7a54ad21922d5259e4b382ec8d33187434c4a9393da2a4c54a8996929b02944a64b838c06520c9ca49c9814a2b5a1e7c3cf016926f64e480ca8e771cec22d845912a126ae00993f88fb7216c33d821d1d191e3eaa68481090e0d8412881ba81eb0a1414180f525ed16f63ed89bc86a316f4158cb8313dd0a961588ba9054a26ac7da42a5854a0a8c7e242b186a21e3c83a82b11f652efe15791888eef1d8c3bb4bbd9222116c63040e5806a03925ddd4eb17730f6402a9326975b419436b914e848b09148324bab9ad20d0a5d4c2a705420aa48044a37946e3c0a344c6892a052c7680d840b1e590a6614c882e86f72c741bd4ba59dce03547b84b219eea03547754b1d87920f2c776415f82be02823ead3fd0fa91de63bc8f7a8103014c0404a31946248fa53bca411639028e051858f2a01205653b88152122167c8464a2d82ce2632279c4f309ea28b251ec025164228f233ec5c50cf92d465a8819496830db40e093ef247d12e603484b894ab393452a4b3b968214f459d4b8389ee2d9258ecb1d08b2482a5bbc11324dd2d8697e824696a70ad4afa423f837e08fa5a8c11b01d6064a5a6ca2f0e961dda5a3cb1914f20b12599c40511d92cc66468b4c9657337c1914af589864d124c5c98b130106360d881a90319262665e811b244e03b417843bd877a26224f3c9e7055e29fe78b820f21e9279e157821d04223af214ccaf514fe0a644f39037042e417a592cca308a23242590c0c51c592a465f88a91069a30ea58eca41241a320a589c76325512c460be8fc095ff0ecc1b54af5905e29fc4fa4aef8eee134a1dec3cb077a0f2477c4ad986da094416e84058316062401c40c3818610742028e6495a311046364ac7814218e2561c6df2b012afe35b8209147d28868e1840b1f0928465108a10957b41dc895829d232d2ac62a2853918b92a8e91382f0953305f47d24a77902a16b42d191e093db27b453b4a7f852a0abc768821d229527b64f68a7e952b087451b49f79d6e28dc4cb821d13ed2a4e7818a77043a294a545c0d51e6529e61bf9306932f52a453c40e7a27644448e480e7238123ae4cb88ea94ff56bc8484a79a39612548f04a77a15242648454a53a40a476424c91f0948f468c8db4a45a0fa4e1c8c84a37ab5a3bcc24a8efa937b304c29d8c06932f4dbc4de84ab132d26f69b789bd23ad1f6e2a2853918111f3e63687db25061f3c8df4a219442127c2509196944346c4255918e94270c8c9298a3891d745d447591dd091a47d2508d1ab236e12948c84a0f856a4182502d475064527ee5958e3106091c16382913093ef27b4ad789f59d5a42b410b904893db12ac249909e93cf3ab414c8e988e0b1c14854829522911dde3b587730eee091a3cdc6010f35267e35b80ca932f12548e34185aa9a0614243421f9cde087c79e461396ca27b418c8bf2862f0c5c634831b0c25240e4cf86189197086410f90a690b7232c42d902109324042414c09b10510f3e305833712060f3a4c6c71b0a69)))) (q (q (ReplayFast.packedGroup 6 0x116422d8aa594da2a76011892081a7008c62a8a1d19422adc3e8878701a52a3e300908e950b008c565414b89ee073c945814a94bb03040118e34947732641b54a0980460cda4ddca09161a26ec1858aec945b23d414448c580463364462891c9387008c4e1891c9417024c68c8d6b2a9636fa4fec28b17c527ee0118a1d18aa0bfc43bc877184927de911916522e612348bc49ef810a02ba4f3c1bb0379276e0168d8c80bb132c02e49d78ab606524e6cba708c6251a03fc05500fd0eb61d6824893970c8c72882888bcb179457c495d88822c5a462c4f72679064e46290548223075c0c981110226138a4aac95512ba2e7a4e3c9c7282628ea4e3d0011ee605fc8d54993802e264c4eb901317fd26fe4b18a60934b18cc30086f6932f115c22e8c0a92c71174536495b902a256c4b188d92076012c74e46ed9bc61bb24c8cb5f16b22d9c66589ca93070894aad4963aab6256c6e888d91d39256e4ad907692bb11645d3477da4e633143be415782ae361442789cc92b74334aac8ee492ab115c4ed493f88a22e045c892a314c924e60118ca109ee287209cc5c12539017602e81388e1b196c521427b803e09ec2b144258a3a109428e81be85b30b643868038926f501c5cc48c588a21d62244c8c524e6122234aca5d0d2a531a493c4c30a01247601189a4898f131c6a7433183820cc405a4917a8fe2e72262c4730abe13149ab44e389c61012388cbb116fe2edc5d98711175d1f662b087d90acd1c3e3878ab492274ddc542842491e348445a240e7a2ca464489d828d01cd0f861f08b2c87ff02741ff88f091973f3c873849b21c111362268ba291934dcc6dc8b66909f15242a38a709007454c8ae8499229d1f3e2da95e08efb005c5d54779a98e2d7c52c933f16b11dc68b28fcd1fe914ae465906e87ff14ac1ff4759972229941a48b808e7f2a4c5d1471fa0e23da48c3832d22dd1c761298d768e1b026c19a8da7050d1bee5528459153909f6922827c823307fc08c46f394c20d4c5c645ab970633121e7c0230b550ec61d883ce8d7f083487043b197124e441d84699909e200c4c1469596f60d3452f45d39e4e095c06595048b574adc598453f8ed61d8458141d583aa4312297cb4b08b2247228dd11d235645148ff90a123d6104e2f88344881f5094979823d0e3e14b21f0c4572ac509f613e859887bb036c05f816e879f2b8c9c88ad4870f16cc45e4337a9be11645cb41d5a14e0834878418783aa061a16dc5ab26b50a6691982db2be909962208962846711045b542238b1a080ca10823d287107de29f82331ef107c61f08954830f074c489414d82f23832097c14d025e1be40f5412f80560534097879103e2510c1ec84fb0de607dc0c3826283ef098c33486270afa198467787190e2e19b48b8882f13ee4b620c3c0170c56189c2be8917254104be01581f1288605341ec84d509f61bec097818704c6198453c82f301fa05bc207861104ca1cfc0fb877d148d07de13280fd0a6e0c140fb87790d2a2c6c4e393111685061e0f8812f029a0f6437d86f309f613541dd944304c6198453c857d02de021c18f8815030e2a4c1e78223105e0a6496c833723bd088e131865702de4d14955824b087e1c145478b8b157a101c90b8387104a20e4232877901aa478a0c3c08702e203f440a82f30a6e2b644179467030e1c3414c8b8b13ce0cdc74f8c17209d061e96c923315a104be0f8814d07b21beca2186f309f6135430882f3025e099439f826302de15f4132818704460b4c58c917103561494223852e844706549a041878a6e23241828e8d01aa4c72097c31f2886098c0b7857d0cc2088c18f944307ba20bc0c389f706fe2c64242812f05e1061e0ca818687bb510c30692ab03560f3c549837f0a4a12021e7cc1113de256c6048bf484470bcc29b88c90fb6088c179851b03560b5c41792d9066e114c22080cb18c907de57b89b329fa2bca0f8c263029a00ac1ec84fb0df60eec0fb83cf063a1adc14586d9002e195c315862707ba2934acc8771254229e41d2841303e236aa209c9f710810f76313862b029a0c7435b83d90de6005c1ee81790cc2245c09443dd8c563adc0bc857d0e2e065455543cf84c6053418e802b07b213ec37d83bb03ee1bcc26a828b0db20bcc32b817902de19841ee83cf01fa29e40f8840f937e0c144fd88ad26da1f3a0f8c81513da28dc016899703e10f3e330816f02f20b145a383cf05a6267c45643dd829a00ac1ec83bb09f61bec18e86b703ee19840bc8d1b02de1bcc1ee8a79152621041d2899f088e4bcc72a871d112a26f21eec66102de05e401582c5168e0f3c54983dc83ef07dc3a282630c42189c6be816e83ef0c7437d86f304c614dc35b84d50056184417980170cae2054207817902de19842be83050482232420986990ac248cc0fb441390b63f2c3ac8e8c881f135401582f302f219842be88c90d6e05bc0bc8017105e103c2098431088e174c34ccdf90312062c0048b768ba714dc2b09233088215644a14413a92a22dc2b392ad031640fa207c6b702f20b1497d83cf07bb267c420414d84c619840a641338ee60d841788133081d05363318179029a1e0c0a681790cc63cd21a5c44107b909e60bc8b6084ef05e4123414d829a07ae01583d8829b05343c9866102f21884313801716c214020b5cab908a6) (q (ReplayFast.packedGroup 6 0x2b0469294950bfa51f42f1c5b10a1a15aa2e6c97108b631fa286c5ff19f90bee00f8013045e1cf2039d05105f601cc76142fb85f640f4886407380e642d428682fb221a178c1e89113108a1adc18392ab017e43dc03990b50fda1734030850d05f6443401182070726388c59f94b9063a3f6414d8b448bc701cc6f990b48b9b087488a450d85f64434286903d1d85143617d910d00e642d403080af071b0f446f942fba22a0e347618f4f0b5e0bec53a882d0fd21074067821d0a1a374403b828b000e35640b880ff010e3f621c6c38d005643fa1c6cf4f0b5e0bec53a882d0fd2445406b80d91b8e086c2e6890b1fb20a2c1c642fb877e4452039c073222a084481e910d1e9e0efc1ae40739d864454107802d0096033c2df85a3079a5564039828b0f5a1ed440088811a2e178c16486d905f60c8487f46c382fa0682189c5b11c7e50c469086c28457418c11590bb22960c4c76883cd00963d743fbc0d5065d0c4e3fb914b06260efcae5913c8627418c41d8f5d20c6452c11590bb042216fc2d183130bc222043f48819104121862d9842f0c650d7620e84f88627452c32d914d005644a48318861045642ec10885bf0b46253489e8a75104a21ec976835d062525368a5865b229a23362d9943c90c300ac894822b2176452c2df90630422168c4108d8f0fce1b94415914714ea44f42d9943e907700cc7ae4819805648423fbd14b107644f43fb803f00823b441e68818907708ac85d906310763b442b48f5c9077418c8a5822b217608442df83bf0b463d7420e8a7511b2209443d802b25da44a4372831386260bec8a383d5107627e23fbd14b0fee0f3481e8ed09077396417547f78fee40f440cd063019e08ac85d914b0b463b440d595588fef033c831914b0b4608ac85d88191da21fdc016914714860f4432d94af2299206611590bb229616fc83182110b460154a1e83d30b0a16cc7c883b5229a100c21f865b0bc220ec23247f7819e08ac85d914b0b7e418c10885a31da200b402580732ab21eb43da828b100222049f885e306ba0b2436c8321225115a620e80d51d0908ae115914a85f30be4671422b8456418c2b48ed1043a0afc9088acc84573d7483185691da2087401685a3108a092c87c82530482379c40c8d650fbe1f9c3f092370f7a21ec3fb822b229a15dc1e685e10cae233435b82df08e644dc8a48183014e033c131456980a6418c2d18845049643e4120802b2252086c4308083077615a41458f5d103235943ef87e1246e21ec11585772616178a2b4c053108a092c87c802b20c644a410d886101060eec2d182411eba20646b287df0fce48dc415822b0aee15a4372914714ea0f5c89e4861a252418c01e8fe905862182490cce3246e220c3d248cda0c600cc31a840301aa36ca45fc6cb15411fde120824b0fed2066048808f103244fa44ad26b0a09206639c90f88fef338c87c470d81aa1c32383c3d3025d0d6606b870686af1fdc1ac835715d11fde5258355149d1f4e5ad845f12811dee01a8f2c8e9f280400f822c832f02d42b593b5032d1a2634487f7187e3fea30fd58d16c918564ec874f0c2a187a3a7cb6506322fd2395cfb320ce126c835471b83ae01ec03c81f88dc74c5c26946b9864a49dc191466588be25ea303c04b041e276a186c2591932545211ec399073616141864237847a08dc2c6860706de04a22fccb3d0e9d175e3b9877b2b3222fcaa244698f2a11a22e7c94d175d0756862904303a914ce2fc86e50dc642b2242c48511d513061928b8f063d010e0898042897b06544e381a0894f12f42538c12897b421c2488fb68973196c1df890288cf45448a991570e56453a0acc15926710c3e324943083a7008c04241a188ce29b422c8a6303a6068449041d388ce118c53641a1897a29842338a6d09720c3c2288a6503a603040d09410897b258c233c023061e119c55a89f114c61c6c0e944b9897224841878ab508c6298c9dc8a6c8973119c25c8a6689770c541b344b9804629b41878ab508a2298c53281d3018214e40d08a6a88d31bfc33286c50d8e201a187c30f08d229b2187c45d14c20c3c22883a314c90c3ead48a690c8e29b43c5899d061e29bc52485d70636173a187ca6709da073c3b2846708d229b4231845112422994327864b061e011453892bb10d60e8c42a8a6924aa2d5452d430f89da11a4536846312421144532878b156a298c233876d119a296404384b92b6e0c3c29b853914d60f9c69e853307462c643e983d51d0d0c3e524830f09da073c2b8886b07461f345348127103112e65248a59061e378c538884f29fa2ada234c0230c8e27c2233ca61137e117c54e41d3956a298c0e983e714d6119c25c8a6d0f160e8c4ce8a69039e13842b884bb08d2299a233cab514c610b421783d114ce26742768f9d23fe0f4c78591fd01aa196c55241d3956a298c00e892103a6117c2318a6114da0e941d184b914d20f4453393b909ae29c4373886b10aa495452d899d024e497426084bd14de1ae42338795112a0c1c5a044b98046248422f8ab5133a008c4f88a6114c612e401189f114c2292426a802312420e8c53481272abe297a25cc4b9156f0e8c53444b99492191c0118921119a0e9425c8a6f112a57442c9812f13311c6e29b8647119a2adc1f3843727be0e941c8871a956f29ac29c8a66956b) (ReplayFast.packedGroup 6 0x8632d9070800309cc8f380a1022e036406b807900f6033c1dd807300420004044809100ca230c1c5882d0f7e02b4046807b00f2035c06c82730142079401280f1016e05c415e811b0f664c1408c920e8237479c9798439068e4542046c0d901ae01cc0f280210112009404880f1037602dc8f380010016230c1c5882724fa208c41e80cf0236023483890730e5641ac23c8e81087e11da046c0cf11860e2c41687bf015a209c93e882510f61fa49099387291a186c48185770119046e8b790c11f1a41a2078cdaf1be102360118b790bba38743484065822e028403d83bb00f2035c06c827300e607940108089004a00048f391692246459c85f8093016e06ec7f691610ce2419c817829b1b9a01941ea89b507fa1f9a010d1e70046033c12d916922ce42fc136859d0b7e023405587b90f7e21ec41c888b0bba11940bb84790c361b6421f915f0bd21c9c50488c5013e008449b8156811b024c0f291e700623fb405b813d176901ce8f380cf00e6096c8b4912321fa459c3d28883246e517c8a740738046033c000808901220234045808f1b7e44148588dbd00e643f488385a10b7e0e2c096865b0972209474085e90bda17ac00b887b039210fc78980250bba00e49f68787024218e461b92ce8143045c13980d901ae01e403d80cf0776079c81e80a10236090c11c8089004a03c468c808f1b7d08e68f3823904da096c7b4865b1ed509b68b4865b22cd096e46193dc8473479c5fb81f91ed23d0c7b082219f1a3cc20fcd3dd205e088208dc27301420f540fc903d0872479c513811a83f340f4050843902a30e8c504411ba3ce3d948bd917d22da458c2d085ef006a12e2050c11b03ce045c06c80d700f201ec0bc80f1004a05443d980a1045e05ba0a8c1e701ae03640788025207a008c12d86030a0608e4223824f09a20a042398437291e26a4136411b823640f40f3811704e6036406b807900f6033c12181f901e2009404e802302a20d0c12d4281a4e61f0c136ca2d0771096e0788023118e21a447a88b305021624406411ba07a079c08b827301b2035c03c807b0046100c9958d5d0486096c2c48635118e046c022828684b7008c948424383ce36bc04f84ee8443459c833953921f90196019821100c9082e0118ae083ff196c9e541f991f2282a0a8c76d118d045e01193ad022e01e406c943b04e6035c03d80cf0d6e05440fc840303fe0f5c910915522023d948bd917d20da023c01995570be20344484834f274d07fe21c820b24d628e40ff93448417078c07882e3115600920ffc1e307d60fa41ea85c9048604742cc41f984e6054408b81f500c2008c81e91e714122b5c5da8bb72a820e8c9e3822082a31adc08b827300f201ec1dd903d004603640b7820304825614a1d81e301ae033c0fc8635080605440ff8bcf174210c40af41ff83fe046410587b324d1082e12d869283f3078c06781f9253e0dd40a8811b238a189431681650b3254644fe94c683f3078c29b874d08e61b5470082e705ca00e415f921102ce1e6c6eb41519ebe43ec28a914e82371ecc97b4117a876036406b807900f6045c2c7820b04da0d2435083f0822f0d24011807901b209ccac2807b023605bc9d682fb2876078c06b81172b2642e415e80f1004a1f640fc86cb04ea05440b3809d2a9a1ba4174856b1cc212f2174c76125c22c0c7d184d5086a479c174846683f303c442482890ec20ce43378ac4822f0d2401193ad02de50ec06c80d700f201ec0fc80b7022e2cf415f83f1152d045ea1d80b7022e1ada1a4c07901b2561408d82fb2876036406b807b08561c6c08c899085f750ec3c887ad15fa13543b58b3d0e321d0c6ed929f0ef1046e03c80d92b0a50ec13980d700f6008c145816f0496046c215871b054a0bec3c883490f5a2bf407a83d70dde2c0c38c874312c2479c21e91c485f70a2c13982fa823701ec03c80d701b209ccac2828b2876078c2c785930b12082c55d826d02360bee38d81ff0dda3faa167cdbb043629ca160c72d08b23342139c75b05e6036406b80790046005c0bc82730f220d2433785cb1bb6011436282cf0582231c0788701051109ce03d807901ae036400b827305f616dc0bc82f307ea009405b80f105790fd6139816f07ea027c22389c28b6f005c17985cb0d9626240fc81190c750fd617d801702de0bcc06b8023118e503432885e71aa20c2217dc153002e05bc0bc82f301b2035c03c807b04da080c01282fb07ea16dc37443f580f6005c03c80d901ae0bcc1368025061235441fa83b885f70bcc184807b00f2036406b826d05f509ce00b82f301b2035c03c807b02a609cc1368024859f0bcc3c8834915fa331c2e54273803e005c139816f02f20bcc06c807902a6080c1ea8703061235441fa83b9059e16de09b885317f9138e011931b07ed0bee0bc83f084e7005c03d807905e6036406b815304da09cc57388f5069205bc03c802307760f5481e88690e06231c17d809f13e60df414580b10e360dc436043f79cae2c5a1a4c6cb07aa34fa160c17901b2035c03c807b0046011435385b7118e0d2401280b705810fc615f82c72b260b8c271929e822f005c01282b90d52362c4b386a111aa045c2cc929f07e20fdc2ae48198e9a15d21a4cd1d0a050d1e5488349150e0d1c53e434986920d4c5f447ada5c22fe457e473d8e9a))) (q (ReplayFast.packedGroup 6 0x4d6000802b132902f605e81d70c0618d49399403017e075c06d84310002111c6d440bd83ae02f4301934901b502f600089ab0c0613fc22681d7003202f409a823e889b0004041444b998a1d043a3844b0b02047a225d46b156619e41278b82886b10d42d88cc50e8e1d04a358ab3016a171408f4435849e05ba1f8caf113650d9e4dd8cd11b16139a188c5b300e61bda0e1c001029f008c0a788ba837b17f432a414f804604c622e8b9a82430c441f8836707ee000406c8179038606bc0988e15291606d40908023166210e421e813113f6132c38181bd0e1e1132090c3f102f2070c09080d706220d9c0008023143a018462a816f039a10d44fd84d52aba053a21ac0012916008c381826b0b6249cc3e18599023e11d20e1c36707ee0fc4011800116620d6436480010046385402a83b5185e163438492730f22070c550431180020c421b3c00106220d9a1fec0010a0d0d9e00080610046328450e8c55111e1e1c0e6836710361f3443b81251932053a1fbc001266616146d440d39272034a1e1c3c316490fc60008fda8787112c22e8ccc875b0684427854f17950d7e2d9931e867f3ff410bc3bf2009072e35f908c8147193c00e83a5010901ee81981cb00f640d47e280a3202a3cb42bd8429270e087410d82111d2a3fec7e98217283e0b5c0d54217814640540e5821700f640d42d38f2d08520e2c41192370759072e0e5902b014640541e19032839701ec81a81cb203617bc05190150836085c2d384b92065085e051877b2029072e819807b206a028c80a841b0b4e0ff410b8e95110e209c93e84d50cb6072c7e98739250e3f7210bc0a3202a0fc41ea833e8397012c01785a70e5e0f1c10b85bf104618f46e8868d06be200432c81cb25ae345a1edc3c70b4210d203dc0a3202a0fc41ed807b067d0f6e7e28e9520660fdc796434f9b2e229c03c40a3814640f474a40a388f240d41f880a300e6406a051d0331f8a17cc3f387bd069e3cb41ed80a287ef0fdc1a744799e5a40cc7e28477843a11962f987e110f60f341fa44359ba2001c3cf442ba74a4a1a1f8c42b07e23a5401188c11e5910ae81983f11d2a08747e243f1804601ec042433f87fa3f14819842b080633a441687bf086a033c79680791fba112481a83f12036027c432833f1fa5112632d8ba6886b0ff44e6442b87fa3cb420bc41d173d0ff61df903287ef1724819805f07ee0eec1e683bf1d2a3ef480a43f787ee086c10e8ffb00563a521fbc5a31aca1f9c3de882b14ea4054051842f07ed028e80d8b1d0146204c06a8e9487ef16cc0f1850d0c0201cc3318abe87eb168c32d84232486340a1f8c3db01463f4c7e29033067f084403d8ad4814737cc03dc07b07a6405203dc3d51f8a40cc1c2800100f640d40978ffb014622043f482a51215028e7e29033070a000403d9035025e3fec10d870320561b941dd833f0ae501ee7e290330146086c03d8ffa81470eec7e2857b1e5901ee00083bb1f8a40cc450900907e20044796857b085201ec108938704563f4c14580a287e300041dd8fc52066106c03e84f900a608447e943cb88522e7a1d6c24b0482338c7ee434f879a3f4c02587f71e590d2606a83cb0f510d1e32381da867716fc3174339802e0eb217dc0d525dd0bae140850485d3252422f8b9e85c71c2c29e8c6e850349ac60088f484e706540d040599e4e032c02c85d284db4d14175425b84b62a548c2425b84b645cc24c916484b7486424a9160848700f4121805500f9091e131816f0c92095a121c03d0002236a11cc1790369088610b87eb1a2d04ae01a812a83f3129c60a4167841a086c465413d8f92116c224894a825b105c947809128c9046e814902e822f008c1fb40f19dc60a7476440e38b660f6205bc023134902867dc88c681272bcc4d9861f15d100060158000811b2ddc85c408982ce121a000d03d014209cc1dd80010f3a449c838916722b201ee14a938680f300cc6d9400181e20004050811704e6036406b807b00460eec03c8f5511e63cc47b083d500763d9408d8f6d0112023446c40898b62399c40c8d5c80f303c400080a104e6008c1dd807908061af420e8d5d06ea00cc89180930c0213c408d80e280f30004050827300f201ec06783bb0112419c1ea80350b420e2c836882d0f7e02dc084cdb3209502de01181e5016e16c466288bd17061d343a0843706764bca05bd06720ae41d4299866b094a484495e408981e2028413980cf077600cc1089539011213e4891408981e2084400080a104e6036406b807900f60eec044809319d223644128295053a21ec0bc8c510db204241ea917e81270f548b1408981e2084400080a104e6008c1dd84d5016e024c87e81e50c06046c8b585b1198a2e0c04487410e8e43cc127824682370a7456140b781e208442df8001014209cc06c80d700f201ec1dd80b711b217dc145829505361b640bc810908563fea084c28b00462a9c94f810912c103c600080a1022e09cc01180cf07762a0c7a190c7207242dc1ea903d218642fc056841d03ca180c05b90cb0b6233142d580890e821d1c1278247147102de335829d0dbe12946b740ada07242c404790c70b4607e420e90be811b3464145829b08563c72044cbf9034901ce3008860800340f408b82730776479c0008f691ed63d0c7b0865b044101962f887f1250d) (q (ReplayFast.packedGroup 6 0x107ea15953a8827120c00f95de8813196c06a84e887b70c9c979418187b606040be8fa687b73de40bf91b487430e840c0817f1eed0e8654c91b2872b1ccc40b80b9095a480217dc8970952128c8db42af800201f214dc3bb010907ee78f900505f63f220dac0672bea4bca0b9c3c1110d05060c68424821b008c45d40eb81d606d201bc4231e7a0f6c201841f1f4a00dc7cb80e1900a0e8400980150a5100de1578f290b520f6c20180e102e63eac2da95ed24560eec00a803f1cfe57dc7cf8491028611d47b486071e9a00dc145829b113e3d6a01bce7f006e04342d481f2821b03843ef87e7107a1f14086814302823e7c7b486f9188e3ddc7ad841329a607ec7a94173855e3ca401b841f1f4a16a420182b30812127428483950fce1f943e2888d24ae05ccaba42af883e3e941ed840326ba3e449b18fab055e20147cb85a91eee1cc41e883d31f3e39fc21a944b2595104e2d48412866f0cdc011813c855f0abc7bb4475854e0864a284435891e55d2207c40f0ace157c28387911b39103e2b387490e86211c05a4409a9de57fa1edc4230811064e2c981928767073425d41598a8205621c4c6cf2a390dbe00083d886db000458440d38a8e034a02bc0571f0d095602b825486af000471140bb800202ea1a0c60326910236011808c866b0644470400f8b82003a186c36f0b210b8e1b6878e84bb078c55f41e58b4e240a04bc1e5012d08be2da86b28327165c23f41658f261e0a09ac5b102c904564be903d0879044e3a69002821f00cc38a40d3839e13b4373409383422724494408d811a10d406981350e06044c662800128d6024c70a891b01b2158c97c810f022a09641528340826b00ac0694113811a034c21a811300560004381830c8227034c000860308f651ac21a813503ae500c01582c7022610140288082826b034c21a810f800251ac0158e151236036416381150ac5034e301847b0126100c0468435019e034c145810f0b6618b41ec83bd1c4605749d6882f12b5043e06986030126023421a81e5198a203409a8993021e1d143a58a3f0645043e6628435162608bc04d94330126331421a8b13045e027c5f3808d132604d404d86b901a6203400e801f051618740c28a130326043a117c08d086a33140498993026a034c2b1825d064504d604680ae81a7034c046831f015d034e04981e501a618b4700952502de51ac30181e5049e092c4b282f1064a1e446c387190ac6007c1c440d3812602343018cc501c616cc1de93491c460574069843102de092c223882f1645034e1de843704d2092c4178ad48127024c015808d086a024c381800100c208bc09a8161066a05b40b793ad057e26f4069422f800238542b14135811a10d40498703117a51ac00081e501b2385448d81b5058e0c32049c08d015e3a1c04688bd0b660ef4071946b086a05bc127809325e60074598409385e618d438c86b90f222a2426086c9260a293415a92510a6e0ecc3c0408d811a141c049808d045e14041d182068127024c0468506812704d4316808d045e05bc125824f086a180c0f282e32106024c3bb850081270dbc2398357057e484447883a301250d5e31693d30a0257e447a888f0ba20f4412d42e3800218b430181e5064654947b190830b31023609a84350c060794171808d0c5a2942046c2e3026a1e44117808d09aa10d4ad98b3d117e54241ab8a4d0a6e25743c58571088221ac42a85e486af139c195c45916010b8e117813502de093c1b78d1b0e321d1497982e3003a081a171c56300264bcc92783d1297d08be0b7808d05c6093c12592f3003a064c117882e85c705bc1b7824f049604d4117871905c6346c74b42e382de04d41178e870d72092c74b427b826e0c8a117c00102de38542b1891b01b200ac09a824b049e02fc1b7808d086a0454163822f260a09ec405883284f722fc683422f886a00040b78e150ac604d438c824b049e05b400081c3003a26f42188a4d0a0d04560f2822f022904d60b7824b06de023421a81e5026a00040158e1501b2246c2b1827b0c76046411782c684f705bc09a80011236036470a87c30c6a093c1b7808d09aa10d4308827b14aa0d5a13dc5630056079408c832b045f0afc19a81b4826b04d4046816f2a121f0c31a824b049e0dbc26a84350c2208bc13d8eb705c60cae08c832b06e10d5ea8482e3a636045c58d82e326da2c5213dc08d14aa02340b78cc50b6604d431a924f045e1f0c125824f06de10d474b882f04f60462117c357026a02340b78cc50b661f0c31a824b249e08bc52a8087262e2d4c74b422f826a18d466285b302de493c1178357011a103ca084357826a18d42018cc50b6605bc1258241019e0d5c7d290a723b243c42b48f1086af3adc23a83571e960f6c86f44759d6e3bdc753844d877e13e21abc3cd009636d4394883f1f0504d631a8cc50b6605bc12780bf011a10d429b843111ce04d42b0824b09aa0d5c9c095f509862c621abc193105e138a195c2c704f70b1413d8275139504d621880011c2a158c06c80011c2a00ac09a902509fe4e843b0816d270238ec1638c1c847f0d5c58d8af706a6295a05ecba517823d9c0be8ff4811b180c0f281d7017a51ac11f832b04764e549bb8db10072004c00c92f926fe4bd465e869704ea1334046423f847e075c3019402847f10d405e874b0d6a) (ReplayFast.packedGroup 6 0x1b2c4db803f059e285462f845d062a28aa2f2c72d08ba281a0c2c863000206145038023084b1174396418f8482178a0c2c18510c60bcc00085dd0d9626dc01e818f084a06522f1c2d30759109617980010d9626dc008958511ce070a0c7c0010d9626dc01e8dcf031e04842188424830b218c17980010bba1b2c4db803d1f5200fc21c830900021b2c4db803d0022246c0eb8d8b26a2178cac282c7030a1eac2f28dc30961179600086848bc714746e745dd90c600042ee845d15f517760118c2100460c5417e89fe8ba73b842118e7285f70bec03745d183ae00041ee43b3804a11f445143ad97262d3c2e88adb00462f1c3c689d90766206c42a87cd062a02fc2e98357075a110473083a32b39174e4ec80232b3a0e8c5e185d32b1a2f222e9c0bf13b20e8c7308bc3237e49545b983571b164e322e8c0230fdd13066b084c087f302d438b83f88ab315644a243d787ae32da0e5c5d111e5046e817811b039517462e8820d04363d322e8cf3d042a3cba167c2cf23cd173e79e8b1120fd103e1ea808482f305e420745b782f24aca1a3c179068d16ae0bc90b8867305e419c419782f2065a1acc17906b1165e0bc873c8b2305e42f1458d82f21eb22c4c1790e9d05060bc8140822305e408842d982f20b622c0c17913cd13160bc84c4898f05e4263433182f20cc22bec1790e390b6e0bc82da896705e4259457182f22fba2b5c17914f1158e0bc8b328a9f05e45a6440582f210120b2c17902c9025e0bc8096845f05e4117428782f20a1a2a0c179140114fe0bc853e8a7b05e4544453382f21812294c179145d0fe60bc83f88a2b05e457e450f82f22e52124c179049106960bc81a48a0705e485144f382f22452278c1791bed13be0bc8d7489d305e454044df82f235ea268c1791a4113360bc8d1a80b705e402d44c182f22aea25ec17918f904ee0bc813a801b05e400644bb82f22fca004c179001112e60bc8580896b05e42be44b182f215aa116c179045911ce0bc847288e305e4238437f82f20dfa16ac17905a9076e0bc81da838305e40e041bb82f206ea0d6c179035904a60bc8128816b05e405a403982f200e2255c253120912a621e813c894f05e46bc44a58cda0972251c2b9245105ee256817a89431be43ab4499840605ba026c1a1009a245a225d21f19bd11263b58d66873b071492d438782f206c4126891286f305e478d85e30969042e35186ab0b3103fe0b880ff144a042c4f540ff81fe0404603434189e63212133c1790986099a189c179062509a647e8a3081370a5494a406fa00a01bc5108e8b1f6a026c80384651e3d01be10b8ffd00de572a10bc09b200e401478f8109104e49f43d28fd7104a21ec41687e90cb60efc20d82691d16085c02985a71f6a15ec9b086190c36086c145824b0aee1c9c7f5929b283e17742c2858f05ae1b6435781aa85f3169c17c42179f92026c8038fb5042e401419fc41b067d09a61348fb4867f196c7c64269a00a0f1c0308a210136401c2bd8f1e83f70184057417b895601ea037c06f0002026c80390051442196c105406f8136401c0bd8e8b00de196c802406f8046277c5d3806f15c105ee81e900500460cfc04d8449200d044e4e6845d12a1026e04d8e8b02f600fc08984031a2505ee7fe849902273ed408983bb02f607ec27c8ffc83f7026c74583d3022505ee04d8e8b022600047da9005043608447f58fc90946014c03ec03f00f9044e04d8e8b1f6a3c7c01990050b46044c1088fc900a6020c009803f10ca3ff419f8fd7071620b43df95bf00f1044e0898f1f1f6a4014067808d2a723f5a089c09b010a3a2a04dcf1f1f6a12942d99005043a168c03083cd01aa026c6028421073a05ec801860100e60d7c7e486630e8a097204dc09b00f640141e684a50052044c201839d070e09a432b824b03f5044e0468341013601ec06a9005094a16cc10e811306f222f466284332b32400c91f896f0a1e0f44250900086f340141e680290cae57740fd4113811a10bc49a409b81aa40141e684a50b6608742d1802900c2044c04d8c04822710841ce811306bd026e0bc900501363f2452186570895026e301801710ca172444e809b0b3235a41bc44a5a00a08740308ffd0ad210747e495dd1809128e2518fb51ffa0eec097808d1fae033c674882d0f7e01e478f44a39ffa126620e8f1e892b000438344919e3e3ccc1538f5e890f1bcc5ad42a385420a341518fb089070004a92447f8b9e068223dc53317ca41b2110c5bf0441104e4cd810713650f2e0bc874d09bd07fe43c892b1469038621680e081d716bc01a92130af610a43f1927d01d63c020eac5a127f504262d0890081d710a42309286815b033c81788f3006a107407583bf08f620b43df81d5011a02b4108810883ab0efc01a80cf291a07fc740843f024103ae81788f3083a23e4000891b1c2a522c06b80d9019e0f2c04681d5087a10e4209803d01d5104e838902f11f211e4736918908fe279c7ca89c0879741c45b4902f083a00d4882808f1b664f743df9031105a33243b3847909623e548c484c3294d075681788f30002033ca4683cb20e240bc479841d2062332423c847f13821c7c6738f950826075223fc47920e20ab431d447b99d20e2c2d0907088f32cd47e3447580a634c40009326886b1e549b344138986104a212ceb50039))))) (q (q (q (ReplayFast.packedGroup 6 0x3f540f18fb31e3a02041dd807905ce100c31189990dde3e8c03e83ae81033ecc1bc8fd51e3a12ac12980231fee02047f683bf05da04245cf8387105a1fa409542e783ea23942d880792772140a03ec28b270e3fb203cc5b103c601e430095d9036618dc1d283f880f3008c0298fef081601e403e425380a6094c78e853f0b623fdc0fa81e3071e239426f8a3f0c023fbc1fd885105ce10547fa43fb801a2f7a1c7c74717bd094e29f85b100a614543a383630c6218043f681c280f301e43fa858310dd04ae2d7808f0a163a2400b8601007607cc1458431025616c40d9838f04a60f3e1d7853f0c620ece3a380b4875f18ac09d438f80a62414a0f929b026a394a1c3cf1d007616bc1c28fef086e1d3403c87e703e60a2c09d40798b5e1ef4415883700f229d42278d96865711e4195436786f23f541b38f1c86f302341c7886486cf3ecc7fb85a306ce04aa03ec07d1fd904ae7fa808f207a3fb44d7812b1fd50d9e7d990d71fda0efc1a2c2a5270d0b2e165807a865723347f68fb305da11347fb42ed883a3c72165c687054a0b1c34384d51fee1c0ca2c42c1810e01ea141c28317521a72141ce9b19723a0a135c26b0506268a086c13102190ae621785b300e6143425a423581aa16a46b287a90fce001c2b24169809a04640b48e630b3208d49cd426da4d60ee42e2826c828327444f188ef139d047e179811f01ce05041658147917e172a093c127097d050608f82f301ce22fc0a0836704c606141954141828218b4312811f01ce0bcc00b8a508283156c08f80e70f220bcc2fc411f85e6223c16082590ab6005ca96811f028e4ec4a19921f032a38f417681410572098c4038e4685830b04194ccd108b6224a187c6610fe5047e9d4811f16250b0601182c086031d0c3a480b4828f004400c81470c810b3e32487932a761b4c5f0428d851a0b3a17ac3d1015d0bbea4a859085b314942c442d1800202ba167c6470f2a574c1d3816f088e0e943008379102226643b586cb06be0f542f2428d8046574c097816f088e0e94408835e850f110450642858c9a194412088df0bce35842d8830e8507040408389e884d704040828a7a84c346940be8f9683a34d1402f83b280a34d74020867909460ae42ad81d0809f013c0288562849f2c2c289931a84872bac5938355161508de00b8a3c846304649fe822484030c0422f895683cf10a420841c78f22039c86d4197856e0b642ed40f5856e0c9415b86790d4a1bc43c881e701ea0b5c0b78161017e0b3412b87192a0e08da07ac28501ea007c2b8415f82b64a6a0a0c49905dd04a609480e70e821d1c08f80b502821d340ca85b1101a0c9412187c082531d0408f84b5025105063a6921b0e82047c25a83570253097c3a08747023e02d425a865317b9047e08f81410e9a04a490d8773151e48fc4c54141802e19cc3a08426825319cc00b8741084e1d340eb819525ea02340af8141023e16c40738a8f0c6604a40cb83ab00aa0f3a0cbd35d151e1d34280840d0e21062e463817b02dd057e33980170e9a2a3445795d90da24ebc0ca414181ce005c0a085b10c4a1ddc51c4141823e19cc00b85b10e9a039c45e85c52bb216640948a39075e0eac9744129a436057c0ca80170f124ed208fc77302c9039e35281290e82005c07386212af212d2073c129002e1d043a6869f0d4a1a9c3c8872702e2050426880b5032e0b3413586c72af2404c08f95d90bd24eac1418a8d26d208c40c581c70402039a118d4eb03290806513838523164b644fb848d2286445c146832916ad071e2de8ab1170a119c17a81c7093e122c8c641c7985614ec61a418b831616f45c291a1231e46642a9912e831746ac8e890a123fa47ac8a2911d0b420d120a0c129002e1d3434f86a50d4e0584adb825f03ae505c4eb943316a205040b180411a59062600b933082c3090446f92ea8283004c59c413f849e52ca094c69f0d4a1a9c3c8801702521c649d5813f0df21bbc0cb864325d61c8412f8cbd03ae050209fc12926fe1a9c9d58719027e490465e87211b0d04fe094869f02c21c6400b86a51b6204fc26892eb2662098209fc1292756005c3528d3f046255e2094c1290d4a1a7c00b81c68253062c09487910d4e1a7c0c4851d032a1d0c4eb818d03ae0a1c11380af000257b4167813f015a08020c5c7910d4e1a9434f8189032a1d0c00b86bb032d06260c487912532062caa2921b070e10f43e7835705a10e1e3538cbd0f22150491f83368317005c0c487910ab61d0c05a95b7066d06261be87912532005c35286a70ed61dcc364957927521b2c2ad81890316515c65e8471036e0e1c30783fb1b12030439d446388c62b82111c31f0406231a094c16f0de2005c34f86a50d4e1e4497580b502521d0c0ca921b06fa32f411b82230d6e095a20ccb2f0831044e089845f13990e56468862b12dd05ee2be8322817302e4399839502f6409a2fbc4d50e0632622e6c5cd08ae19922f6cb3d0a29043608683648bd7285c8968c9a8bcb137c06345dd87a24e4a213c5b10e8e189425c8598862b1d34258923885cf1d3431a412b8306109c09542e185ce0b8406342cf8b96089c12c423985e6334496e84e6830b218c0008e151236005c0eb82f3030a0b3c65b83150f62180490e82391b610c5601183670c690b3e0c285dd10c6000401182f30bca) (q (ReplayFast.packedGroup 6 0xc1c0b7814b048e37e409d93e90649051e024812f07a216cc1af8cc50f8649cc3189307060e110c12f4141809253ac09740498002023401183bb0c220f7c0a384370f8649cc6fa836f2bb21354a2785d102de090440a8e870046033c17983ad010e28dc54989ed05160ad43d08a55067a01242a1814126b206820a3c0170002008c3bf83df072616cc743808d05e61f0c93994310c6238fc46385d109124c5c5078307010e23b426a84cd028e055a129c0d106ee4422052c0a5034108f682a845d16f9054e315826302471d2c3a680b3132a1d3438181230c0202cc31285930b0e005c37b92e8824702cc0de81530b0a18b411e85290246115c630423d911e1b546c980ae82a706f400b8153037a1d3411e41539a66223a059c2d1037a005c3a681530c4a18b452885010a9e02ca0a9c25302a61402129c1bd0e9a132411ec529016508a6043804703fb09ac50c41bd8452098c11e874d0e9607f431280170c5a33dc2ad843304521d141b7850107520e8c2a78277037a021c12082b3075908f63a6874b03fa189400b862d19ee141c64c811c83fb08f43a681fd0bee047211ec1fd04520b4413141fd8e961d3411e95b30a0e1d34114874b047a56cc129826313520e8c13e8241075a09840008e87056601cc0fe84c48567249c714427d845209f411e4261811a1d143ea874d010e14a436a85d484a71d343a5823d0452094c0eb89950002098495b827da9fe13242394261932a000435a42538452098a11ec5010452054c39d42298452188431380170e8a12d43bb86810a0108a608e86210c4e005c3a284b50eee1a0451c4213810e28340234211823a40c41e4916682a7054c3a680231352179c23986c90f221d14166948f011a05bc12080bf04ae0eb428a8e4b0022006c2b1922f0ed1054e3a685e70f221d14166815283f7021c02341f5810e4e3412c8046823b45ec1099163023a45f40fa90c300fa41b20fad17b023a45f432d821322c6497c2d0926520da33a41088826823b3d94109916324be49940fd8edb20da33a441687bf104648dc08e81f504be090411e8379220200ec1149463270e0d348aa423d8426458c92f926520da51dc27c423b8cc60a0208ec21322c6497c93281fb1db60474836917b0cae3e3486193870516198c029858d0cc2005c35b85c918022f842788f8a842707ec76d803f023a0e7c0fd83d31db5084693e92872bba44020fad17b019e41b47b281f50b460234880808f0422458c932841d27b908460fa808d220207ec76d8f65023a41b400080cf28c2238c201916d069e10fc1fb41f583f63b6c000802322f645f432d8ba724ca40f48b141db805216741e6870c82f31dc47e6849681e303c474d4147809a05a413e88b10f662a6a09cc08700dd03de07682b527e902a61dd937d265202a452040b3828e0962031c0f72715002e1e8800b1406514c03180a98c8e203c0ed406383ea57dc059800b07a2514c03191fb23ee389c7838f9120464274ae387e70f7a3e64501839b004e02a488d808f14ee033c053817102f23a1c6198653027102a61e895f7016607d40058e270736004c03194530732161c7c8902323f647dc783909d2b8e1f7c400823b0482092c39490e880170f449be83d11f2207d405995f70422084c8fd91f700164f0c783400ba13a087484e85ad1f3200cc81184af02fe0acc43a88730fce002c3de80d5084202a2109c3d100c508460fa80b307a2018c8f941f587a2130c11e41cfa8c216146c9419f88ae25d2059c3d12bee0e641cd80631f22389c90485850b3600441db84c3033e07d405981ce83eb3ce4751909b0846035432d8c83004625b20e7c1cf03ea39ec107cdcd273a0fd20fac65b08ca3e6c79295c70fc61f8493e887b0bc215dc30b8f70839f3e5c11a8f04833f0f441cd8011073216141db84c31f22389c90480632bee067c0e780b38166087432d82111cf63a3c3fd8eb3084657744dc8ec4816700dc7cb90211e0a47e406a82b3041e02cc873808f2bba44620e7c3d100c6389c1cd8011073216141db84c3033e166c7c895f7039e00dc7cb90211e0a03541308e90839f0f3432d8e7b1e123a3c3fd842304261cc4773419f9d460f3484d4177960a0c920bac06f105e0fc20a5c12f02ea10cc32b814b00563adc6d1414b877640f40a54175885e10cca088a5526d6013481e882e829741f486891b31eea3bac5908033203d04ae5e98bc4821347fc90085a50a35020636d928680f34a1c93d8ce2808f3c7403c8e89008e40f47f640799fee01e40408ff880f304240238fed079a035401485b300f23ecc7f7901f0c02005c7e386b70b9234cc15c4109808e3fb432b865b1ff201e40398fee80f3011c7f68fb3043a168c1e680d500c2102c4218fd5011a0bd449940479f663c740238ff900f23a247fb821d07820d72023c0470cb63fda023cf1d008e3fda03bc08f0b5e142a023c3850212209c93e804700f23fe43d2812b1faa014c0bb8fef013e067a023cd451d12011c10e8fb2808f0efc2d080d50212209443d882d0f6a10742b993f700ee001c023804909ee052c0e78d5902ea1f5a095cfed1f8e01f47d9408188ee3eca03ec3bf067d01e6195807900fa100c1b3407d9fee01f41dd8cb7077e3fb203ecfb300f201f41eb8fed05da0d1203ec07905963fca03cc4ab03ea094c33188e506f2) (ReplayFast.packedGroup 6 0x49cc3e184f30d59045e6758116830b008c189415b9472047209ac21f0436086473f41318b6204d43184115978e04c44ef8115179a13645cc413197aa2e644ef81310f4e08aa098c15b059e2f440e3813117ad056e0d0815b0a922f1a0adcb99022a2f344ef84e12636056c1154115822a277a098c547178d045615982ab0ba204c41558cd9022904c615581b1174e13d4175811597322e9c5708185045604c44aa82bd0a6e0454015803f02390bae0d88112859f14e45e342bd92fa04c20d8c2ab178e0af43c883a317ae2e645ee8ccb06ae120c1aa81b102222d8a15ecbc709f61b24155866f0dfa0bcc0738bd70a8e08ac5cc42ab83420aac5cc8b63178e13b42dd92a305e60bfc5c38ce516e90aae0d08bc70eea2e62115c441178e13b44ef41bd8ea206f43a9415b973208ac5b19055126e056c0d789df06320bfc5ea819116e9056e93b8b7505fa2b82052c0a516b9009e34480270552056a127ca7f13e9082e5558f930a8a47120e4c4dd049d049e29b812702b22b5c2aa81c91252008c71a936d02dd07265728adb0342072422f89c515aa0e8c56e84d70dce21c440f8cf515a5056622d8459041624a2093c1a115be056449489b115b6008c570878b09da4cb4435886710aa21640938add08ba38d4149c3a315a905661498462824f05643ae81268527157c2b0862b0f264ae44e24291911e0c8c08e4261886e0f649744257a17a456476981db22b508de187953a84570d4c0d0412789b6049a10ac647046d08362d4928683bf1d8422441cf8a660ffa0c9c6cd032503ce07983b2836f0f4c0e741a7836e069a0abd22102ad01960ef806483c723b425941c380460c420d9d5ef181d04460888db0834f069c2634121a86e2faa01fc3d503a60036131808d02de04840d982631a0a00fc23a816f048200ac00693c9033a0eb20d9c263011a05bc120800d0366014c68284752b0a00fc0e183e12792239c2f141b384c605bc090c02b019604820cece2910b6086c33d415b85260aac7d841478bce11a205ec3e70fd901ee023807b043608547d7407b9f8208347e7402780f608ac1488688801b00ac027800d02de009c042808d01ae098412b40278002098a006c4ab004e02f43a38741028e0034258815a82f71f0c31a927311f5057e0af902d2022124c810415fa72e12b48e640bd804e12ac2d89441017a18043188023001a021205ec4370735009e2558027009f008c20740278e9a1f0c29f8314801b12ac0008475288204bc0298195004e00340d080bd15ae275418d830303c62dbc5db815f05dd003625594410b6210dc006860103660f3a013c001288204bc2d88403053e1804547838f0c6d003623a9441000204bc15e867900a6020c01381e30b62100c00684370c02576431885b90cae0a2c1dd9441033a01bc0bd804e833b065414583bb059e06840ce93870b9d0b3e0ca83bb034202f40ce846d0db21d6a0bdc17f1489057e0f187470e82057c167826282b71d04029874709be057c0ad874d0b62021401185d702f60baa1cdc0170b62525431b85911a1d067e4c7819f12f10e661cc839b075e058c97485b70a6e487a1d9c4cf1ba654ca1d7c39b00460ebc2a684570df50ebe1cd802303422ab42a48a32873f0b54aec439b87324ba429b8a770c8e0e6c38b839f0b9a15240d081292a750e7e3c9875287370e6c22f845b190e151c63f439b8736152c22b8976873726142a3897a87330e6c011839908ae1174658439b8732115c22f897f0a7225ea1ccc399190214e463f439988b6116429d89730046327a052c0a5128106b60d6808281ff068404380fe80430084839438f8f260f5425280c6870f01042d54377977a047212fc00b207a02ba07fc0ff008d04f612f8023027a0d9e00595cb015d04f612f80170cc616cc09e85c9108a1adc286857c827b4df4005825f0046572c56b813d06d60a861d18e6084bf005c4d4825f06220cda12fc25f00e6111c4c04217854e0a8410b4153998223b445140b58f22404c05a40c9886e10e40a985608147032422280a3076d0d761e98d92868b16d433c8188829b1bbc37a814c867f13ec192432b876a13ec1dc42ed930e1d520ffc1ff08a221fa173ccfb207a15b2168cb9900462512165cbb500462522160d38d05810ace08983a317b90abe283811c84e723246f2417f81fa14dc0bf8272850b15bc83e427d88ea18ea0eac02b0c75013ea208f6f1eee3d7c799821b002e0efc13e804f0db2075420184070b2e3dd20eacf3300763ddc7af821b11b2075424885bf08ea3d1213ecf6f077e3ccc0fb84f8809f51047b78f77077e3d7c799821b009e16c47b78f3300de124428c84ad263a5804a3d404f8b6251047b7803d10123d5c14788d9080e3dd4027808284d701bc4b082a705224162041c2af010509861428506848f16542c58632828f0b5400641418e820eca024c049025e050402085b306be005c1e8826b028e4a4c1d4824722421b2466287c3158e1b8a123c2470cc61e5a123c12f008216cc00b82470c46098a123c6310eee1664330837f0326134c90f861c828f0124097814104d60f4424a85b3002e0eec0a386570c46198c12395dd1c3209ac51c836b064a0ad41308a55243e2caa135c2bb027509863828f9d214247f478590ed00520cea123c1470cc201240a086630ad604bc1e8835f002e))) (q (ReplayFast.packedGroup 6 0x4469294950b9a005400b80a301865764ae780851475030e00d8085077a030c5cf40a3803629dc974814d26fa00442e68647010a0e6c4238347022e0b6499a8a92802b191c00d80170fda37fc02b95d900be1adc4228cb30afa073c01c82d9010a2a4c3ed8ad903b1004600d8a7725d2191c00b86210c4e004426a81a51931004600d8a7725d2191c3c986270c4205340089093094a0ce427f836a8023006c53b92e90c8e1e4c313862126fa053400b8011002a1c5c25a8277094e55e427e808506d5005600a80130022173453b879325d2191c0a680171b6e08b4af284e902ca0ce40518745152502feaee8eb68037006c0a08023011a053c463816f0446171c294927280370504011808d00c6053c463801b08e618d447395b08037008c046814f118e37fc0a0816f017e00ac3b1876b19660b7c0c584d100360c7c3628e8706860a242b182c48283018c015814f00460234463814106460b7c0b782032b620b5c00b801d057205420a0c141004602340a788c7063a1ada0a0c023011a053c463831f05be059c0a087ae82cf008c031808d02de053c463831f05ae09040ba81ab02ee059c039801d0fa105de0ba8063004602340a788c702de088c1928241002e13342ff84bd0b664f242f14175810e05bc05f802b1c45053e0318eb5029d059e05c83ac82a305bc046824111be25f422386011d6a267c0988151266e08f4aad8167080e2e7c0d0936d1929059e9468ad482a302344be863508064db474380b32ab61f1c3828a44829b067c097c02307c1045e223816e820b09cc16040e381ce04ea064c325023902f6031812e8177182c41440b78f761c3c0fc816706b502d6910811c811300e40dd80888167013493481188143200c12240638166008c03180a1000202bc26a80b70eda38fc2d980b50a6e10c447380bb0aae1c8c026865f09c502ee2e880c8816b008c05980b71c7e16cc00080a1015e02d45ef8063124e57e405e80bb086d02f60008023016602dc71f85b3014202bc05a892717be1c8c2e8816f009a090432f83ad14aa291a05bc001014202bc05a80bd016e000474389270a6102de05e800100c602dc2d980a1015e02cc01180b517be1f0cae284370a020e8c05dd5290176075c0b7861d031d02f60008063014202bc05980b508623a1c4938535017902de00080a1015e02d401180b31bea49cc3188601016e00047438927131902de03180b7004602cc3188601086e02f62e88560816f000405082f4816b02cc0508001004602bc05a85b1029902d600080a1015e135401180b31bea1f0c03180b5086608640e185d1282214ac6d184e2816b000403180a1167a179c05784fb004602cc3e1808d0ba202d4031808d004610c430688c6816b008c7438343118e05bc026934504824db41d684812822291a059c0b3002e1e4403186250c5a0284011901314a2130429f83c502dd02ce059811700c502ce0508001015e0284059850100c618943168017016a0e8c05b892707a20ea42cc92a1017a0e2404382d30c2902f601181fe816f02dc05a80a10166140449383d104b60eb41208332816f249c05080b3016a566404683d104b60eb41208cf30046231a05ac0a100c618943168017004614fc3a381b103e9018e0318023016a00041ec85b10a7e143ca0b84b1040902d601189a9048e070c19b40638142000405780a1004618d405980630f222c4c37f4063804614041d18207004618d405080b5016626a4000808d058e14ac32f94eb02de09041d68a930416018c0d38110816b008c31a80a11352023429788a5054a4eac04340a18ba202f4000808d004602dc316862501421d2c74384a502de4bdc4638241008a0eb434a808702ea01bc41781050825028605e81852b3202dc316808d0046231c3368023017a0614acc808d118e05bc05b86250c5a005c2e880b502ee0c8c05082030b320e24a5c8393124e0dba05bc0bd043e06a404681850ba205440e380231352005c000822b01c618cc05b860104d253ac13042699b160282115c0bd035202340c285d102a2071c6c580a1017a02340c285d1035205440e38d8b043e14041d184d50046523c00082f329d6187447682b5072e0d8494d8241075a249c2968a93155639e210fc0bd035202340c285d102a2071c6c5804500461d2c0c541c785e60c943c88b8f149a135404385370faa1a54143806e82a3008c4d4948f002e174405e8001030a0bcc3a287190e2e4a842d980e309aa054434a833f09022aac523928d0609054605e81a91b16000400b8023291e4a8407181510a0106a605e808d063e011401186b7118d02860118b1f0141045e0009530817b174408b80bd004618d46fa87c300020f740b781a90482087c13481c71c69087e01180490f86061400085b301c657142f141c7804600047438117038e4a343be804c822f158405ec1c7004618d46fa927300020bcc046821907b2135405e843102de3e4c223804d022e20bc02f832b02ad02f600080230c6a06146fa821900920f6426a9273011a184405e88d28433008c2d9807308663a1c24441c7a822008c31a8001030a14dc0249273011a295405ecf93009a20bc0b78b1f00be02f4120832b05f60eb20c2c1850e821d343a3808d004612e40e385d709a2062a0e3c0170c4a2fb408583248363011413b8500830b16c40118017030a) (q (ReplayFast.packedGroup 6 0x2e40118e970f4501b6036803f02ca191c052806d0046005c0088663022e172402f93c91e4e4a6c35b8df32bba385c0a884c905020d7c1cf8629039e024c02180b32ab6197c6fe80a081273c9c2e480110cc61adc140862900da008c00b8df3073e02941af805f2536385c0a895dd09aa560c152813b0125045e0368011018e002c217811682cb198c008806d07a2031c05280271a4a0e943238017051a045c35b95dd073e059414582a5114a48440218f9305ca0da42a04165804e0294036801107a2031caee86b709aa024c32f813b057e09d4ac18043009904ee008865f044a3e4c12c884d0206303420e88308127029435b806d00462b8c049958312d1024e00880430126368c5ec40a580da005c00886270c561e4c310800b014a191c05c80c700be19b425340b9807e01b2052c06d0c56002c00880a5007e031a052c06d0c4e349c33684b480db005c008806d014a02e43408011023e056a05cc0a502ce008c013866101725254008806d002e198c09d818d2bca18041cf8999058e0a942888376827704ec0b3802301720e9c993413b82ce02e405283d906be57940c694ed243502e60b38027292a0044036813a814b01b40b3802700220294a4a80b902770ee402a80ae817300440578167004e01b40db80a51a4a005c008813b0b0e16c44cc81650ace02e45114165804e008c0088cf1155e159c0ba413b82ce009c05286370c02045a052c167004e008c330806d0776005c00886270f261a040b2813b074a1ff4950837f038206f402481b7057e48445b280a508f61b845a486d6827719840b2879300da059c0138011015e01540db83b90b1e171423983f9017204ea036c167002e0ea40368661049105d6508847f1ee904ee14f8bae80db059c0138d25002219dc91c806d058e008c5dd406d8022059c0138d250cee48e41d1806d054a008c1a8811d1222114c309406d8022059c0138d250cee48e41d183ab004653ac65e801707b20bb45de887d0f95009e331866102960eec311862b0c52005c0088175027613c401385c900be097435b859900ae30040ef867f04da579411282590862484412d8bac804f188c314801702ea04ec33186610296004406383d5004e070440383a91472096408e40278296004406383d50c4618a4011801702ea04ec33186610c5613c4474806d075209dc2cc867f17720bdc01381b905620472036c14b0022031c1ea86230c52005c0ba813b0cc6198431584f10776100c0bc80270a2201b20bcc0230022052c06383d5177105d60a586630cc2008c0088175018e0f540bc81c105aa2ee416141798046188c0a581750022031c00b83d5133218ac91c8bb9058d01b603688dd15c6236423d41758cc619843118629002e00442e4825d0d6e16646008675057d052e81e81748227052c0898a77072a10bc992414b8226052c00883668227044c31a843324e61dfc0088bdd17b60e8c1ae80ae82ef14040ad417580220bd20b3c023002227ba094c01102ee05d414581670f5e04a4043417784d60a8c02382ad052e415a0bac01705160044330866302ce0b540ba8681299905d6331866102e904ee00886810276294a0bac28b045d059e0089210829f239c6d440c1965227540608c4f215e0e6498d40c19652053c4ea802311ae317c97480c1247e192c2e081670bce35444cb830b05cd059e4ea8023068232fc18c9017024201842558bf111ea1174616414f8056556a05dc2590175048650d85050239038e1458f151cfe3bfc1968ea880bb4eb474b40439992218c664826300ba038c063805f0d6e05bc101804302421014324814f02a214041d18167087a18a411d41678eb60dd43e44151840619241b18227086a17b42d88c00829f1adc1018649002e13fc2838df306c610d41cf95b28243094406380e38082002c2ee83d1028e141a02ec16f04c6017415a8121140a0c8c56c80e28243004421a40e38022140428383d1074612a202ec011086a0c92021c4cb09fe3324a928263099603a402e816f07a20b840639345029e0484021850106c610d407186fe829f3324a92826302de090446f828d099614020a6d593010d052e0318668828332f44324135885a1d5a095c5a303de15e434d4103826a040a061c03d11da020a00cc0190026020a05fcea51e1e39dc73e40bd82f2011a05cc48511d603bc05c40bb8a220472051c6b70b860b32033c91913b1012600880ae8037254c48784d9129d00567cf8f3b06763d22008c16f002202f41e88011003600543318649017a16cc00b80a30c420c3425282790092360c9798067036a078414c867c8147004400d80bd06be01262238336803700543318649002202f400d842f086618ac0248195029617241e8830706fe201a008c0110186028c00d836513ba0f9c218801b010a198c05d862b02de267c09580be817718a400d80170c4634cc04283e70c8e10c4217862b147e05bc05d831d0282080c4038e1f073e19fc4c1873e828334cc0658eb70662112ca0840bb8c8e006c042816f0c52005c3118a3f064a32640a080cb06d64bcc05d850509960cd20a0c6290c46191c51f8f2704060b74403867f2bf22bba061c11700360d92051c01b0225005600d82628023006c53b86630036173400894951a4a4df453b92e9029a0054051808509fe0ef457f40a3803629dc974814d26fa) (ReplayFast.packedGroup 6 0x1de001903d1d3a076c81d865b079a2a2c005840307a256c421f81a280e3000c81e8e9d03b640ec0058071085a0e32038c041000640f474e8611079a41f403885dd07a21d5c2f540718016184421d8003207a3a740ed903b0cb61674201802902e21ce4040904c80a741f4037817f1e6500360068429006a0e14aad81e50be25774760400d8852000c1e3872f0ff220b43f485f32bba4132001d07f000640f48c98f77083a00348dc80190af64e1c01691590c7611d410b402d8056000a00cc003003200ac8ac4019806e0064001807f032a00348dc903d23263ddc83f82170cce01da006c00d1eee00dc0168195004e000c81e9193083a01c48dd874d0b6215d48ce809102e241fc2d780e4805b0044001903d23263ddc20e907f003201fc01640378006006403c805300fe00da029c079002245640138003207a464c7bb841d00a6068483f806f00e2085c1d091bb07961bac9c34079800640f48c98f77083a068483f91b900f201bc1d0808b0cce4e1c03bc0772339022e001903d23263ddc20e807900a606840378107175d01e6001903d23263ddc20e907f003201fc9c3828b26b501de001903d23263ddc20e907f00321bac03f802b00de01c48ac82a72376270424d91a50986287a029c003207a464c7bb841d20fe014c03b801122b2085c9c3800d804e000c81e83bb001901de0018019053646e4001903d23263ddc20e805300e246ec83f803b0b5e00641c593871046209c10b8699246e49f48ac807922121dbc9a481d9032d014e001903d23263ddc20e907f003201fc01b843d270e0a2c16d40378022000c81e91931eee107483f802d84fa13e2001c0190116000c8dc81132ab6464c008865f22b23bb483f8f7700ee107488488d9023e085a001c053105e0254776907f0b5218440168f77006e03540018dcd08aa4672029c0950c22022c00c80eb07760dec054840300a637cc08a8f7708c2000a075ceed00a641fc11a8f7680a718440294095a0fe3bb48c98095221201dc7bb4095aab6464c20d8095105e022c00c923c811741fc7768657004e46e42d4808b2326556c20d8887012a209c417927d250e5774884408b804e46e4776803701d6022c2f7919d0e723ddc41780d50005022e01391b9006e03ac32b907f1dda022c42540eb804e46e432b907f1dda44242f880531095000e83f91b90b52006400189351d2210b4a05407180de39b483f402f804e044a00cc02f0032008c7bb80370bea10848dc877f23660044091402f9eee006481e8eed019e41fc03891b90b5200bc11a800310ba3a441dd806f233a0e842168a84805f00bc8848019207a022eaee882e805f41fc00c8071237216a481e8eed019e3c044488583105d00668c9808b2372169c00c802f1dda3ddc20e89d500564564067907f01d609f400140eb806a01bc10b81f313821f9c08089e08117464c0178eed00023ddc20e8023019e0234884907f0b5e1d7c006c00d0dd500be00c9193078200bc03184171eed00be8c9802f0782033c8dc92cd105a1efc83f8dc10116434a04ac4f920fd00668c980cf0806006486980951dda556c715907e812b00642019193019e3ddc04a808d03aa4424aa5907e812b3ddc01580d901ae025400c8403232646e421e907f0c76079c001806f1cda126c8dd85812349025683f801921a6100c8c980cf012a3bb4aad8e2a812b464c2d780190806033c0158f77087218ec780808d2211006620180cf01d6467407b8129012a3bb400c8f77087241fc432834f22110256075919d01ee04a48c983c12bce46e404691090bf602541f1907e825310fcad840f781d6018caf391b881d7100c8c98f7701d646e40468431221246cc07b8eed00ee41fa07bc01122b211d483f806f042e339a075c40323261844075843d1dda11d406b80d9005601bc83f91591cda085c8dd89c10b02126c8d240eba326169c20d8173105a1efc045d5dd22124b247bb4071802240f432f907f1dda00a48ac8027027a10bc8ce809102260354046910904a617ec48482a7055204a4193806f06fa46ea001d07f237216a47bb84230006442442180eb1dda40f48c94003a3723ddc211907f1b9a1f9c41585a92bba434c0a08003232605cc0158eec80070bcc2118dcd0fce1ef42d4803301fa384481e8eed01aa22d4916804b046a01c4001815501160d241dd837b038a377c07b87d7237644cc0928d9082833ddc83f91b91b9a1f9c3de8141207a010477688b5046a05c41dd87cf029905067bb842320fe37343f3882b0b52464c0b9857b1dda3324375411f804e023408991931eee10740a08379023e236403fc3bb00fd047e01e8027011a044c3019159002e0a2c14782a9226646ec23792410b6205ec454811f06d10506013808d0226464c20e8eed2ab615a446c90d305160502029ceed105e46e442295dd048244244488f76809f013c029818504b2013c389811c830b009c63c41798eca02e20bac795017102d6011832880a7059405a81d302ce008c0c3816500a6140447a888f074615643c2884103e252ec40e886d2939059e013823682cb009c4f24053809e014c05ac75b0169014e02987950b1905460138d888277009cae84117804e4ae205cc023004e0e0a052c027083d02860138434812700f4041406d810e07f4243806e804f01b40498027066d024e008806d2b62)))) (q (q (ReplayFast.packedGroup 6 0x4438c805d17fe1ae202ec0011d0e008407a93048053008c014811480ab008c4d681388033000400283cd003100a601082f3004600a450e8c55039a1e34a9b881d10da1144011804d153e0154647932d192d0156974802311fe01541e1804d18aa287402e8c8b19b6322202eca9f00420bcc2aa84bb1912021c13f85ba80ab008c50e80d3192d00a6010801d000225f403640218046045422e805d0042000402a80af00c600a202ec02115a9015600081d701b62974010c021009b075c00083dc804301e435b8055004200041848d8b1342449402640558eb600860008e970042018c011805500e61fb408640558042018c000901704520004038802100c602bc02a956b0f222cf405140558042000480b806302ba197a010c07b00aa008410e805d220a05bc02a8021043a461c00082411122040a02ec0010046017203dc023022901e60008e9680ab000402a4077a0ea08748c44071807e07d2032c4d500b31104109403b862e2cda006c0010109001674e803b000a00340018e75000e019473a800d00760162032c82f0e721fb41b240598006001c4ee403b8046000c002800d00763bbc024c65b022900ee046802e801b001400b8ee52ab600347778011004e0124301865f1da62364154828f042e3bc476592410b6211bc33c8131117a05844b5400d9dca000c03e8eb10cb6003473a400580063b040028ee52ab600ec02c8eef0cb617c420d81e480b3004432f84f90093107473a40059d82000c0028eef002200bc0a5865f019e39d4a9c8403025d001676080030cb601640028003009239d2002c0030b4617c430c888510f6222c3f4882f1d6236840cd86dd0b7e2494037800500ca177c1dd868b0f9e3bc202cc4231ce9001e1dd903d000e083c23b882f00932114aee824112423b02003c14b077600cc2d1903d1dde087406a80591fa20cbc3f387e5000e1ef444680ab014e0f442018421081605c402491b5233e050c070806f234e021c9ae828b237a1b7c247812a80b3168c2f98d651ce90116013880e807f008c000803f003a0114031808d1d2e04540b780cb08ba2c8a022c01d007e0004a928e870222000474b804480ab3b84025c65b1dbd011600080af0053008c08a812708b2117456b8ad507a210f200ec01d002200fc00095251d0e0444014804509aa012c2359467105e108c191805513aa0524353899280ab0494025816f0482008c08a8011000211ac32e81a105e64d641d6404b8046045471a80b108ba0a4a022c1a10046045400882f30002011423589b1024e2b4c092818125fd01160d08023022a0bcc000865b0cba00dc022801105e60c8c02594671f3e049c2508da2809706840e286c3030651341ce4045800226c4a33818308822742014c0012a4a3a1c08881a1003a00fc5679467105e060c011811505e6015422e8b6d054208ca00ec03f00025494743811100460c7419a8045027e4bcc014801d1c690116011831d05e6231c022804d02ad00fe00095251d0e044401180cf0b921adc01f831d05ae2114aee833d022a012c008831d0516005c01680b308b211448e28759088e0e8c1f48501021604d41ec402d802200b432d910b1dde42047bc808f043a0564068404b847a0ec4016403f80960004a9286b71d0e044442280af007e09d40008241015e008c1d685010a0e0e8c08a893f1239012e00095250d6e3a1c2e4805f0222008c1458191015e0824195801d0096018c66b83d1009a4b7c32f81f706b65522025c0af00be17241958017047a012c6a880591b16197caad92b50391012e1f4895480530004743952506460cd40088111004611aca33882f0846471421c80290cb633641b583d10a0d00a60009467002211ac067828b01c600a433390e4805300a4008800108d6108c1918ea1208a0e0404885ef2912077402587b70f7e48ec3cc888b07ca03749638509049e0aec15b8bfd1f820d8451c8a0501bd016660182c680ab11445b8405384ae3d7a01fd26b044e1402000c02b00aa020c01e807f00e2000416382a516b90006038807f00a6000471b803f01ce376c4dd80fe807f01fc0388baf007e0154041803d207a0004011807700b222dc1ac80f30d0a02da02cc053000205bc038803f00fe40f448d8079294e0db4496805880f300045d7891b00f203cc09b84e713ed01e6000835911362ff40b1852726d64714060407780fe01c45d78055010600f481e80d901ae0004011826709fe132c1ac88b702be02f403c930280e300fc02980011c6e40f406c80d7087210f44ac807100ee12c418084ff0a4219d430484cb0ac206fc3924077800205bc120903d00e2575403b8055010600f41d6819d15a901c601f903d087a10e402980d901ae008c381858100e200043428055010600f481e8ad5015a222403d814513a500fe02980011c6e40f4a458023007e1c0c5fc8d3f0a7a05ec939814e80ff014c0008e37207a008c201807f007e14f203fc4030002008c8f38a731b7601e610d83e080ef008c038c45d0229014e81e802300a60ff4212821080a700046fe82af00023262024cf73235e11dc774400ba07a002c02980492101014e0018f33207a3a74211865b1516014c014859d081241e421682ca80a7002c142907a80173ccc00580712102009c21985b30226014c03195e080e3002c038806f00ee41e4216817f20f9) (q (ReplayFast.packedGroup 6 0xe441c98045001a004c011801706c24cbc03480ab03260b8a016c3d100010056000800d002600541918005008e006c26a8043020614ac03b80d5095e017200dc11d0d6e24f200ac38500c20c8c018400d802a013c057800107a2003200ac011000205440068391005e00540b382b7057614740ca842d005a0c8c17883d1003500560228014805f0114017817900cd00be0ba801100da00440478001001a0e441c280130162032c04280890e6e0122016c6a1007d006e1838845014207b200ac067063e0d141048132801b00340158011000200341798027087a14dc00983d909aa006a006c001009e031c057802f002900060068055064600b4000802b00aa00f428382c90516004420180270cae01ac73e8ea51e1e010401989b904ea4bcc76340418022100c013865700d639f47528f0f1d9e4d84019871513721f7c2bf8ec70ffe0f6c137403d80aa3262006c05500f9000602a8001001a0c9447a82590241003601e800d000201541929211112a49ac05d400d801a00f6ad880550022191c9dc86b0801b0304052800105ae0a9400082d7008a004420195dd2b62017c6f9823107d62cbc184803d0082405c2a84001801a1adc0388055064200440138e9700e6191c9dc80a90002090c029400180020b9c1e690710d622efa038c05506421adc0068e970a2d01563ca811700a901ae01386571e1e39f477e8ea50bde043a017c01324b1004619b8013019a00bc22d801080d3026404e806a80cf0c943ca8aa90649014601181ac8077033ca72808a802b004c00a802180e2114c01d4017804e03e434193d3004206245fd80168097108c21592c880931a3c2758547088212dc17980fd0fb900d60589221263500c60008005001a00c401a8013066d00d603391690092459a018c067080645a4018811b1ec210e401a873921f900d6833803322ce196c5b4820d010226e4441923728ba0d348a74031a2ce45a483383bb041e3d82002d03d000300140188edd009600d476a80011dc2014402380411ce63b7c2ce865b0e6a222c3f480691dc63924764809b1d3501a601a8ed500023b840188edd0096196c39a888b0fd2217c74d4051800a00c407e8e73032a1b0a018c0351daa00047708e731dbe167432d8051008e00c4002817d025a0242028c005006a3b5403485b50082308c76b80511d9239cc0008ee11d360a543334069811a00d476a804101260a2c791806881273a6c73980351daa0004770866701233b5c216825e811b39cc0238ee3009600d476a80011dc23a6c14186671dae10b40708ed9093a2eba025c0351daa00042e94035806a019c7704035870a00d41c28e731d363a5c80b857a806b012c30883731ce63b5474d80352bba3afa01ac0350b4e020431f89b902e20a2c08381fa80fb141c048407ba68a031a03cc1d5105d00fe013803e80db019c72340698bb203c202ec06d00b9019e01380288087295400fc34b00f5007600a80271b1223dc1dd86b724d604dc00e84d3023a2114aa695dd04823e4c0cc915b21f6453c17c8f5e803b23dc00984d50112032c04280b103d2532c0d04015804e004c02780c707b2135457a8043002a14dc00dc4410161005621e80bd0119004e009801f004e574c00a875b0239005601395d3074628e2009c01f004e00ac1d295d305e60e8c00983a707760c941459209004e195c51c801b00070dac5718015000603547528f0d041e3c3a001c0030032562400e401b9472009c32b929b2bba090405f806700d2006c168406981aa3e8479d8f5108b626e200fc0272ba65432009c3a70126045c01395d300d20e8c51c80130ec21d8c1d3807d00820e4410a801f01d203bc076829108320bc41928d410fda0e2403c407d87b201a601395d32bf1004e01395d32bf2004c08b87930ace09c401395d3074e0e8c51c8f9d23fe108c4ea8093113208e478580690145004e08b8793004e574c03e80c52bca0e8c04f83f30026009c65e8a390a02480c05380b50239029e2ae8857057648c4084407d804e574c1d380a700fa0e9c05380272ba60e8cafc8a39019101d6037807506e100be22b80cc8003000401740cf800224ba066c00105d1032e0008784811300040f8401b8002006a033c00100cd005e00b8088818300043e940b7802e054a058c0010ab102b600b81688157005c0e840a980020802053c0170f11028e0008264812b005c5514091800227ba047c001030d023600082ec811700040b54087800222b2042c0011081020e00081e280ff000412a407d80022ef203dc001123d01e600b88fc80e700043d140718002224a037c001128501b6000895e80d70004277405d8002248a02ac00106c9013600b8d50807f005c9e0402d800201aa014c00104c5009600080cc804700040ec4021802e009200ec001127500660008930802300044a34003921a0006026802100020174008803f00de00a408c80030016001c7bc865b00a9000600c805d0002008401f94bc8033008400e80188003000403640198032017408240198042004403880030002006418f82d70046033caee81150cb600b48de9135053a4202038c05d0231006602e81190db200040108011000a006400180550cb63eb48de90d50b3e0882037c119003101b61ec83bd0051018e0028003043a002a02ec05d007e021c9c6869500dd01760008e870042) (ReplayFast.packedGroup 4 0xc2b0842d0726005400288b9270205b40288007003f05d400185370002002e00680130042007a003c001001a004c01194b9000e092c03f8b1f1c76016a003c1511d2e09ec9604005802a0004006801b001600dc003801700363dec0ba8001001a004c0438ae3134e001200dc175000614dc000800d002601d40378441119d00560088175001a000c2b0842d002a43cc45c8199002f40f4031401589aa00340008011000615841c9801524a604dc28f847d0046025a00ac4d5000205d40098021064640f400d40058d1e00ea001c16f00060044000802708760e4400980a128f620d400080110722000c050947b1a1e28a43248393008a004c00280fb002a4f8405540158006004400080a11a1e3e24013843b072200340099411080202b401a400580220004013843b0726011400680130c3a02dc2004003800200441c98045001a004c0018015002e008c010808329720e1c00280b7049a5044013865723023d9c8c191852206167c0254017800600540068023000200441c98151001a004c191861d010654d41c382510129005600080110726003400980a10046020a001c1750002004c01080150a020004013903d2412005400983bb0cae056c9a28a39064a0a2c0014015a07a00b40578015005a00041d581370752494c00880270876))) (q (ReplayFast.packedGroup 3 0x10e400680130276051c2b080230056148c00740078002000c00384d507b22cfc0158184800f00440138001000610f429b8439001a15841f6800502761914026823f000e07ac0c240078002004c043800d0df20164272933f161e114c00c40058022009c0008003087a14dc0054003801a00440008391000610b42b08175000a51ec0d981af000e007c0a884d509a643ca003c01100020e440ba800d000615842168005036606bca3d8151000e13544834007802200041c88175001a000c2b0842d000a51ec9c0801b002d00160ba8005167e007a002c00d000615840028f9302ea005c0cc801a800b05d400680010022) (q (ReplayFast.packedGroup 2 0xac00483d907de00140098501064633b41d48039004a015c12680b300f1001e0018005001a00440138001087a001c29b800f02ee007406380c3008e072c361863a801f00340c2816500c9001e000801305e6008447b800f07aa0612002c00700162cfc002400f8002004c03d400b8022009c0008003087a) (ReplayFast.packedGroup 1 0x5200043c980b880030004001800700560f6400286f90015001600680230022009c0008003087a10e42b08523000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37506 : (runProg 6 (evenMask 217) (s37506,get4 s37506 0) p37506).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h48 h70 h76 h82 h84 h86 h88 h94 h96 h99 h104 h106 h112 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u35 := (R u99 Z1765 99)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s37506 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3557,(R Z7123 u94 94),(R u1 Z4 1)⟩,⟨Z960,(R Z4989 u76 76),Z7845,Z960⟩,⟨(R Z1923 u97 97),(R Z5544 u106 106),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2732 113),Z6492,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3800,(R (R Z7246 u82 82) u94 94),(R Z190 u84 84)⟩,⟨Z1282,Z5112,Z1282,Z1282⟩,⟨(R (R Z2130 u97 97) u106 106),Z5756,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u113 Z2956 113),(R Z6730 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z472,Z4578,Z7429,Z472⟩,⟨Z1401,(R Z5244 u84 84),Z1401,Z1401⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6012,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3120,Z6862,Z3120,Z3120⟩⟩,⟨⟨Z690,Z4873,(R Z7682 u116 116),Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5355 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2520 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z6996 u70 70),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R Z7160 u116 116),(R u65 Z29 65)⟩,⟨(R Z995 u24 24),(R Z5020 u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u40 Z1939 40),(R Z5605 u96 96),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2781,Z6548,Z2781,Z2781⟩⟩,⟨⟨(R Z244 u70 70),Z3860,(R Z7283 u82 82),(R Z244 u70 70)⟩,⟨Z1299,(R Z5150 u106 106),Z1299,Z1299⟩,⟨Z2148,Z5786,Z2148,Z2148⟩,⟨Z2995,(R Z6756 u82 82),Z2995,Z2995⟩⟩,⟨⟨Z512,(R (R Z4752 u22 22) u86 86),(R Z7567 u94 94),Z512⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5270 u84 84) u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2329,(R Z6064 u70 70),Z2329,Z2329⟩,⟨(R u127 Z3165 127),(R Z6891 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4910 u76 76) u96 96),(R Z7718 u94 94),(R u15 Z738 15)⟩,⟨(R (R Z1763 u97 97) u106 106),(R (R Z5374 u22 22) u86 86),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u49 Z2544 49),Z6264,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3322,(R Z7029 u70 70),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3701,(R Z7183 u82 82),(R u65 Z70 65)⟩,⟨Z1129,(R (R Z5041 u76 76) u106 106),Z1129,Z1129⟩,⟨(R u40 Z1980 40),(R Z5661 u96 96),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u63 Z2826 63),Z6628,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3885,Z7335,(R u79 Z335 79)⟩,⟨(R Z1337 u94 94),(R Z5176 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2214 u35 35) u47 47),Z5815,(R (R Z2214 u35 35) u47 47),(R (R Z2214 u35 35) u47 47)⟩,⟨(R u63 Z3036 63),(R Z6782 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z579,(R (R Z4785 u22 22) u86 86),Z7618,Z579⟩,⟨(R Z1496 u94 94),(R (R Z5297 u84 84) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2355,Z6112,Z2355,Z2355⟩,⟨Z3208,(R (R Z6916 u70 70) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4931 u76 76) u84 84),Z7744,(R u79 Z757 79)⟩,⟨(R u40 Z1831 40),(R (R Z5396 u22 22) u86 86),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 (R u99 Z2632 99) 113),(R Z6308 u94 94),(R u113 (R u99 Z2632 99) 113),(R u113 (R u99 Z2632 99) 113)⟩,⟨Z3412,(R (R Z7050 u82 82) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z141,Z3741,(R Z7225 u82 82),Z141⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5078 u22 22) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u40 Z2049 40),(R Z5723 u96 96),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u88 Z2889 88),(R Z6692 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4258 u22 22) u86 86),(R Z7359 u116 116),(R u1 Z415 1)⟩,⟨Z1377,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1377,Z1377⟩,⟨(R u48 Z2249 48),(R Z5886 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3086,Z6827,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z647 79),Z4836,Z7646,(R u79 Z647 79)⟩,⟨Z1553,(R (R Z5335 u22 22) u86 86),Z1553,Z1553⟩,⟨(R (R Z2397 u106 106) u112 112),Z6168,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3248 127),(R Z6972 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4950 u22 22) u76 76) u86 86),(R Z7767 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1893,(R Z5510 u96 96),Z1893,Z1893⟩,⟨Z2670,Z6436,Z2670,Z2670⟩,⟨Z3489,(R Z7096 u94 94),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3578,(R Z7127 u94 94),(R u1 Z9 1)⟩,⟨(R Z966 u84 84),(R (R Z5003 u76 76) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1927 40),Z5554,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2743 113),(R Z6512 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z194,Z3816,(R Z7252 u82 82),Z194⟩,⟨Z1287,(R Z5131 u106 106),Z1287,Z1287⟩,⟨(R Z2135 u97 97),(R Z5761 u106 106),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2966,Z6736,Z2966,Z2966⟩⟩,⟨⟨Z480,Z4619,(R (R Z7441 u94 94) u116 116),Z480⟩,⟨Z1405,(R Z5257 u84 84),Z1405,Z1405⟩,⟨Z2295,Z6028,Z2295,Z2295⟩,⟨Z3124,Z6873,Z3124,Z3124⟩⟩,⟨⟨Z704,Z4877,(R Z7686 u116 116),Z704⟩,⟨Z1734,(R (R Z5361 u22 22) u86 86),Z1734,Z1734⟩,⟨(R u113 Z2527 113),(R Z6230 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),(R Z7000 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,Z7165,(R u1 Z36 1)⟩,⟨(R Z1044 u22 22),(R Z5024 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1943,Z5615,Z1943,Z1943⟩,⟨Z2791,(R Z6558 u116 116),Z2791,Z2791⟩⟩,⟨⟨Z269,Z3864,(R Z7289 u82 82),Z269⟩,⟨Z1303,(R Z5158 u106 106),Z1303,Z1303⟩,⟨Z2152,Z5791,Z2152,Z2152⟩,⟨Z3006,(R (R Z6761 u82 82) u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4768 u22 22) u84 84) u86 86),Z7577,(R u15 Z524 15)⟩,⟨Z1452,(R Z5277 u84 84),Z1452,Z1452⟩,⟨Z2340,(R Z6082 u70 70),Z2340,Z2340⟩,⟨Z3183,(R (R Z6898 u70 70) u116 116),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4914 u76 76) u106 106),(R Z7722 u94 94),(R u79 Z744 79)⟩,⟨(R u99 Z1799 99),(R (R Z5380 u22 22) u86 86),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u49 Z2548 49),Z6276,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3326,(R (R Z7034 u70 70) u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3707,(R Z7187 u82 82),(R u1 Z90 1)⟩,⟨(R Z1154 u24 24),(R (R (R Z5057 u22 22) u84 84) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5692 u106 106),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u127 Z2841 127),(R Z6664 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4058 u22 22) u76 76) u86 86),Z7341,(R u79 Z344 79)⟩,⟨Z1341,Z5192,Z1341,Z1341⟩,⟨(R u99 Z2223 99),(R Z5820 u106 106),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u127 Z3050 127),Z6806,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z587,(R (R Z4790 u22 22) u86 86),Z7629,Z587⟩,⟨Z1503,(R (R Z5314 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u48 Z2361 48),Z6124,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3215,(R Z6927 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R (R Z4937 u22 22) u76 76) u86 86),Z7755,(R u48 (R u15 Z762 15) 48)⟩,⟨(R u40 Z1835 40),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 (R u99 Z2636 99) 113),Z6330,(R u113 (R u99 Z2636 99) 113),(R u113 (R u99 Z2636 99) 113)⟩,⟨Z3432,(R Z7057 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z158,Z3759,(R Z7230 u82 82),Z158⟩,⟨Z1242,(R (R Z5082 u22 22) u86 86),Z1242,Z1242⟩,⟨Z2084,(R Z5730 u96 96),Z2084,Z2084⟩,⟨(R u49 Z2920 49),(R Z6708 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4270 u22 22) u86 86) u96 96),Z7386,(R u65 Z434 65)⟩,⟨Z1388,(R (R Z5224 u84 84) u96 96),Z1388,Z1388⟩,⟨(R u48 Z2253 48),Z5930,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3095,(R Z6834 u94 94),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z658 79),(R Z4857 u96 96),Z7650,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5340 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6184 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),(R (R Z6979 u70 70) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z879,(R Z4969 u76 76),(R Z7816 u116 116),Z879⟩,⟨Z1900,Z5523,Z1900,Z1900⟩,⟨Z2700,Z6448,Z2700,Z2700⟩,⟨Z3496,Z7106,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R Z7134 u116 116),(R u65 Z19 65)⟩,⟨Z974,(R (R Z5010 u76 76) u96 96),Z974,Z974⟩,⟨Z1931,(R Z5566 u106 106),Z1931,Z1931⟩,⟨Z2753,(R (R Z6521 u94 94) u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z201 1),Z3832,(R Z7256 u82 82),(R u1 Z201 1)⟩,⟨Z1291,(R Z5139 u96 96),Z1291,Z1291⟩,⟨Z2140,Z5767,Z2140,Z2140⟩,⟨Z2978,(R Z6745 u116 116),Z2978,Z2978⟩⟩,⟨⟨Z491,(R Z4737 u76 76),Z7449,Z491⟩,⟨Z1409,(R (R (R Z5261 u84 84) u96 96) u106 106),Z1409,Z1409⟩,⟨Z2304,(R (R Z6036 u70 70) u82 82),Z2304,Z2304⟩,⟨(R u63 Z3140 63),(R Z6878 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4884 u106 106),(R Z7693 u94 94),(R Z720 u94 94)⟩,⟨Z1750,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1750,Z1750⟩,⟨(R u113 Z2533 113),Z6244,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3291 127),(R Z7014 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R Z7170 u116 116),(R u1 Z40 1)⟩,⟨Z1064,(R Z5031 u76 76),Z1064,Z1064⟩,⟨Z1958,Z5629,Z1958,Z1958⟩,⟨(R Z2801 u86 86),Z6566,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z273 u22 22),Z3874,Z7295,(R Z273 u22 22)⟩,⟨Z1307,Z5164,Z1307,Z1307⟩,⟨Z2156,(R Z5797 u106 106),Z2156,Z2156⟩,⟨(R Z3014 u106 106),(R Z6768 u94 94),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4773 u84 84) u96 96),(R Z7584 u94 94),(R u79 Z551 79)⟩,⟨Z1470,(R Z5284 u84 84),Z1470,Z1470⟩,⟨Z2344,(R (R Z6092 u70 70) u116 116),Z2344,Z2344⟩,⟨Z3195,(R (R Z6905 u70 70) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),(R Z7726 u94 94),(R u79 Z748 79)⟩,⟨(R u99 (R Z1812 u97 97) 99),(R (R Z5384 u22 22) u86 86),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨(R u113 Z2572 113),(R Z6284 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3353,(R Z7040 u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,(R Z7194 u82 82),(R u65 Z116 65)⟩,⟨(R u88 Z1161 88),(R Z5063 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z5709 u96 96),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u127 Z2850 127),Z6674,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z354,(R (R (R Z4190 u22 22) u84 84) u86 86),(R Z7349 u94 94),Z354⟩,⟨Z1363,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1363,Z1363⟩,⟨(R u99 Z2235 99),(R Z5841 u106 106),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u127 Z3061 127),Z6817,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z591,(R (R Z4796 u22 22) u86 86),(R Z7635 u94 94),Z591⟩,⟨Z1510,(R (R Z5325 u22 22) u86 86),Z1510,Z1510⟩,⟨Z2367,Z6140,Z2367,Z2367⟩,⟨(R Z3225 u94 94),(R Z6941 u70 70),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R (R Z4941 u22 22) u76 76) u86 86) u96 96),Z7759,(R u15 Z766 15)⟩,⟨(R u99 Z1846 99),(R (R Z5409 u22 22) u86 86),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2657,Z6348,Z2657,Z2657⟩,⟨Z3439,Z7066,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z162,Z3764,(R (R Z7235 u82 82) u116 116),Z162⟩,⟨Z1259,(R (R Z5087 u22 22) u86 86),Z1259,Z1259⟩,⟨Z2102,(R (R Z5735 u96 96) u106 106),Z2102,Z2102⟩,⟨(R u49 Z2932 49),(R Z6715 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4290 u22 22) u86 86),(R Z7392 u116 116),(R u65 Z446 65)⟩,⟨Z1393,(R (R Z5228 u84 84) u106 106),Z1393,Z1393⟩,⟨Z2258,(R Z5964 u82 82),Z2258,Z2258⟩,⟨Z3101,(R Z6838 u94 94),Z3101,Z3101⟩⟩,⟨⟨Z671,(R Z4861 u106 106),Z7673,Z671⟩,⟨Z1618,(R (R Z5344 u22 22) u86 86),Z1618,Z1618⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z6192 u82 82) u94 94),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3256 127),(R (R Z6986 u70 70) u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z888,(R Z4973 u76 76),(R Z7837 u116 116),Z888⟩,⟨Z1907,(R Z5533 u96 96),Z1907,Z1907⟩,⟨(R u49 Z2707 49),Z6462,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3517,Z7112,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,Z7150,(R u65 Z24 65)⟩,⟨Z984,(R (R Z5014 u76 76) u106 106),Z984,Z984⟩,⟨(R u40 Z1935 40),Z5580,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z2776 u22 22),(R Z6532 u94 94),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3848,(R Z7279 u82 82),(R u65 Z233 65)⟩,⟨Z1295,(R Z5146 u96 96),Z1295,Z1295⟩,⟨Z2144,(R Z5772 u106 106),Z2144,Z2144⟩,⟨Z2987,(R Z6751 u82 82),Z2987,Z2987⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4746 u76 76),(R Z7476 u116 116),(R (R Z508 u76 76) u106 106)⟩,⟨Z1413,(R (R Z5266 u84 84) u96 96),Z1413,Z1413⟩,⟨(R Z2319 u47 47),(R Z6054 u70 70),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3154 127),Z6883,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4897,(R Z7707 u94 94),(R u15 Z726 15)⟩,⟨(R (R Z1759 u97 97) u106 106),(R (R (R Z5370 u22 22) u86 86) u96 96),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z6252 u94 94),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3317,(R Z7025 u70 70),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,(R Z7176 u82 82),(R u1 Z44 1)⟩,⟨(R Z1071 u86 86),(R (R Z5036 u76 76) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z1973 u70 70) u104 104),Z5650,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R Z2805 u86 86),Z6612,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u15 Z320 15),Z3879,(R Z7321 u94 94),(R u15 Z320 15)⟩,⟨Z1324,Z5171,Z1324,Z1324⟩,⟨Z2189,Z5804,Z2189,Z2189⟩,⟨Z3018,(R Z6776 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4777 u84 84) u106 106),Z7592,(R Z562 u76 76)⟩,⟨Z1492,(R (R Z5292 u84 84) u106 106),Z1492,Z1492⟩,⟨(R u48 Z2349 48),(R Z6102 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3199,(R (R Z6911 u70 70) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4927 u76 76) u84 84),(R (R Z7730 u94 94) u116 116),(R u79 Z752 79)⟩,⟨(R u99 (R Z1817 u97 97) 99),(R (R Z5389 u22 22) u86 86),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2594,Z6292,Z2594,Z2594⟩,⟨Z3373,(R Z7045 u82 82),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3733,(R (R Z7216 u82 82) u94 94),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u88 Z1218 88),(R (R Z5074 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z5717 u96 96),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z2870,Z6682,Z2870,Z2870⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4210 u84 84) u96 96),Z7354,(R u88 Z396 88)⟩,⟨Z1370,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1370,Z1370⟩,⟨Z2245,(R Z5850 u106 106),Z2245,Z2245⟩,⟨Z3071,Z6823,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z622 15),(R Z4815 u96 96),(R (R Z7640 u94 94) u116 116),(R u15 Z622 15)⟩,⟨Z1519,(R (R (R Z5329 u22 22) u86 86) u96 96),Z1519,Z1519⟩,⟨Z2384,Z6156,Z2384,Z2384⟩,⟨(R Z3229 u94 94),(R Z6961 u70 70),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R Z7763 u116 116),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5417 u22 22) u86 86),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2666,Z6412,Z2666,Z2666⟩,⟨Z3463,Z7074,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z174,Z3793,(R (R Z7240 u82 82) u94 94),Z174⟩,⟨Z1265,(R Z5104 u96 96),Z1265,Z1265⟩,⟨Z2109,(R Z5751 u96 96),Z2109,Z2109⟩,⟨(R u113 Z2947 113),(R Z6723 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4310 u22 22) u86 86),Z7422,(R u65 Z452 65)⟩,⟨Z1397,(R (R Z5236 u84 84) u96 96),Z1397,Z1397⟩,⟨Z2262,(R Z5988 u94 94),Z2262,Z2262⟩,⟨Z3113,(R Z6845 u116 116),Z3113,Z3113⟩⟩,⟨⟨Z685,Z4868,Z7678,Z685⟩,⟨Z1629,(R (R Z5351 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u49 Z2515 49),(R Z6212 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),(R (R Z6990 u70 70) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z934,(R Z4981 u76 76),(R Z7841 u116 116),Z934⟩,⟨(R Z1918 u97 97),(R Z5537 u96 96),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u49 Z2718 49),Z6476,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3538,Z7116,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,(R Z7124 u94 94),(R u1 Z5 1)⟩,⟨Z961,(R (R Z4991 u76 76) u96 96),(R Z7846 u116 116),Z961⟩,⟨Z1924,Z5548,Z1924,Z1924⟩,⟨(R u113 Z2733 113),(R Z6494 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3810,(R (R Z7247 u82 82) u94 94),(R (R Z191 u76 76) u84 84)⟩,⟨Z1283,Z5114,Z1283,Z1283⟩,⟨(R (R Z2131 u97 97) u106 106),Z5758,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u113 Z2958 113),(R Z6731 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z474,(R Z4593 u106 106),Z7430,Z474⟩,⟨Z1402,(R Z5245 u84 84),Z1402,Z1402⟩,⟨(R (R Z2292 u76 76) u106 106),Z6016,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3121 u116 116),Z6870,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z691,Z4874,Z7683,Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z6224 u82 82) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),(R Z6997 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,Z7161,(R u65 Z31 65)⟩,⟨(R Z996 u24 24),(R Z5021 u76 76),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u40 Z1940 40),(R Z5606 u96 96),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2782,Z6550,Z2782,Z2782⟩⟩,⟨⟨Z256,Z3861,(R (R Z7284 u82 82) u116 116),Z256⟩,⟨Z1300,Z5152,Z1300,Z1300⟩,⟨Z2149,Z5787,Z2149,Z2149⟩,⟨Z2998,(R Z6758 u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z513 15),(R Z4761 u106 106),Z7568,(R u15 Z513 15)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5274 u84 84),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2330,(R Z6072 u70 70),Z2330,Z2330⟩,⟨(R u127 Z3166 127),(R Z6893 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4911 u76 76),(R Z7719 u94 94),(R (R u15 Z741 15) u47 47)⟩,⟨(R u99 Z1796 99),(R (R (R Z5375 u22 22) u86 86) u106 106),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u49 Z2545 49),Z6270,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3323,(R Z7030 u70 70),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3703,(R Z7184 u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1141,(R Z5045 u76 76),Z1141,Z1141⟩,⟨(R u99 Z2015 99),Z5679,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨(R u127 Z2834 127),Z6654,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3886,Z7338,(R u79 Z340 79)⟩,⟨(R Z1338 u82 82),(R Z5177 u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u99 Z2217 99),Z5816,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u63 Z3037 63),Z6785,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z580,(R (R Z4787 u22 22) u86 86),Z7619,Z580⟩,⟨(R Z1497 u94 94),(R Z5302 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2358,Z6120,Z2358,Z2358⟩,⟨Z3209,(R Z6920 u70 70),Z3209,Z3209⟩⟩,⟨⟨Z758,(R (R Z4934 u76 76) u84 84),(R Z7745 u116 116),Z758⟩,⟨Z1832,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1832,Z1832⟩,⟨(R u113 Z2633 113),Z6310,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3417,(R Z7051 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z146,Z3745,(R Z7226 u82 82),Z146⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5079 u22 22) u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5724 u96 96),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u88 Z2900 88),Z6696,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4259 u22 22) u86 86),Z7361,(R u1 Z423 1)⟩,⟨Z1381,(R (R (R Z5206 u22 22) u84 84) u86 86),Z1381,Z1381⟩,⟨Z2250,Z5890,Z2250,Z2250⟩,⟨Z3087,Z6828,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z648 79),(R Z4850 u96 96),Z7647,(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5337 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2398 u112 112),(R Z6170 u82 82),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3249 127),(R Z6974 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4951 u22 22) u76 76) u86 86),Z7768,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1894,Z5511,Z1894,Z1894⟩,⟨Z2671,(R Z6440 u116 116),Z2671,Z2671⟩,⟨Z3491,Z7102,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3579,Z7131,(R u1 Z12 1)⟩,⟨(R Z967 u84 84),(R (R Z5004 u76 76) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1928 40),Z5556,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2744 113),(R Z6514 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3817,(R Z7253 u82 82),(R u1 Z195 1)⟩,⟨Z1288,Z5135,Z1288,Z1288⟩,⟨Z2137,Z5763,Z2137,Z2137⟩,⟨Z2969,(R Z6737 u94 94),Z2969,Z2969⟩⟩,⟨⟨Z481,(R Z4649 u106 106),(R Z7442 u94 94),Z481⟩,⟨Z1406,(R (R Z5258 u84 84) u96 96),Z1406,Z1406⟩,⟨Z2300,(R Z6030 u70 70),Z2300,Z2300⟩,⟨(R u63 Z3127 63),Z6874,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z710,Z4880,(R Z7689 u94 94),Z710⟩,⟨Z1735,(R (R Z5362 u22 22) u86 86),Z1735,Z1735⟩,⟨(R u113 Z2529 113),(R Z6232 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7011 u70 70),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,Z7166,(R u1 Z37 1)⟩,⟨(R Z1046 u22 22),(R Z5026 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1944,(R Z5618 u106 106),Z1944,Z1944⟩,⟨Z2793,(R Z6560 u116 116),Z2793,Z2793⟩⟩,⟨⟨(R Z270 u22 22),Z3866,(R (R Z7290 u82 82) u116 116),(R Z270 u22 22)⟩,⟨Z1304,Z5160,Z1304,Z1304⟩,⟨Z2153,Z5793,Z2153,Z2153⟩,⟨Z3009,(R Z6762 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z525 15),(R Z4770 u84 84),(R Z7578 u94 94),(R u15 Z525 15)⟩,⟨Z1455,(R (R Z5278 u84 84) u106 106),Z1455,Z1455⟩,⟨Z2341,(R Z6084 u70 70),Z2341,Z2341⟩,⟨Z3189,(R Z6899 u70 70),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z745 79),(R Z4916 u76 76),(R Z7723 u94 94),(R u79 Z745 79)⟩,⟨(R u99 Z1800 99),(R (R Z5381 u22 22) u86 86),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u49 Z2549 49),Z6278,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,(R (R Z7035 u70 70) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R Z7190 u82 82),(R u1 Z91 1)⟩,⟨(R u88 Z1156 88),(R Z5059 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z5706,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u127 Z2846 127),Z6668,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4122 u84 84),Z7342,(R u79 Z346 79)⟩,⟨Z1343,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1343,Z1343⟩,⟨(R u99 Z2224 99),Z5835,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u127 Z3051 127),(R Z6807 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z588,(R (R Z4791 u22 22) u86 86),(R Z7631 u116 116),Z588⟩,⟨Z1504,(R (R Z5315 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u48 Z2362 48),(R Z6128 u94 94),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3217,(R Z6928 u70 70),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4938 u22 22) u76 76) u86 86),(R Z7756 u116 116),(R u15 Z763 15)⟩,⟨(R u40 Z1836 40),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2652,Z6336,Z2652,Z2652⟩,⟨Z3433,Z7058,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z159,Z3760,(R Z7232 u82 82),Z159⟩,⟨Z1247,(R (R Z5083 u22 22) u86 86),Z1247,Z1247⟩,⟨Z2089,(R Z5731 u96 96),Z2089,Z2089⟩,⟨(R u49 Z2921 49),Z6712,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4274 u22 22) u86 86),Z7387,(R u65 Z437 65)⟩,⟨Z1389,(R Z5225 u84 84),Z1389,Z1389⟩,⟨(R u48 Z2254 48),(R Z5942 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3096,(R Z6835 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z659 79),(R Z4858 u96 96),Z7651,(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5341 u22 22) u86 86) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6186 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),(R Z6980 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z885 u22 22),(R Z4970 u76 76),Z7833,(R Z885 u22 22)⟩,⟨Z1901,(R Z5525 u106 106),Z1901,Z1901⟩,⟨(R u49 Z2701 49),(R Z6452 u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3498,(R Z7107 u94 94),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3602,Z7135,(R u65 Z20 65)⟩,⟨Z978,(R (R Z5011 u76 76) u96 96),Z978,Z978⟩,⟨Z1932,(R Z5567 u106 106),Z1932,Z1932⟩,⟨Z2767,(R (R Z6522 u94 94) u116 116),Z2767,Z2767⟩⟩,⟨⟨(R u1 Z206 1),Z3842,(R (R Z7269 u82 82) u116 116),(R u1 Z206 1)⟩,⟨Z1292,(R Z5140 u96 96),Z1292,Z1292⟩,⟨Z2141,(R Z5768 u106 106),Z2141,Z2141⟩,⟨Z2981,Z6746,Z2981,Z2981⟩⟩,⟨⟨Z502,(R (R Z4740 u76 76) u96 96),Z7463,Z502⟩,⟨Z1410,(R (R Z5262 u84 84) u96 96),Z1410,Z1410⟩,⟨Z2313,(R Z6038 u70 70),Z2313,Z2313⟩,⟨(R u127 Z3151 127),Z6880,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4886 u106 106),(R (R Z7694 u94 94) u116 116),(R (R Z721 u70 70) u94 94)⟩,⟨Z1751,(R (R (R (R Z5366 u22 22) u86 86) u96 96) u106 106),Z1751,Z1751⟩,⟨(R u113 Z2534 113),Z6246,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),(R Z7015 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,(R Z7171 u116 116),(R u1 Z41 1)⟩,⟨Z1065,(R Z5033 u76 76),Z1065,Z1065⟩,⟨Z1967,Z5630,Z1967,Z1967⟩,⟨(R Z2802 u86 86),Z6568,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u15 Z309 15),Z3875,(R Z7296 u94 94),(R u15 Z309 15)⟩,⟨Z1308,(R Z5165 u106 106),Z1308,Z1308⟩,⟨Z2157,(R Z5799 u106 106),Z2157,Z2157⟩,⟨(R Z3015 u106 106),Z6773,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4774 u84 84),(R (R Z7585 u94 94) u116 116),(R u79 Z555 79)⟩,⟨Z1471,(R (R Z5285 u84 84) u106 106),Z1471,Z1471⟩,⟨Z2345,(R Z6096 u70 70),Z2345,Z2345⟩,⟨Z3196,(R (R (R Z6906 u70 70) u82 82) u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4923 u76 76) u84 84),(R (R Z7727 u94 94) u116 116),(R u79 Z749 79)⟩,⟨(R u99 (R Z1813 u97 97) 99),(R (R Z5385 u22 22) u86 86),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨(R u113 Z2573 113),Z6286,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3357,(R Z7041 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,(R Z7196 u82 82),(R u65 Z117 65)⟩,⟨(R u88 Z1162 88),(R Z5064 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R (R Z5710 u96 96) u106 106),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u127 Z2852 127),Z6676,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z364,(R (R (R Z4191 u22 22) u84 84) u86 86),(R (R Z7350 u94 94) u116 116),Z364⟩,⟨Z1364,(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),Z1364,Z1364⟩,⟨Z2238,(R Z5842 u106 106),Z2238,Z2238⟩,⟨(R u127 Z3062 127),(R Z6818 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z618,(R (R Z4797 u22 22) u86 86),(R Z7637 u94 94),Z618⟩,⟨Z1512,(R (R Z5326 u22 22) u86 86),Z1512,Z1512⟩,⟨Z2373,Z6148,Z2373,Z2373⟩,⟨(R Z3226 u94 94),(R (R Z6943 u70 70) u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R (R (R Z4942 u22 22) u76 76) u86 86),(R Z7760 u116 116),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u99 Z1848 99),(R (R Z5411 u22 22) u86 86),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2658,Z6404,Z2658,Z2658⟩,⟨Z3452,Z7067,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z164,Z3765,(R Z7236 u82 82),Z164⟩,⟨Z1260,Z5088,Z1260,Z1260⟩,⟨Z2104,(R (R Z5736 u96 96) u106 106),Z2104,Z2104⟩,⟨(R u113 Z2940 113),(R Z6719 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4294 u22 22) u86 86),(R Z7395 u116 116),(R u65 Z447 65)⟩,⟨Z1394,(R Z5229 u84 84),Z1394,Z1394⟩,⟨(R u48 Z2259 48),Z5966,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3107,Z6842,Z3107,Z3107⟩⟩,⟨⟨Z676,Z4863,Z7674,Z676⟩,⟨Z1619,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1619,Z1619⟩,⟨(R u49 Z2509 49),(R Z6194 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),(R (R Z6987 u70 70) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z889 u22 22),(R Z4974 u76 76),Z7838,(R Z889 u22 22)⟩,⟨Z1912,(R Z5534 u96 96),Z1912,Z1912⟩,⟨(R u49 Z2712 49),Z6464,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3521,Z7113,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,Z7151,(R u65 Z25 65)⟩,⟨Z985,(R Z5015 u76 76),Z985,Z985⟩,⟨(R u40 Z1936 40),(R Z5598 u96 96),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2777 u22 22),Z6538,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u65 Z237 65),Z3849,(R (R Z7280 u82 82) u116 116),(R u65 Z237 65)⟩,⟨Z1296,(R Z5147 u96 96),Z1296,Z1296⟩,⟨Z2145,(R Z5773 u106 106),Z2145,Z2145⟩,⟨Z2989,(R Z6752 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4749 u76 76),Z7477,(R (R Z509 u76 76) u106 106)⟩,⟨Z1414,(R (R Z5267 u84 84) u96 96),Z1414,Z1414⟩,⟨Z2326,(R Z6056 u70 70),Z2326,Z2326⟩,⟨(R u127 Z3162 127),(R (R Z6884 u70 70) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4904 u76 76) u84 84),(R Z7708 u94 94),(R u15 Z727 15)⟩,⟨(R (R Z1760 u97 97) u106 106),(R (R (R Z5371 u22 22) u86 86) u96 96),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨Z2541,Z6254,Z2541,Z2541⟩,⟨Z3318,(R Z7026 u70 70),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R (R Z7177 u82 82) u94 94),(R u1 Z45 1)⟩,⟨(R Z1072 u86 86),(R (R Z5037 u76 76) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z5654 u96 96),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2806,Z6616,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z328 79),Z3880,Z7331,(R u79 Z328 79)⟩,⟨Z1330,(R Z5172 u106 106),Z1330,Z1330⟩,⟨(R (R Z2210 u35 35) u47 47),Z5805,(R (R Z2210 u35 35) u47 47),(R (R Z2210 u35 35) u47 47)⟩,⟨(R u63 Z3019 63),Z6777,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z567,(R Z4778 u84 84),Z7593,Z567⟩,⟨Z1493,(R (R Z5293 u84 84) u106 106),Z1493,Z1493⟩,⟨(R u48 Z2350 48),(R Z6104 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3200,(R (R Z6912 u70 70) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4928 u76 76) u84 84),(R (R Z7731 u94 94) u116 116),(R u79 Z753 79)⟩,⟨Z1818,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1818,Z1818⟩,⟨(R u49 Z2595 49),Z6300,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3375,(R Z7047 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R Z7222 u82 82),(R u65 Z128 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5075 u22 22) u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u48 (R u40 Z2045 40) 48),(R (R Z5718 u96 96) u106 106),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u40 Z2871 40),Z6684,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z4226 u84 84) u106 106),Z7356,(R (R Z401 u70 70) u104 104)⟩,⟨Z1371,(R (R (R (R Z5201 u22 22) u84 84) u86 86) u106 106),Z1371,Z1371⟩,⟨Z2246,(R Z5852 u106 106),Z2246,Z2246⟩,⟨Z3073,Z6824,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z634 15),(R Z4819 u106 106),(R Z7641 u94 94),(R u15 Z634 15)⟩,⟨(R Z1521 u22 22),(R (R Z5330 u22 22) u86 86),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2394,(R Z6160 u116 116),Z2394,Z2394⟩,⟨(R u63 Z3233 63),(R (R Z6968 u70 70) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4946 u22 22) u76 76) u86 86),Z7764,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1871,Z5430,Z1871,Z1871⟩,⟨Z2667,Z6420,Z2667,Z2667⟩,⟨Z3465,Z7080,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z180,Z3794,(R (R Z7243 u82 82) u94 94),Z180⟩,⟨Z1267,Z5105,Z1267,Z1267⟩,⟨Z2121,(R Z5752 u96 96),Z2121,Z2121⟩,⟨(R u113 Z2952 113),(R Z6725 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z455,(R Z4378 u96 96),(R Z7423 u94 94),Z455⟩,⟨Z1398,(R Z5237 u84 84),Z1398,Z1398⟩,⟨Z2276,Z5992,Z2276,Z2276⟩,⟨Z3116,Z6847,Z3116,Z3116⟩⟩,⟨⟨Z686,(R Z4869 u106 106),(R Z7679 u116 116),Z686⟩,⟨(R Z1630 u24 24),(R (R (R Z5352 u22 22) u86 86) u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2516 49),(R Z6214 u82 82),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3261 127),(R (R Z6991 u70 70) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z935,(R Z4982 u76 76),Z7842,Z935⟩,⟨(R Z1919 u97 97),(R Z5539 u96 96),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u49 Z2719 49),(R Z6482 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3539,Z7117,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R (R Z7125 u94 94) u116 116),(R u1 Z7 1)⟩,⟨(R Z964 u84 84),(R Z5001 u76 76),(R Z7850 u116 116),(R Z964 u84 84)⟩,⟨(R u40 Z1925 40),Z5551,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2738 113),(R Z6496 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3811,(R Z7249 u82 82),(R (R Z192 u76 76) u84 84)⟩,⟨Z1285,(R Z5127 u96 96),Z1285,Z1285⟩,⟨(R (R Z2133 u97 97) u106 106),Z5759,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z2961,Z6732,Z2961,Z2961⟩⟩,⟨⟨Z475,Z4610,(R Z7431 u116 116),Z475⟩,⟨Z1403,(R (R Z5247 u84 84) u96 96),Z1403,Z1403⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6020 u116 116),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R Z3122 u116 116),(R Z6871 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z694,Z4875,Z7684,Z694⟩,⟨Z1712,(R (R Z5358 u22 22) u86 86),Z1712,Z1712⟩,⟨(R u113 Z2525 113),(R Z6225 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R (R Z6998 u70 70) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3633,Z7162,(R (R u65 Z34 65) u97 97)⟩,⟨Z1023,(R (R Z5022 u76 76) u106 106),Z1023,Z1023⟩,⟨Z1941,Z5609,Z1941,Z1941⟩,⟨Z2787,Z6552,Z2787,Z2787⟩⟩,⟨⟨Z262,Z3862,(R Z7286 u82 82),Z262⟩,⟨Z1301,Z5154,Z1301,Z1301⟩,⟨Z2150,(R Z5789 u106 106),Z2150,Z2150⟩,⟨Z3002,(R Z6759 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z518 15),Z4763,Z7573,(R u15 Z518 15)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5275 u84 84),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2338,(R Z6078 u70 70),Z2338,Z2338⟩,⟨Z3175,(R Z6895 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z742 79),(R Z4912 u76 76),(R (R Z7720 u94 94) u116 116),(R u79 Z742 79)⟩,⟨(R u99 Z1797 99),(R (R Z5376 u22 22) u86 86),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u49 Z2546 49),Z6272,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,(R (R Z7031 u70 70) u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3704,(R (R Z7185 u82 82) u116 116),Z88⟩,⟨Z1142,(R Z5050 u76 76),Z1142,Z1142⟩,⟨(R u99 Z2016 99),Z5686,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R u127 Z2837 127),Z6656,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z3986 u22 22) u86 86),Z7339,(R u79 Z341 79)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5186,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2218,(R Z5817 u106 106),Z2218,Z2218⟩,⟨(R u127 Z3045 127),Z6787,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z581,(R (R (R Z4788 u22 22) u86 86) u96 96),Z7623,Z581⟩,⟨Z1499,(R Z5310 u84 84),Z1499,Z1499⟩,⟨(R u48 Z2359 48),Z6121,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3211,(R (R Z6921 u70 70) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4935 u76 76) u84 84),Z7746,(R u15 Z759 15)⟩,⟨Z1833,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1833,Z1833⟩,⟨(R u113 (R u99 Z2634 99) 113),Z6312,(R u113 (R u99 Z2634 99) 113),(R u113 (R u99 Z2634 99) 113)⟩,⟨Z3418,(R Z7052 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z148,Z3756,(R (R Z7227 u82 82) u94 94),Z148⟩,⟨Z1235,(R (R Z5080 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u40 Z2053 40),(R (R Z5725 u96 96) u106 106),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6700,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4262 u22 22) u86 86),(R Z7374 u116 116),(R u1 Z424 1)⟩,⟨Z1382,(R (R (R Z5207 u22 22) u84 84) u86 86),Z1382,Z1382⟩,⟨Z2251,Z5914,Z2251,Z2251⟩,⟨Z3091,(R Z6829 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z656 79),(R Z4851 u96 96),Z7648,(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5338 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2399 u106 106),(R Z6172 u82 82),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3250 127),(R Z6977 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4966 u76 76),Z7808,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1896,Z5520,Z1896,Z1896⟩,⟨Z2672,Z6444,Z2672,Z2672⟩,⟨Z3493,(R Z7104 u116 116),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,Z7132,(R u1 Z15 1)⟩,⟨Z972,(R (R (R Z5005 u76 76) u96 96) u106 106),Z972,Z972⟩,⟨Z1929,Z5558,Z1929,Z1929⟩,⟨(R u113 Z2745 113),(R Z6516 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3823,(R (R Z7254 u82 82) u116 116),(R u1 Z199 1)⟩,⟨Z1289,Z5136,Z1289,Z1289⟩,⟨Z2138,Z5765,Z2138,Z2138⟩,⟨Z2976,Z6738,Z2976,Z2976⟩⟩,⟨⟨Z483,(R (R Z4734 u76 76) u84 84),Z7445,Z483⟩,⟨Z1407,(R (R Z5259 u84 84) u96 96),Z1407,Z1407⟩,⟨Z2302,(R Z6032 u70 70),Z2302,Z2302⟩,⟨(R u63 Z3128 63),(R Z6875 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4881,(R Z7691 u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1736,(R (R (R Z5363 u22 22) u86 86) u96 96),Z1736,Z1736⟩,⟨(R u113 Z2530 113),Z6234,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),(R Z7012 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R Z7167 u116 116),(R u1 Z38 1)⟩,⟨(R Z1048 u22 22),(R Z5027 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1955,Z5622,Z1955,Z1955⟩,⟨Z2796,Z6562,Z2796,Z2796⟩⟩,⟨⟨(R Z271 u22 22),Z3868,(R (R Z7291 u82 82) u116 116),(R Z271 u22 22)⟩,⟨Z1305,Z5162,Z1305,Z1305⟩,⟨Z2154,Z5794,Z2154,Z2154⟩,⟨(R Z3012 u106 106),(R Z6763 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4771 u84 84),(R Z7582 u94 94),(R u15 Z531 15)⟩,⟨Z1464,(R Z5282 u84 84),Z1464,Z1464⟩,⟨Z2342,(R Z6088 u70 70),Z2342,Z2342⟩,⟨Z3190,(R Z6900 u70 70),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z746 79),(R Z4918 u76 76),(R (R Z7724 u94 94) u116 116),(R u79 Z746 79)⟩,⟨(R u99 Z1808 99),(R (R Z5382 u22 22) u86 86),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u49 Z2550 49),Z6280,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3351,(R Z7036 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,(R (R Z7191 u82 82) u94 94),(R u1 Z100 1)⟩,⟨(R u88 Z1158 88),(R Z5061 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z2036 40),Z5707,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u127 Z2847 127),Z6670,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z349,(R (R Z4126 u22 22) u86 86),(R Z7343 u94 94),Z349⟩,⟨Z1355,(R (R (R Z5194 u22 22) u84 84) u86 86),Z1355,Z1355⟩,⟨Z2225,Z5836,Z2225,Z2225⟩,⟨(R u127 Z3056 127),Z6808,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z589,(R (R (R Z4792 u22 22) u86 86) u106 106),Z7632,Z589⟩,⟨Z1506,(R (R (R Z5316 u22 22) u86 86) u96 96),Z1506,Z1506⟩,⟨(R u48 Z2363 48),Z6130,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3220,(R (R Z6929 u70 70) u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4939 u22 22) u76 76) u86 86),Z7757,(R u15 Z764 15)⟩,⟨(R u40 Z1837 40),(R (R Z5405 u22 22) u86 86),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2655,(R Z6340 u116 116),Z2655,Z2655⟩,⟨Z3434,Z7062,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z160,Z3762,(R Z7233 u82 82),Z160⟩,⟨Z1248,(R (R Z5085 u22 22) u86 86),Z1248,Z1248⟩,⟨Z2095,(R (R Z5732 u96 96) u106 106),Z2095,Z2095⟩,⟨(R u49 Z2926 49),(R Z6713 u70 70),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4278 u22 22) u86 86),Z7388,(R u65 Z440 65)⟩,⟨Z1390,(R Z5226 u84 84),Z1390,Z1390⟩,⟨(R u48 Z2255 48),(R Z5956 u70 70),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3097,(R (R Z6836 u94 94) u116 116),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z660 79),Z4859,Z7662,(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5342 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6188 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),(R Z6981 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z886 u22 22),(R Z4971 u76 76),Z7835,(R Z886 u22 22)⟩,⟨Z1905,Z5531,Z1905,Z1905⟩,⟨(R u49 Z2705 49),Z6454,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3510,Z7108,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,Z7136,(R u65 Z21 65)⟩,⟨Z979,(R Z5012 u76 76),Z979,Z979⟩,⟨Z1933,(R Z5569 u106 106),Z1933,Z1933⟩,⟨Z2774,(R (R Z6524 u94 94) u116 116),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z213 1),Z3843,(R Z7271 u82 82),(R u1 Z213 1)⟩,⟨Z1293,(R (R Z5141 u96 96) u106 106),Z1293,Z1293⟩,⟨Z2142,(R Z5769 u106 106),Z2142,Z2142⟩,⟨Z2984,Z6747,Z2984,Z2984⟩⟩,⟨⟨(R Z506 u76 76),(R Z4742 u76 76),(R Z7465 u116 116),(R Z506 u76 76)⟩,⟨Z1411,(R (R Z5263 u84 84) u96 96),Z1411,Z1411⟩,⟨(R Z2316 u47 47),(R Z6040 u70 70),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3152 127),(R Z6881 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4888 u106 106),(R Z7695 u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1754,(R (R (R Z5367 u22 22) u86 86) u96 96),Z1754,Z1754⟩,⟨(R u113 Z2536 113),Z6248,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3295 127),(R Z7022 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,Z7172,(R u1 Z42 1)⟩,⟨Z1069,(R Z5034 u76 76),Z1069,Z1069⟩,⟨(R Z1971 u104 104),(R Z5633 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2803 u86 86),Z6608,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u15 Z315 15),Z3876,Z7299,(R u15 Z315 15)⟩,⟨Z1317,Z5166,Z1317,Z1317⟩,⟨Z2159,(R Z5800 u106 106),Z2159,Z2159⟩,⟨(R Z3016 u106 106),Z6774,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4775 u84 84),(R Z7586 u94 94),(R u79 Z556 79)⟩,⟨Z1490,(R Z5289 u84 84),Z1490,Z1490⟩,⟨Z2347,(R Z6098 u70 70),Z2347,Z2347⟩,⟨Z3197,(R (R Z6907 u70 70) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4924 u76 76) u84 84),(R Z7728 u94 94),(R u79 Z750 79)⟩,⟨(R u99 (R Z1814 u97 97) 99),(R (R Z5387 u22 22) u86 86),(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨(R u113 Z2575 113),Z6288,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3359,(R (R Z7042 u82 82) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3719,(R Z7201 u82 82),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1167,(R (R Z5066 u84 84) u106 106),Z1167,Z1167⟩,⟨(R u40 Z2040 40),(R Z5714 u96 96),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2855,(R Z6678 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u40 Z366 40),(R Z4202 u84 84),(R Z7351 u94 94),(R u40 Z366 40)⟩,⟨Z1366,(R (R (R Z5198 u22 22) u84 84) u86 86),Z1366,Z1366⟩,⟨Z2242,(R Z5845 u106 106),Z2242,Z2242⟩,⟨(R u127 Z3063 127),Z6819,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4798 u22 22) u86 86),(R Z7638 u94 94),(R u15 Z620 15)⟩,⟨Z1513,(R (R Z5327 u22 22) u86 86),Z1513,Z1513⟩,⟨Z2382,Z6150,Z2382,Z2382⟩,⟨(R Z3227 u94 94),(R Z6959 u70 70),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R (R Z4943 u22 22) u76 76) u86 86),Z7761,(R u48 (R u15 Z768 15) 48)⟩,⟨(R u99 Z1853 99),(R (R Z5415 u22 22) u86 86),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2664,(R Z6408 u94 94),Z2664,Z2664⟩,⟨Z3456,Z7070,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z165,Z3773,(R Z7237 u82 82),Z165⟩,⟨Z1262,Z5102,Z1262,Z1262⟩,⟨Z2107,(R (R Z5737 u96 96) u106 106),Z2107,Z2107⟩,⟨(R u113 Z2943 113),(R (R Z6720 u70 70) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4302 u22 22) u86 86),(R Z7396 u116 116),(R u65 Z449 65)⟩,⟨Z1395,(R Z5232 u84 84),Z1395,Z1395⟩,⟨(R u48 Z2260 48),Z5968,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3109,Z6843,Z3109,Z3109⟩⟩,⟨⟨Z680,Z4865,(R Z7675 u116 116),Z680⟩,⟨(R Z1627 u24 24),(R (R Z5349 u22 22) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2510 49),(R Z6196 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),(R (R Z6988 u70 70) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z917,(R Z4976 u76 76),Z7839,Z917⟩,⟨Z1913,(R (R Z5535 u96 96) u106 106),Z1913,Z1913⟩,⟨(R u49 Z2713 49),Z6472,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3524,Z7114,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,Z7158,(R u65 Z26 65)⟩,⟨Z986,(R Z5018 u76 76),Z986,Z986⟩,⟨(R u40 Z1937 40),(R Z5599 u96 96),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2778 u22 22),Z6540,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z238 65),Z3854,(R Z7281 u82 82),(R u65 Z238 65)⟩,⟨Z1297,Z5148,Z1297,Z1297⟩,⟨Z2146,Z5777,Z2146,Z2146⟩,⟨Z2990,(R (R Z6753 u82 82) u94 94),Z2990,Z2990⟩⟩,⟨⟨(R Z510 u106 106),(R Z4750 u76 76),Z7479,(R Z510 u106 106)⟩,⟨Z1424,(R Z5268 u84 84),Z1424,Z1424⟩,⟨Z2327,(R (R Z6060 u70 70) u94 94),Z2327,Z2327⟩,⟨(R u127 Z3163 127),(R Z6889 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4905 u22 22) u76 76) u86 86),(R (R Z7709 u94 94) u116 116),(R u15 Z731 15)⟩,⟨(R Z1761 u97 97),(R (R (R Z5372 u22 22) u86 86) u96 96),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2542 49),Z6256,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,(R Z7027 u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3697,(R Z7178 u82 82),(R u65 Z63 65)⟩,⟨(R Z1074 u86 86),(R (R Z5039 u76 76) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z5655 u96 96),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u63 Z2815 63),(R Z6620 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3881,(R Z7332 u94 94),(R u79 Z331 79)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5173 u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R (R Z2211 u35 35) u47 47),Z5808,(R (R Z2211 u35 35) u47 47),(R (R Z2211 u35 35) u47 47)⟩,⟨(R u63 Z3024 63),Z6778,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z568,(R Z4782 u84 84),Z7596,Z568⟩,⟨(R Z1494 u94 94),(R (R Z5295 u84 84) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u48 Z2351 48),Z6106,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3201,(R (R (R Z6914 u70 70) u82 82) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4929 u76 76) u84 84),(R Z7732 u94 94),(R u79 Z754 79)⟩,⟨(R u40 Z1829 40),(R (R Z5394 u22 22) u86 86),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2596 49),Z6301,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3378,(R Z7048 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3737,(R Z7223 u82 82),(R u99 (R u65 Z129 65) 99)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5076 u22 22) u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5720 u96 96),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u40 Z2873 40),Z6686,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨Z406,(R Z4246 u84 84),Z7357,Z406⟩,⟨Z1375,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1375,Z1375⟩,⟨(R u48 Z2247 48),Z5855,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3082,Z6825,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z645 79),(R Z4827 u96 96),(R Z7642 u94 94),(R u79 Z645 79)⟩,⟨(R Z1522 u22 22),(R (R Z5331 u22 22) u86 86),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6161,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3237 63),(R Z6970 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4947 u22 22) u76 76) u86 86),Z7765,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1873,Z5453,Z1873,Z1873⟩,⟨Z2668,Z6430,Z2668,Z2668⟩,⟨Z3467,Z7081,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3795,(R (R Z7244 u82 82) u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨Z1268,Z5106,Z1268,Z1268⟩,⟨Z2122,Z5753,Z2122,Z2122⟩,⟨(R u113 Z2953 113),(R Z6726 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z459,Z4419,Z7424,Z459⟩,⟨Z1399,(R Z5238 u84 84),Z1399,Z1399⟩,⟨(R (R Z2289 u106 106) u112 112),Z6000,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R Z3118 u116 116),Z6858,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z688,Z4870,Z7680,Z688⟩,⟨(R Z1631 u24 24),(R (R Z5353 u22 22) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2517 49),(R Z6216 u82 82),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3263 127),(R Z6993 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z940,(R Z4983 u76 76),(R Z7843 u116 116),Z940⟩,⟨(R Z1920 u97 97),(R Z5541 u96 96),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u113 Z2727 113),(R Z6484 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3542,(R Z7118 u94 94),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R Z7126 u94 94),(R u1 Z8 1)⟩,⟨(R Z965 u84 84),(R (R Z5002 u76 76) u96 96),(R Z7852 u116 116),(R Z965 u84 84)⟩,⟨(R u40 Z1926 40),(R Z5552 u106 106),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2739 113),(R Z6504 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3813,(R Z7251 u82 82),(R (R Z193 u76 76) u84 84)⟩,⟨Z1286,Z5129,Z1286,Z1286⟩,⟨(R (R Z2134 u97 97) u106 106),Z5760,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z2965,Z6733,Z2965,Z2965⟩⟩,⟨⟨Z478,Z4611,Z7432,Z478⟩,⟨Z1404,(R (R Z5251 u84 84) u106 106),Z1404,Z1404⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6024,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R Z3123 u116 116),Z6872,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z695,(R Z4876 u106 106),(R Z7685 u116 116),Z695⟩,⟨Z1733,(R (R Z5360 u22 22) u86 86),Z1733,Z1733⟩,⟨(R u113 Z2526 113),(R Z6228 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z6999 u70 70),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨Z35,Z3635,Z7163,Z35⟩,⟨Z1038,(R Z5023 u76 76),Z1038,Z1038⟩,⟨Z1942,Z5614,Z1942,Z1942⟩,⟨Z2790,Z6556,Z2790,Z2790⟩⟩,⟨⟨(R Z268 u22 22),Z3863,(R (R Z7287 u82 82) u116 116),(R Z268 u22 22)⟩,⟨Z1302,Z5156,Z1302,Z1302⟩,⟨Z2151,Z5790,Z2151,Z2151⟩,⟨Z3004,(R Z6760 u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z519 15),Z4767,(R Z7575 u116 116),(R u15 Z519 15)⟩,⟨Z1447,(R Z5276 u84 84),Z1447,Z1447⟩,⟨Z2339,(R Z6080 u70 70),Z2339,Z2339⟩,⟨Z3177,(R Z6896 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z743 79),(R Z4913 u76 76),(R Z7721 u94 94),(R u79 Z743 79)⟩,⟨(R u99 Z1798 99),(R (R Z5379 u22 22) u86 86),(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨(R u49 Z2547 49),Z6274,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,(R Z7032 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3706,(R Z7186 u82 82),(R u1 Z89 1)⟩,⟨(R Z1153 u24 24),(R Z5054 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2027 u104 104),(R Z5691 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2840 127),Z6660,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4054 u76 76) u84 84),(R Z7340 u116 116),(R u79 Z343 79)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5191,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2219,(R Z5818 u106 106),Z2219,Z2219⟩,⟨(R u127 Z3049 127),Z6788,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z585,(R (R Z4789 u22 22) u86 86),Z7626,Z585⟩,⟨Z1501,(R (R Z5313 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u48 Z2360 48),Z6122,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3214,(R Z6922 u70 70),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4936 u76 76) u84 84),Z7754,(R u15 Z761 15)⟩,⟨Z1834,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1834,Z1834⟩,⟨(R u113 Z2635 113),Z6318,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3420,Z7056,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z150,Z3758,(R Z7228 u82 82),Z150⟩,⟨Z1236,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1236,Z1236⟩,⟨Z2083,(R Z5729 u96 96),Z2083,Z2083⟩,⟨Z2912,(R Z6704 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4266 u22 22) u86 86),(R Z7385 u116 116),(R u1 Z426 1)⟩,⟨Z1387,(R Z5222 u84 84),Z1387,Z1387⟩,⟨Z2252,Z5922,Z2252,Z2252⟩,⟨Z3094,(R Z6833 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4852 u96 96) u106 106),(R Z7649 u116 116),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5339 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6176 u82 82),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3251 127),(R Z6978 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4968 u76 76) u96 96),Z7813,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1899,(R Z5521 u96 96),Z1899,Z1899⟩,⟨Z2673,Z6446,Z2673,Z2673⟩,⟨Z3495,Z7105,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z7133,(R u1 Z18 1)⟩,⟨Z973,(R (R Z5009 u76 76) u96 96),Z973,Z973⟩,⟨Z1930,Z5563,Z1930,Z1930⟩,⟨Z2750,(R Z6520 u94 94),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z200 1),Z3830,(R Z7255 u82 82),(R u1 Z200 1)⟩,⟨Z1290,Z5137,Z1290,Z1290⟩,⟨Z2139,Z5766,Z2139,Z2139⟩,⟨Z2977,Z6742,Z2977,Z2977⟩⟩,⟨⟨Z484,(R (R (R Z4735 u22 22) u76 76) u86 86),Z7448,Z484⟩,⟨Z1408,(R (R Z5260 u84 84) u96 96),Z1408,Z1408⟩,⟨Z2303,(R (R Z6034 u70 70) u82 82),Z2303,Z2303⟩,⟨(R u63 Z3138 63),Z6876,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4883 u106 106),(R Z7692 u94 94),(R Z719 u70 70)⟩,⟨Z1737,(R (R (R Z5364 u22 22) u86 86) u96 96),Z1737,Z1737⟩,⟨(R u113 Z2531 113),Z6242,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7013 u70 70) u116 116),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,Z7169,(R u1 Z39 1)⟩,⟨Z1063,(R (R Z5029 u76 76) u106 106),Z1063,Z1063⟩,⟨Z1956,(R Z5625 u106 106),Z1956,Z1956⟩,⟨Z2800,Z6564,Z2800,Z2800⟩⟩,⟨⟨(R Z272 u22 22),Z3873,(R Z7292 u82 82),(R Z272 u22 22)⟩,⟨Z1306,Z5163,Z1306,Z1306⟩,⟨Z2155,(R Z5796 u106 106),Z2155,Z2155⟩,⟨Z3013,Z6767,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z550 79),(R Z4772 u84 84),(R Z7583 u94 94),(R u79 Z550 79)⟩,⟨Z1465,(R Z5283 u84 84),Z1465,Z1465⟩,⟨Z2343,(R (R Z6090 u70 70) u116 116),Z2343,Z2343⟩,⟨Z3194,(R (R Z6901 u70 70) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z747 79),(R Z4920 u76 76),(R Z7725 u94 94),(R u79 Z747 79)⟩,⟨(R u99 Z1809 99),(R (R (R Z5383 u22 22) u86 86) u106 106),(R u99 Z1809 99),(R u99 Z1809 99)⟩,⟨(R u49 Z2551 49),(R Z6282 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3352,(R Z7037 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3715,(R Z7192 u82 82),(R u65 Z115 65)⟩,⟨(R u88 Z1159 88),(R (R Z5062 u84 84) u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z2037 40),(R Z5708 u96 96),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u127 Z2849 127),Z6672,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,(R (R (R Z4189 u22 22) u84 84) u86 86),(R Z7348 u94 94),Z353⟩,⟨Z1356,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1356,Z1356⟩,⟨(R u99 Z2230 99),(R Z5838 u106 106),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u127 Z3057 127),Z6813,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z590,(R (R Z4793 u22 22) u86 86),(R Z7633 u94 94),Z590⟩,⟨Z1507,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1507,Z1507⟩,⟨(R u48 Z2364 48),Z6132,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3224,(R Z6938 u70 70),Z3224,Z3224⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R (R Z4940 u22 22) u76 76) u86 86),Z7758,(R u48 (R u15 Z765 15) 48)⟩,⟨Z1838,(R (R Z5407 u22 22) u86 86),Z1838,Z1838⟩,⟨Z2656,Z6344,Z2656,Z2656⟩,⟨Z3437,(R Z7065 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z161,Z3763,(R Z7234 u82 82),Z161⟩,⟨Z1257,(R (R Z5086 u22 22) u86 86),Z1257,Z1257⟩,⟨Z2096,(R (R Z5733 u96 96) u106 106),Z2096,Z2096⟩,⟨(R u49 Z2930 49),(R (R Z6714 u70 70) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4282 u22 22) u86 86),(R Z7389 u116 116),(R u65 Z441 65)⟩,⟨Z1392,(R Z5227 u84 84),Z1392,Z1392⟩,⟨Z2256,Z5960,Z2256,Z2256⟩,⟨Z3100,(R Z6837 u94 94),Z3100,Z3100⟩⟩,⟨⟨Z669,Z4860,(R Z7664 u116 116),Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5343 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R (R Z6190 u82 82) u94 94),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u127 Z3255 127),(R (R Z6982 u70 70) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4972 u76 76) u106 106),Z7836,(R Z887 u22 22)⟩,⟨Z1906,(R Z5532 u96 96),Z1906,Z1906⟩,⟨(R u49 Z2706 49),Z6456,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3512,Z7110,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R Z7149 u116 116),(R u65 Z22 65)⟩,⟨Z980,(R Z5013 u76 76),Z980,Z980⟩,⟨Z1934,(R Z5571 u106 106),Z1934,Z1934⟩,⟨(R Z2775 u22 22),(R Z6528 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,(R Z7278 u82 82),(R u65 Z232 65)⟩,⟨Z1294,(R Z5145 u96 96),Z1294,Z1294⟩,⟨Z2143,(R Z5771 u106 106),Z2143,Z2143⟩,⟨Z2986,(R Z6748 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4744 u76 76) u106 106),Z7475,(R (R Z507 u76 76) u106 106)⟩,⟨Z1412,(R (R Z5265 u84 84) u96 96),Z1412,Z1412⟩,⟨(R Z2318 u47 47),(R Z6052 u70 70),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3153 127),(R Z6882 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4895,(R Z7696 u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1757,(R (R (R Z5368 u22 22) u86 86) u96 96),Z1757,Z1757⟩,⟨(R u113 Z2538 113),(R Z6250 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z7024 u70 70) u116 116),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,(R Z7175 u82 82),(R u1 Z43 1)⟩,⟨(R Z1070 u86 86),(R Z5035 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5640,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R Z2804 u86 86),Z6610,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u15 Z318 15),Z3878,Z7320,(R u15 Z318 15)⟩,⟨Z1318,Z5169,Z1318,Z1318⟩,⟨Z2162,(R Z5801 u106 106),Z2162,Z2162⟩,⟨(R Z3017 u106 106),Z6775,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4776 u84 84),(R Z7587 u94 94),(R u79 Z557 79)⟩,⟨Z1491,(R Z5290 u84 84),Z1491,Z1491⟩,⟨Z2348,(R Z6100 u70 70),Z2348,Z2348⟩,⟨Z3198,(R (R Z6909 u70 70) u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4926 u76 76) u84 84) u96 96),(R Z7729 u94 94),(R u79 Z751 79)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z5388 u22 22) u86 86),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6290,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3372,(R Z7043 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R Z7215 u82 82),(R u65 Z126 65)⟩,⟨Z1181,(R Z5072 u84 84),Z1181,Z1181⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z5715 u96 96),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨Z2859,(R Z6680 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u88 Z385 88),(R Z4206 u84 84),(R Z7352 u94 94),(R u88 Z385 88)⟩,⟨Z1369,(R (R (R Z5199 u22 22) u84 84) u86 86),Z1369,Z1369⟩,⟨(R u48 Z2243 48),(R Z5846 u106 106),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3068,Z6821,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z621 15),Z4813,(R Z7639 u94 94),(R u15 Z621 15)⟩,⟨Z1516,(R (R Z5328 u22 22) u86 86),Z1516,Z1516⟩,⟨Z2383,Z6152,Z2383,Z2383⟩,⟨(R Z3228 u94 94),(R (R Z6960 u70 70) u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z4944 u22 22) u76 76) u86 86),Z7762,(R u79 Z786 79)⟩,⟨Z1859,(R (R Z5416 u22 22) u86 86),Z1859,Z1859⟩,⟨Z2665,Z6410,Z2665,Z2665⟩,⟨Z3460,(R Z7071 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z167,Z3774,(R (R Z7238 u82 82) u94 94),Z167⟩,⟨Z1264,Z5103,Z1264,Z1264⟩,⟨Z2108,(R Z5750 u96 96),Z2108,Z2108⟩,⟨(R u113 Z2946 113),(R Z6721 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4306 u22 22) u86 86),Z7415,(R u65 Z450 65)⟩,⟨Z1396,(R Z5234 u84 84),Z1396,Z1396⟩,⟨(R u48 Z2261 48),Z5984,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3110,Z6844,Z3110,Z3110⟩⟩,⟨⟨Z682,Z4867,Z7677,Z682⟩,⟨(R Z1628 u24 24),(R (R Z5350 u22 22) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2514 49),(R Z6204 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),(R (R (R Z6989 u70 70) u94 94) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z922,(R (R Z4980 u76 76) u96 96),(R Z7840 u116 116),Z922⟩,⟨Z1917,(R Z5536 u96 96),Z1917,Z1917⟩,⟨(R u49 Z2717 49),Z6474,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3536,(R Z7115 u116 116),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,Z7159,(R u65 Z28 65)⟩,⟨Z990,(R Z5019 u76 76),Z990,Z990⟩,⟨(R u40 Z1938 40),(R Z5600 u96 96),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R Z2779 u22 22),Z6546,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R Z7282 u82 82),(R u65 Z239 65)⟩,⟨Z1298,Z5149,Z1298,Z1298⟩,⟨Z2147,Z5780,Z2147,Z2147⟩,⟨Z2992,(R Z6754 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4751 u84 84),(R Z7487 u116 116),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5269 u84 84),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2328,(R Z6062 u70 70),Z2328,Z2328⟩,⟨(R u127 Z3164 127),(R (R Z6890 u70 70) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4909 u76 76),(R Z7710 u94 94),(R u15 Z732 15)⟩,⟨(R (R Z1762 u97 97) u106 106),(R (R Z5373 u22 22) u86 86),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u49 Z2543 49),Z6262,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3321,(R (R Z7028 u70 70) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3699,(R Z7180 u82 82),(R u65 Z65 65)⟩,⟨Z1075,(R (R Z5040 u76 76) u106 106),Z1075,Z1075⟩,⟨Z1977,(R Z5660 u96 96),Z1977,Z1977⟩,⟨(R u63 Z2824 63),Z6624,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3883,Z7333,(R u79 Z334 79)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5175 u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2212 u47 47),Z5814,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 Z3025 63),Z6781,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z569,(R Z4783 u84 84),Z7611,Z569⟩,⟨(R Z1495 u94 94),(R (R Z5296 u84 84) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u48 Z2352 48),Z6108,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3203,(R (R Z6915 u70 70) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4930 u76 76) u84 84) u106 106),Z7743,(R u79 Z755 79)⟩,⟨(R u40 Z1830 40),(R (R Z5395 u22 22) u86 86),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2598 49),Z6302,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,(R Z7049 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3739,(R (R Z7224 u82 82) u116 116),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z5077 u22 22) u86 86) u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5722 u96 96),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R Z2881 u24 24),Z6688,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4254 u22 22) u86 86),Z7358,(R u1 Z414 1)⟩,⟨Z1376,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1376,Z1376⟩,⟨(R u48 Z2248 48),Z5882,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3085,(R Z6826 u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z646 79),(R Z4831 u106 106),Z7644,(R u79 Z646 79)⟩,⟨(R Z1525 u22 22),(R (R (R Z5333 u22 22) u86 86) u106 106),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6164,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z6971 u70 70) u94 94),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4949 u22 22) u76 76) u86 86),(R Z7766 u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1885,Z5509,Z1885,Z1885⟩,⟨Z2669,Z6432,Z2669,Z2669⟩,⟨Z3488,Z7095,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3799,(R (R (R Z7245 u82 82) u94 94) u116 116),(R Z189 u76 76)⟩,⟨Z1277,(R Z5108 u106 106),Z1277,Z1277⟩,⟨Z2125,(R Z5754 u106 106),Z2125,Z2125⟩,⟨(R u113 Z2955 113),(R (R Z6728 u70 70) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z471,Z4558,Z7426,Z471⟩,⟨Z1400,(R Z5239 u84 84),Z1400,Z1400⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6008,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R Z3119 u116 116),(R Z6860 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z689,Z4871,Z7681,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5354 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),(R Z6220 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),(R Z6995 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z941,(R Z4988 u76 76),Z7844,Z941⟩,⟨(R Z1922 u97 97),Z5543,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u113 Z2731 113),Z6488,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3553,(R Z7120 u94 94),Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37506 ok37506)
