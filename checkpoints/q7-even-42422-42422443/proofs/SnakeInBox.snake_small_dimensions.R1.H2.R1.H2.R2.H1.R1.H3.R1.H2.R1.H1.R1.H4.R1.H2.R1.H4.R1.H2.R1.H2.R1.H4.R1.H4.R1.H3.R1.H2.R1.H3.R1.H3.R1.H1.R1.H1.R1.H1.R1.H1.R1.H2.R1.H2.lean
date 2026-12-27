import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s30634 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 57349) (lf 57349)) (node (lf 1008911880453062800) (lf 12482723864) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 120410953375891) (lf 1117015861212676192) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255348851) (lf 972880879511109670) (lf 8255348851) (lf 8255348851))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 10469670940) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526426865689) (lf 107764957872184) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643749955258445950943288) (lf 852024) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15944596496403) (lf 13423108168) (lf 15944596496403) (lf 15944596496403)) (node (lf 1423172670715281436) (lf 131954281152576) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1843297) (lf 1099008066416705644) (lf 1843297) (lf 1843297)) (node (lf 8658067521) (lf 9002956974950468698186) (lf 8658067521) (lf 8658067521))) (node (node (lf 86322065875085) (lf 113260637421646) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 131953475846228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 7969939277134040809492) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3244331))) (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 100067638165528) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 1098983321835044876) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867123) (lf 16375513126) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537279629) (lf 107212048072720) (lf 10537279629) (lf 10537279629)) (node (lf 65424767508503) (lf 1080962877085319196) (lf 65424767508503) (lf 65424767508503)) (node (lf 136354476007624) (lf 891820491177246788) (lf 136354476007624) (lf 136354476007624)) (node (lf 8255135803) (lf 120958896275516) (lf 8255135803) (lf 8255135803))) (node (node (lf 810733704834072708) (lf 16643981379) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1581247) (lf 15033172052) (lf 1581247) (lf 1581247)) (node (lf 876647) (lf 111060070252556) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 8117540285406610391122) (lf 3219847) (lf 3219847))) (node (node (lf 6936696433977169445004) (lf 1080987068958376032) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175328513094792527882) (lf 8265105215404137693238) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726059) (lf 972875381952888868) (lf 15906726059) (lf 15906726059)) (lf 3473723))) (node (node (node (lf 1220741) (lf 3178861) (lf 1220741) (lf 1220741)) (node (lf 61026049810471) (lf 1116992771199516696) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511432038939215151126) (lf 1564708) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134706416615604) (lf 9003001993354556440618) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 11745222791) (lf 123158389325848) (lf 11745222791) (lf 11745222791)) (node (lf 1405158271937331224) (lf 12215287862) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9224371956933029675210) (lf 13556768842) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 111063828348996) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 31338296188949) (lf 107214598996022) (lf 31338296188949) (lf 31338296188949)) (node (lf 1614019) (lf 16644014200) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 9932423188) (lf 1925315) (lf 1925315)) (lf 3490065)) (node (node (lf 86441664369572614215221262) (lf 100065222246416) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15906463885) (lf 9150666030031676768320) (lf 15906463885) (lf 15906463885)) (node (lf 16175177963) (lf 945863679390810148) (lf 16175177963) (lf 16175177963)) (lf 3227973))) (node (node (node (lf 1646727) (lf 3342709) (lf 1646727) (lf 1646727)) (node (lf 131954281660560) (lf 136347495596056) (lf 131954281660560) (lf 131954281660560)) (node (lf 1777753) (lf 891806191083634730) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 12616958008) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 1008895937198424092) (lf 1204243) (lf 1204243)) (node (lf 103916399583387) (lf 123157516910646) (lf 103916399583387) (lf 103916399583387)) (node (lf 12839492374438441861204) (lf 15838576735) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105591) (lf 1062957271447568452) (lf 2105591) (lf 2105591))) (node (node (lf 14698111123) (lf 927848738104918074) (lf 14698111123) (lf 14698111123)) (node (lf 98530627489893313900199942) (lf 102266661994554) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443613413) (lf 107762072190996) (lf 16443613413) (lf 16443613413)) (lf 3359007)) (node (node (lf 2214830105) (lf 819734302656217104) (lf 2214830105) (lf 2214830105)) (node (lf 131405532717255) (lf 1008919572671791182) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 115455700910116) (lf 16040943823) (lf 16040943823)) (lf 3342667)))) (node (node (node (node (lf 90119) (lf 3359067) (lf 90119) (lf 90119)) (node (lf 417827) (lf 688152) (lf 417827) (lf 417827)) (node (lf 1089988771729391762) (lf 860280996711710732) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255332435) (lf 945863679390810150) (lf 8255332435) (lf 8255332435))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859460787) (lf 131951865233436) (lf 134702859460787) (lf 134702859460787)) (node (lf 66526426767385) (lf 1564728) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643749955257345633878072) (lf 990907372917112888) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 46730922074117) (lf 1597524) (lf 46730922074117) (lf 46730922074117)) (node (lf 106115557187741) (lf 117661166649416) (lf 106115557187741) (lf 106115557187741)) (node (lf 12987084341976450695200) (lf 76969572335628) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 129756465823826) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506572230797) (lf 123158389325908) (lf 121506572230797) (lf 121506572230797)) (node (lf 57730333745223) (lf 119858848039002) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196226605860028488) (lf 8117540251321749930004) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3195187))) (node (node (node (lf 1597579) (lf 3539297) (lf 1597579) (lf 1597579)) (node (lf 10994736881380318601250) (lf 12080283672) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 64327403610181) (lf 860290892853379092) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306045013) (lf 97867943788586) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1140973579) (lf 107212048400400) (lf 1140973579) (lf 1140973579)) (node (lf 65424633159703) (lf 100067235512366) (lf 65424633159703) (lf 65424633159703)) (node (lf 50033349713947) (lf 13154115652) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846250171) (lf 7969939299124273365052) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677910023) (lf 107214464729134) (lf 1677910023) (lf 1677910023)) (node (lf 1581121) (lf 123159664394326) (lf 1581121) (lf 1581121)) (node (lf 942147) (lf 9396092940) (lf 942147) (lf 942147)) (node (lf 3293443) (lf 1098993765584797778) (lf 3293443) (lf 3293443))) (node (node (lf 8117414155484147122316) (lf 702640708586242064) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15772278987) (lf 1116994970223018042) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 118753161838628) (lf 16846250155) (lf 16846250155)) (lf 3277117))) (node (node (node (lf 13221666949) (lf 3342701) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 1008911876090232856) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748119) (lf 129757338239012) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147495) (lf 107764085456946) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 13087506460) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 13825900622) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 14966997074) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 13154189380) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84628054252200188107210772) (lf 123158390014048) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1613893) (lf 837765196524503086) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 93468420816916) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293461)) (node (node (lf 1564833) (lf 9664364560) (lf 1564833) (lf 1564833)) (node (lf 15906611341) (lf 981894675970031688) (lf 15906611341) (lf 15906611341)) (node (lf 7584211051) (lf 1062957271447273508) (lf 7584211051) (lf 7584211051)) (lf 3162439))) (node (node (node (lf 109960827551876) (lf 3449251) (lf 109960827551876) (lf 109960827551876)) (node (lf 11289920813158002606098) (lf 117656066375704) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 48934106603545) (lf 945860936517435434) (lf 48934106603545) (lf 48934106603545)) (node (lf 2039929) (lf 103361072824376) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 11677319203) (lf 5570453523) (lf 5570453523)) (node (lf 138001260109979) (lf 105565599039546) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709890977949) (lf 16376389748) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056439) (lf 118760544075846) (lf 2056439) (lf 2056439))) (node (node (lf 8043618171440365453450) (lf 107214866972730) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118211393167559) (lf 981890283963367488) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 882786897804951572) (lf 1892455) (lf 1892455)) (lf 3178789)) (node (node (lf 2214797329) (lf 9150449830861283524624) (lf 2214797329) (lf 2214797329)) (node (lf 1071978770998050958) (lf 981902372551442516) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040714415) (lf 1098997064119549988) (lf 16040714415) (lf 16040714415)) (lf 3490127)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178845) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 160535408844834) (lf 16107044888) (lf 160535408844834) (lf 160535408844834)) (node (lf 48933972369477) (lf 891817738975625228) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662547) (lf 972886377069330470) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887580933094851559428) (lf 13087408144) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 134153036538034) (lf 783712105391308828) (lf 134153036538034) (lf 134153036538034)) (node (lf 136904298930391) (lf 129755190755384) (lf 136904298930391) (lf 136904298930391)) (node (lf 140754200477940) (lf 107764756545596) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10182981046450943836164) (lf 15033172003) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 864795044787683484) (lf 136352864600136) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1153045214564942040) (lf 9395552268) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17249018081) (lf 129756868477016) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506840682645) (lf 136352529055828) (lf 121506840682645) (lf 121506840682645)) (node (lf 119310502125765) (lf 864791189650931766) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315742795) (lf 9003001981259928535060) (lf 7315742795) (lf 7315742795)) (lf 3326259))) (node (node (node (lf 1089541) (lf 3260771) (lf 1089541) (lf 1089541)) (node (lf 129205167055019) (lf 131953475846168) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995510293) (lf 9932890132) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936101522781798484) (lf 111062083518506) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3154239495) (lf 1597464) (lf 3154239495) (lf 3154239495)) (node (lf 104465887019158) (lf 113261375242286) (lf 104465887019158) (lf 104465887019158)) (node (lf 104576584825608357357895706) (lf 990899682979577924) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084829) (lf 972880880585080892) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12282159251) (lf 107214061338670) (lf 12282159251) (lf 12282159251)) (node (lf 12953559201) (lf 131956025983066) (lf 12953559201) (lf 12953559201)) (node (lf 1990885) (lf 882786895388770324) (lf 1990885) (lf 1990885)) (lf 3178765)) (node (node (lf 778273) (lf 864770297587499024) (lf 778273) (lf 778273)) (node (lf 15772246155) (lf 927847081992372288) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930667) (lf 134148203675684) (lf 68727060930667) (lf 68727060930667)) (lf 3408193))) (node (node (node (lf 4764917767) (lf 3457393) (lf 4764917767) (lf 4764917767)) (node (lf 1581231) (lf 963880277192015896) (lf 1581231) (lf 1581231)) (node (lf 118211661586583) (lf 1564710) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 118759201898546) (lf 7986798647) (lf 7986798647))) (node (node (lf 149535729000460) (lf 878304192388087836) (lf 149535729000460) (lf 149535729000460)) (node (lf 67624059232283) (lf 15033860192) (lf 67624059232283) (lf 67624059232283)) (node (lf 53332555816989) (lf 14764728412) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056863) (lf 8117513256112264724548) (lf 1056863) (lf 1056863))) (node (node (lf 3959660571) (lf 927848737836482614) (lf 3959660571) (lf 3959660571)) (node (lf 97926681115941660810297348) (lf 837769598329110582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 882786895388934164) (lf 7047258181) (lf 7047258181)) (lf 3473689)) (node (node (lf 1564827) (lf 131951059927056) (lf 1564827) (lf 1564827)) (node (lf 129757137682572) (lf 8265105225299742343240) (lf 129757137682572) (lf 129757137682572)) (node (lf 7449960527) (lf 14093533220) (lf 7449960527) (lf 7449960527)) (lf 3293511))) (node (node (node (lf 5033271307) (lf 3219847) (lf 5033271307) (lf 5033271307)) (node (lf 133602945179827) (lf 1117024657037197336) (lf 133602945179827) (lf 133602945179827)) (node (lf 66526426882121) (lf 12819251250) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528440295481) (lf 972885277557686328) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161191059) (lf 1474723) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 123157785346106) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794719) (lf 1098993770618060882) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 134153707094086) (lf 2023647) (lf 2023647))) (node (node (lf 33537319477269) (lf 109964249694280) (lf 33537319477269) (lf 33537319477269)) (node (lf 118210990497927) (lf 105565196877888) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 111060607123476) (lf 7047274535) (lf 7047274535)) (lf 3309861)) (node (node (lf 6509830161) (lf 1116971880478834704) (lf 6509830161) (lf 6509830161)) (node (lf 50033618231379) (lf 1008926169741606996) (lf 50033618231379) (lf 50033618231379)) (node (lf 1657386792662171752) (lf 134148204068900) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3293523)))) (node (node (node (node (lf 1335429) (lf 3342685) (lf 1335429) (lf 1335429)) (node (lf 56628540137479) (lf 864786790262095896) (lf 56628540137479) (lf 56628540137479)) (node (lf 64327672045651) (lf 14966423564) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315731) (lf 14496235558) (lf 16846315731) (lf 16846315731))) (node (node (lf 1206980094371930116) (lf 878304191582781456) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1499191) (lf 927840489754443804) (lf 1499191) (lf 1499191)) (node (lf 123159866687688) (lf 12819333180) (lf 123159866687688) (lf 123159866687688)) (node (lf 140754200461528) (lf 891816087292264508) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 810733704834072708) (lf 16107462768) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 532543) (lf 136353267253326) (lf 532543) (lf 532543)) (node (lf 1153045214564909216) (lf 103363488743436) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17248821441) (lf 134155183489116) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914386137229) (lf 117660831416406) (lf 103914386137229) (lf 103914386137229)) (node (lf 118760746303684) (lf 9150485880549023481910) (lf 118760746303684) (lf 118760746303684)) (node (lf 7181262891) (lf 118753161691172) (lf 7181262891) (lf 7181262891)) (lf 3178809))) (node (node (node (lf 2483200005) (lf 3211625) (lf 2483200005) (lf 2483200005)) (node (lf 1053937981793255562) (lf 927841584031383576) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102762974726248130400632852) (lf 990896931314827284) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136355885498596) (lf 11409358890) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 11745239183) (lf 113262784528408) (lf 11745239183) (lf 11745239183)) (node (lf 35737953558553) (lf 123156980039726) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003542139083) (lf 13288333382) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926889558077) (lf 1062952873401057340) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14429905047) (lf 1080959575597105187) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 136354475212896) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 990873288056274964) (lf 1990887) (lf 1990887)) (lf 3375377)) (node (node (lf 188431) (lf 85771570872336) (lf 188431) (lf 188431)) (node (lf 15906463941) (lf 1008911876090396736) (lf 15906463941) (lf 15906463941)) (node (lf 1639371844329750628) (lf 990895278289027108) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3522881))) (node (node (node (lf 1630343) (lf 3178869) (lf 1630343) (lf 1630343)) (node (lf 16174817455) (lf 1117005965339246616) (lf 16174817455) (lf 16174817455)) (node (lf 8191327264458147414166) (lf 122610311200806) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130775) (lf 134152364916786) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805715085) (lf 107212853379100) (lf 10805715085) (lf 10805715085)) (node (lf 94905178124558541550600218) (lf 102266795671606) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057749) (lf 852063) (lf 68725987057749) (lf 68725987057749)) (node (lf 909407) (lf 972885278631592004) (lf 909407) (lf 909407))) (node (node (lf 10537361547) (lf 1008913531129298998) (lf 10537361547) (lf 10537361547)) (node (lf 1026930679425286276) (lf 963870387895713846) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693605) (lf 990873288056438804) (lf 7315693605) (lf 7315693605)) (lf 3391773)) (node (node (lf 1826967) (lf 864790094165835792) (lf 1826967) (lf 1826967)) (node (lf 61028197556239) (lf 9150593976835685220424) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194347) (lf 15838576676) (lf 16175194347) (lf 16175194347)) (lf 3162443))) (node (node (node (lf 9597722763) (lf 3441021) (lf 9597722763) (lf 9597722763)) (node (lf 133602945163411) (lf 102265050841116) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526963769429) (lf 1004418177570586674) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528305946681) (lf 13556596792) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161240211) (lf 12483584058) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026781) (lf 109964048269376) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843423) (lf 1099000919121363032) (lf 1843423) (lf 1843423)) (node (lf 2105473) (lf 120959835799626) (lf 2105473) (lf 2105473))) (node (node (lf 51131384569877) (lf 981897979403911246) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466157489772093634) (lf 113261778272334) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781959) (lf 120956211920916) (lf 16577781959) (lf 16577781959)) (lf 3309863)) (node (node (lf 15100813469) (lf 864776894657298456) (lf 15100813469) (lf 15100813469)) (node (lf 102158438002440724053245970) (lf 123153624596564) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194349) (lf 103358120001574) (lf 16175194349) (lf 16175194349)) (lf 3359063))))) (node (node (node (node (node (lf 90117) (lf 3539287) (lf 90117) (lf 90117)) (node (lf 303139) (lf 12885426200) (lf 303139) (lf 303139)) (node (lf 133605361344659) (lf 1117024657305698416) (lf 133605361344659) (lf 133605361344659)) (node (lf 7852679251) (lf 990895278289027110) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476885643) (lf 3408255) (lf 11476885643) (lf 11476885643)) (node (lf 8929061900174174208146) (lf 117658213859356) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 66526963769417) (lf 111063492804664) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955258445950812216) (lf 15838576696) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 46730922074131) (lf 13423370312) (lf 46730922074131) (lf 46730922074131)) (node (lf 1423205656064114716) (lf 136352327729216) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 12987084341976450695256) (lf 666609713080860684) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658034801) (lf 118761349382226) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914386186389) (lf 113262784905294) (lf 103914386186389) (lf 103914386186389)) (node (lf 1646665) (lf 12080611412) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 8117513229723985657876) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3309867))) (node (node (node (lf 1597575) (lf 3473761) (lf 1597575) (lf 1597575)) (node (lf 32438747488267) (lf 105565196386328) (lf 32438747488267) (lf 32438747488267)) (node (lf 51133264076869) (lf 860280997248581652) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727329415253) (lf 1098993765584617510) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10537246853) (lf 981891930814890000) (lf 10537246853) (lf 10537246853)) (node (lf 30239992635415) (lf 98966516498460) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 1004413780731969604) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 12617318460) (lf 16846315739) (lf 16846315739))) (node (node (lf 98966516703364) (lf 16644595832) (lf 98966516703364) (lf 98966516703364)) (node (lf 1564859) (lf 16107044948) (lf 1564859) (lf 1564859)) (node (lf 942183) (lf 115458116829196) (lf 942183) (lf 942183)) (node (lf 3227907) (lf 9002984000946279481426) (lf 3227907) (lf 3227907))) (node (node (lf 8117288054694580748428) (lf 1117015865977405536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12175328519691862294538) (lf 9150593966940080570422) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943819) (lf 103358120001572) (lf 16040943819) (lf 16040943819)) (lf 3506491))) (node (node (node (lf 1613957) (lf 3195245) (lf 1613957) (lf 1613957)) (node (lf 11142328850567594852366) (lf 900825483422728216) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103367511432038939215052822) (lf 778276) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136355885383860) (lf 11945836594) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 13892706439) (lf 136352529055768) (lf 13892706439) (lf 13892706439)) (node (lf 1405189058732695606) (lf 12483723322) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 8191345281055680184474) (lf 14966931530) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68726792364093) (lf 115461874925636) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 48932092846101) (lf 113262785364046) (lf 48932092846101) (lf 48932092846101)) (node (lf 1630403) (lf 7084369475098456277038) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 945837291111497748) (lf 1925283) (lf 1925283)) (lf 3522833)) (node (node (lf 1319067) (lf 102264245534736) (lf 1319067) (lf 1319067)) (node (lf 15906611397) (lf 1116998269026631744) (lf 15906611397) (lf 15906611397)) (node (lf 16175177957) (lf 972885277557686308) (lf 16175177957) (lf 16175177957)) (lf 3260741))) (node (node (node (lf 1187973) (lf 3252619) (lf 1187973) (lf 1187973)) (node (lf 1466419) (lf 8322187288) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 12819185706) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781943) (lf 945859281344233528) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 1008913529384468508) (lf 3422724115) (lf 3422724115)) (node (lf 138001394393259) (lf 131953610063926) (lf 138001394393259) (lf 138001394393259)) (node (lf 12839366271999406669852) (lf 15839518828) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105583) (lf 1098986069003403332) (lf 2105583) (lf 2105583))) (node (node (lf 12550627467) (lf 107214866645050) (lf 12550627467) (lf 12550627467)) (node (lf 98531217785703672605851654) (lf 900825490670551104) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 7748515297854340235284) (lf 15906676933) (lf 15906676933)) (lf 3473695)) (node (node (lf 2214830097) (lf 9150404794865009737744) (lf 2214830097) (lf 2214830097)) (node (lf 113813078204559) (lf 1117005965339295822) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943791) (lf 1098993765584617508) (lf 16040943791) (lf 16040943791)) (lf 3359055)))) (node (node (node (node (lf 155655) (lf 3391835) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 14362001432) (lf 1400995) (lf 1400995)) (node (lf 1089990970752647314) (lf 860285394758287372) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7718199347) (lf 972885277557686310) (lf 7718199347) (lf 7718199347))) (node (node (lf 1155085) (lf 13086916643) (lf 1155085) (lf 1155085)) (node (lf 134702322573461) (lf 136349911810076) (lf 134702322573461) (lf 134702322573461)) (node (lf 103972048137830297584173128) (lf 778296) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 136905775554777) (lf 1098993765584617528) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10182728842672787832836) (lf 14362894422) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916399665309) (lf 119860189937736) (lf 103916399665309) (lf 103916399665309)) (node (lf 12987084341976450662432) (lf 882782497342259212) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8657969217) (lf 134154512400466) (lf 8657969217) (lf 8657969217))) (node (node (lf 121508719730843) (lf 131954482479188) (lf 121508719730843) (lf 121508719730843)) (node (lf 57730333745221) (lf 131953475944560) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925227) (lf 972858890352525332) (lf 1925227) (lf 1925227)) (lf 3227955))) (node (node (node (lf 1335443) (lf 3162467) (lf 1335443) (lf 1335443)) (node (lf 10994736874783047434250) (lf 117659824472088) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48933972254741) (lf 882810540257738772) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724936103172250681444) (lf 11408965674) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1140973575) (lf 107212852920344) (lf 1140973575) (lf 1140973575)) (node (lf 93696104730989123407855638) (lf 102266258800686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626072629275) (lf 14966882372) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846119099) (lf 8117513251714218213436) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691192343) (lf 878301994572759086) (lf 3691192343) (lf 3691192343)) (node (lf 96718788228421268288241696) (lf 131955757547606) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106994141370981130044981282) (lf 129751768203276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 9003002018643323879512) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615890572) (lf 9663873040) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13893197963) (lf 9150566947541339553850) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 120952453529636) (lf 15772246187) (lf 15772246187)) (lf 3326269))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 16040452239) (lf 1080969471201902616) (lf 16040452239) (lf 16040452239)) (node (lf 135804250415303) (lf 14965735462) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147479) (lf 108863597101106) (lf 8121147479) (lf 8121147479))) (node (node (lf 149534722342924) (lf 107214464581660) (lf 149534722342924) (lf 149534722342924)) (node (lf 33539064487979) (lf 1474644) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 14497079384) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 129755526299716) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10330573028832560988180) (lf 13087703164) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11953940565910847266882) (lf 9150449847353957941294) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1876069) (lf 7231925398996240449556) (lf 1876069) (lf 1876069)) (lf 3326229)) (node (node (lf 1826977) (lf 117657408552976) (lf 1826977) (lf 1826977)) (node (lf 129757137682628) (lf 1008916274136907848) (lf 129757137682628) (lf 129757137682628)) (node (lf 7584211047) (lf 1098986069003108388) (lf 7584211047) (lf 7584211047)) (lf 3211591))) (node (node (node (lf 1138699) (lf 3506553) (lf 1138699) (lf 1138699)) (node (lf 11289920815357025861650) (lf 1008926169741606936) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332287348809) (lf 1098983323848310826) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528440393833) (lf 1098981670956531768) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10134659219) (lf 11678277678) (lf 10134659219) (lf 10134659219)) (node (lf 138001260044443) (lf 109963645616186) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832853149) (lf 1004421478253002834) (lf 14832853149) (lf 14832853149)) (node (lf 2056431) (lf 120959567364166) (lf 2056431) (lf 2056431))) (node (node (lf 1286173) (lf 105558753935395) (lf 1286173) (lf 1286173)) (node (lf 127007486189767) (lf 1008911881727639616) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449944167) (lf 9002893894868871446548) (lf 7449944167) (lf 7449944167)) (lf 3195173)) (node (node (lf 4362346521) (lf 8043708236831480463376) (lf 4362346521) (lf 4362346521)) (node (lf 1071978770998018190) (lf 1008923970718318676) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1974385) (lf 120953259130916) (lf 1974385) (lf 1974385)) (lf 3162451)))) (node (node (node (node (lf 1106053) (lf 3244381) (lf 1106053) (lf 1106053)) (node (lf 1315106069256880132) (lf 16643981336) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 64327403610195) (lf 909832137485139980) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662515) (lf 1098987168514752550) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887580933094851559428) (lf 878297594512916496) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 134152566751380) (lf 819754098697355292) (lf 134152566751380) (lf 134152566751380)) (node (lf 136903762043081) (lf 129757338239032) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058410315284696) (lf 7969876248729490063420) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10182981046451145187332) (lf 15033720928) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 105565801365660) (lf 13422788680) (lf 105565801365660) (lf 105565801365660)) (node (lf 1013431976714764448) (lf 93467883945996) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17249018049) (lf 134154915053656) (lf 17249018049) (lf 17249018049))) (node (node (lf 103914654638221) (lf 13087244372) (lf 103914654638221) (lf 103914654638221)) (node (lf 13490512069) (lf 8265006136212335362102) (lf 13490512069) (lf 13490512069)) (node (lf 7315742763) (lf 1098959680724336660) (lf 7315742763) (lf 7315742763)) (lf 3359031))) (node (node (node (lf 1409392645) (lf 3309923) (lf 1409392645) (lf 1409392645)) (node (lf 129204361715851) (lf 136351522422808) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327672045589) (lf 14966489108) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250566740) (lf 115460130095146) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5301985295) (lf 107214597963800) (lf 5301985295) (lf 5301985295)) (node (lf 135252682399922) (lf 11677630510) (lf 135252682399922) (lf 135252682399922)) (node (lf 121510733439179) (lf 107764958167108) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084797) (lf 9002983988851651575868) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14429642899) (lf 963877534318641198) (lf 14429642899) (lf 14429642899)) (node (lf 17248559293) (lf 136354072559706) (lf 17248559293) (lf 17248559293)) (node (lf 1876163) (lf 9932406804) (lf 1876163) (lf 1876163)) (lf 3244301)) (node (node (lf 221207) (lf 79170474541072) (lf 221207) (lf 221207)) (node (lf 129206509461643) (lf 9150512907644345892928) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727060930661) (lf 891816085010481188) (lf 68727060930661) (lf 68727060930661)) (lf 3440961))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (node (lf 1433745) (lf 1008916274136809496) (lf 1433745) (lf 1433745)) (node (lf 135804116164759) (lf 1826854) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986667575) (lf 120958225186866) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956877) (lf 864780749122306076) (lf 9731956877) (lf 9731956877)) (node (lf 32439015923739) (lf 16107602032) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718605909) (lf 14967079004) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007735) (lf 945863680867319876) (lf 1007735) (lf 1007735))) (node (node (lf 6107144219) (lf 107214598209590) (lf 6107144219) (lf 6107144219)) (node (lf 11953940565910645915652) (lf 864791196093382710) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258149) (lf 9932570644) (lf 7047258149) (lf 7047258149)) (lf 3490073)) (node (node (lf 1826971) (lf 136349106503696) (lf 1826971) (lf 1826971)) (node (lf 129757137633420) (lf 9150548940839411433544) (lf 129757137633420) (lf 129757137633420)) (node (lf 7449927759) (lf 14496235556) (lf 7449927759) (lf 7449927759)) (lf 3342663))) (node (node (node (lf 5033287691) (lf 3375485) (lf 5033287691) (lf 5033287691)) (node (lf 102816485367955) (lf 95667980976156) (lf 102816485367955) (lf 102816485367955)) (node (lf 48934106505241) (lf 11946156082) (lf 48934106505241) (lf 48934106505241)) (node (lf 70926621122617) (lf 990899676335603768) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12013723795) (lf 1597620) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 131953878499386) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778331) (lf 1099000918718709842) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 9002956972751445442630) (lf 2023615) (lf 2023615))) (node (node (lf 33537319477261) (lf 963880284506996808) (lf 33537319477261) (lf 33537319477261)) (node (lf 127007083520135) (lf 109963243061320) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986798631) (lf 7969903248337021779988) (lf 7986798631) (lf 7986798631)) (lf 3326245)) (node (node (lf 6510092321) (lf 1116971880747565072) (lf 6510092321) (lf 6510092321)) (node (lf 63228026200147) (lf 1080983764853276756) (lf 63228026200147) (lf 63228026200147)) (node (lf 1657395039200723052) (lf 1099008059235991588) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3342675)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109418018) (lf 1080959575597105176) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 51132995624981) (lf 945860934504169484) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315699) (lf 14764703782) (lf 16846315699) (lf 16846315699))) (node (node (lf 86321394720907) (lf 864780748316999696) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339772796967) (lf 98966516170780) (lf 31339772796967) (lf 31339772796967)) (node (lf 136354476007638) (lf 12617244732) (lf 136354476007638) (lf 136354476007638)) (node (lf 2056315) (lf 111063291478076) (lf 2056315) (lf 2056315))) (node (node (lf 85771907383428) (lf 16107044931) (lf 85771907383428) (lf 85771907383428)) (node (lf 516155) (lf 13825441870) (lf 516155) (lf 516155)) (node (lf 843877) (lf 7969840193544191967244) (lf 843877) (lf 843877)) (node (lf 1157561459784024256) (lf 15838576744) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 121506572181645) (lf 1008926174237950042) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663051) (lf 9150512902146787754038) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 11408850980) (lf 16040960235) (lf 16040960235)) (lf 3211577))) (node (node (node (lf 4630683653) (lf 3228009) (lf 4630683653) (lf 4630683653)) (node (lf 1053944578863022218) (lf 100061195714584) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1761367) (lf 105013293416468) (lf 1761367) (lf 1761367)) (node (lf 1117027414004498612) (lf 129753781469226) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 13892722831) (lf 13086916632) (lf 13892722831) (lf 13892722831)) (node (lf 66524816023607) (lf 131953073193006) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139035) (lf 14966898758) (lf 138003542139035) (lf 138003542139035)) (node (lf 70926889492541) (lf 1098981670956892220) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 963870385950048390) (lf 1080959575597277230) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 581699) (lf 15033401440) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 81370840072212) (lf 1892547) (lf 1892547)) (lf 3408145)) (node (node (lf 516119) (lf 7084252365015470014480) (lf 516119) (lf 516119)) (node (lf 13624713357) (lf 1116998268757901376) (lf 13624713357) (lf 13624713357)) (node (lf 1639378441600868458) (lf 103361072824356) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3195253) (lf 13355835527) (lf 13355835527)) (node (lf 1581201) (lf 117653516222488) (lf 1581201) (lf 1581201)) (node (lf 9076798002144061571222) (lf 129757338239014) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130743) (lf 9002956961756329164850) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187981) (lf 963877533110681628) (lf 1187981) (lf 1187981)) (node (lf 103916399648939) (lf 105565330604086) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555767837) (lf 1826920) (lf 53332555767837) (lf 53332555767837)) (node (lf 909375) (lf 9002983993249698086980) (lf 909375) (lf 909375))) (node (node (lf 12550643867) (lf 1080971125167358006) (lf 12550643867) (lf 12550643867)) (node (lf 1630279) (lf 1008906384169500726) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 1098959680723943444) (lf 7852564549) (lf 7852564549)) (lf 3473693)) (node (node (lf 1564815) (lf 98965710864400) (lf 1564815) (lf 1564815)) (node (lf 12322848423038629232654) (lf 1008916276016054344) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194343) (lf 16375513124) (lf 16175194343) (lf 16175194343)) (lf 3244363))) (node (node (node (lf 10403029131) (lf 3506557) (lf 10403029131) (lf 10403029131)) (node (lf 133603213598867) (lf 105563585773596) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332287332377) (lf 990896933328093234) (lf 53332287332377) (lf 53332287332377)) (node (lf 70926621024345) (lf 14093533240) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14161436819) (lf 13087752250) (lf 14161436819) (lf 14161436819)) (node (lf 68723839311931) (lf 113262583201856) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 120959097700444) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 13556842570) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569869) (lf 981897981551394894) (lf 51131384569869) (lf 51131384569869)) (node (lf 7896134315035445444742) (lf 117659824472148) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135255904018630) (lf 9932963860) (lf 135255904018630) (lf 135255904018630)) (lf 3326247)) (node (node (lf 12953329809) (lf 11677319192) (lf 12953329809) (lf 12953329809)) (node (lf 102158438020455122562727954) (lf 136347764326484) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248952557) (lf 458790) (lf 17248952557) (lf 17248952557)) (lf 3408215))))) (node (node (node (node (node (lf 155653) (lf 3211609) (lf 155653) (lf 155653)) (node (lf 319523) (lf 13422362648) (lf 319523) (lf 319523)) (node (lf 1089990970954113218) (lf 860268902083624972) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7852679219) (lf 103361072824358) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624369291) (lf 3441023) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 119857237147676) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287234073) (lf 122609103093816) (lf 53332287234073) (lf 53332287234073)) (node (lf 113643491687329514818043960) (lf 16375513144) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 15944596496389) (lf 13825761358) (lf 15944596496389) (lf 15944596496389)) (node (lf 1423205656265465884) (lf 12885917760) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 12986944728738600517664) (lf 7231790286609372577804) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8658034785) (lf 120960372670546) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506572230805) (lf 117660831105108) (lf 121506572230805) (lf 121506572230805)) (node (lf 48933166964805) (lf 117659824783446) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282196222757368004680) (lf 945837292588253204) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3359023))) (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 58827831894059) (lf 109963242962968) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327672078421) (lf 860285395295158292) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727597867109) (lf 118754235842598) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 702640716170477700) (lf 1008895936393117712) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 65424633258023) (lf 1116978477548601372) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 13153894463) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 129754989428796) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237015) (lf 1335420) (lf 1237015) (lf 1237015)) (node (lf 1564855) (lf 16643981396) (lf 1564855) (lf 1564855)) (node (lf 942187) (lf 118756651761676) (lf 942187) (lf 942187)) (node (lf 3260675) (lf 990907373722501202) (lf 3260675) (lf 3260675))) (node (node (lf 8117414157133615939732) (lf 123158389555296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 99740291233317385788735498) (lf 9150666024534118629430) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 458788) (lf 16040943787) (lf 16040943787)) (lf 3522875))) (node (node (node (lf 10000375941) (lf 3244397) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594819598) (lf 927847081589604376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311441748167) (lf 1826852) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 8117414167024857743410) (lf 2023543) (lf 2023543))) (node (node (lf 13892968591) (lf 13087244312) (lf 13892968591) (lf 13892968591)) (node (lf 1405189058262908952) (lf 12886376512) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 9224371956933029675162) (lf 14094426194) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 118760409858116) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10330428900450345598996) (lf 117660831875158) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1663171) (lf 9150404811357684154414) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 972858889278373908) (lf 1990851) (lf 1990851)) (lf 3178773)) (node (node (lf 1319063) (lf 105562780467216) (lf 1319063) (lf 1319063)) (node (lf 14832672909) (lf 927851482723237960) (lf 14832672909) (lf 14832672909)) (node (lf 131957302051044) (lf 990899676335603748) (lf 131957302051044) (lf 131957302051044)) (lf 3293509))) (node (node (node (lf 1646725) (lf 3375481) (lf 1646725) (lf 1646725)) (node (lf 11289668611578869858322) (lf 1008923970718318616) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 48934106603593) (lf 11409285162) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577650871) (lf 972880879511109688) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 89620667662364) (lf 5570207763) (lf 5570207763)) (node (lf 138001394393243) (lf 136351656640566) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492374438441861148) (lf 16376127604) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105567) (lf 111063962566726) (lf 2105567) (lf 2105567))) (node (node (lf 14698111115) (lf 1008913531397734458) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821732469624815622) (lf 105565196550208) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 7969876226739257507860) (lf 16443547845) (lf 16443547845)) (lf 3490079)) (node (node (lf 4362346525) (lf 864770298930003984) (lf 4362346525) (lf 4362346525)) (node (lf 1071978770998051014) (lf 8855419053356566134862) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911055) (lf 118754235842596) (lf 16040911055) (lf 16040911055)) (lf 3440975)))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 1466531) (lf 14630469656) (lf 1466531) (lf 1466531)) (node (lf 8929206034056095482002) (lf 105012756152332) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 1098986069003108390) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944059559947) (lf 878287698908119056) (lf 15944059559947) (lf 15944059559947)) (node (lf 134702859460757) (lf 10469998620) (lf 134702859460757) (lf 134702859460757)) (node (lf 103971162662587912732344344) (lf 115461539381304) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141303956283609) (lf 1098997064119550008) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10182981046451145187346) (lf 14631067738) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 106115557138589) (lf 123158724870216) (lf 106115557138589) (lf 106115557138589)) (node (lf 141302345474265) (lf 9395535884) (lf 141302345474265) (lf 141302345474265)) (node (lf 8657838145) (lf 120960775323736) (lf 8657838145) (lf 8657838145))) (node (node (lf 88521223348365) (lf 136347495596067) (lf 88521223348365) (lf 88521223348365)) (node (lf 1477229061188665412) (lf 7379562420672666271798) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 7449976939) (lf 9002983966861419020308) (lf 7449976939) (lf 7449976939)) (lf 3277107))) (node (node (node (lf 1597587) (lf 3195235) (lf 1597587) (lf 1597587)) (node (lf 10994736881380117200906) (lf 119858847760408) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327403610133) (lf 891817739512496148) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724936103172250681428) (lf 107763548586026) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 3154255887) (lf 1335320) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 105564793733166) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961290) (lf 945863686705791044) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1130536563082215610) (lf 9002956967253887303740) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 5838675991) (lf 900827139535339566) (lf 5838675991) (lf 5838675991)) (node (lf 11806492703664705601568) (lf 136353804124246) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892581) (lf 134149814779916) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 1098997064119681112) (lf 3326211) (lf 3326211))) (node (node (lf 270359) (lf 98965710372880) (lf 270359) (lf 270359)) (node (lf 15772377291) (lf 900825484228100160) (lf 15772377291) (lf 15772377291)) (node (lf 9224444023324234301610) (lf 6979780644) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3350935))) (node (node (node (lf 4764852231) (lf 3375473) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971407) (lf 1116998268757737496) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441649815) (lf 122608700391462) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147447) (lf 111062620389426) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224996691971784716) (lf 878301993364799516) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33539064422427) (lf 14362771542) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332555817045) (lf 14496292952) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056887) (lf 134153572876356) (lf 1056887) (lf 1056887))) (node (node (lf 10330573028833030774806) (lf 878307492667850806) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 11953868501719538221060) (lf 927837189072076846) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7315726437) (lf 7748434233061047418900) (lf 7315726437) (lf 7315726437)) (lf 3375385)) (node (node (lf 1269911) (lf 119856431841296) (lf 1269911) (lf 1269911)) (node (lf 120959836651660) (lf 1117002666804412488) (lf 120959836651660) (lf 120959836651660)) (node (lf 7584211023) (lf 13288128548) (lf 7584211023) (lf 7584211023)) (lf 3227975))) (node (node (node (lf 1006739467) (lf 3539321) (lf 1006739467) (lf 1006739467)) (node (lf 102816619602099) (lf 1117015860944044056) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526963769431) (lf 882810542271004722) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440393785) (lf 13153894456) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10403094675) (lf 11677491246) (lf 10403094675) (lf 10403094675)) (node (lf 7010609527555859234970) (lf 113262180548666) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101304989) (lf 990907379560972370) (lf 15101304989) (lf 15101304989)) (node (lf 2056383) (lf 13288407110) (lf 2056383) (lf 2056383))) (node (node (lf 15944730714125) (lf 105558753960000) (lf 15944730714125) (lf 15944730714125)) (node (lf 113812943986823) (lf 1080969475765698624) (lf 113812943986823) (lf 113812943986823)) (node (lf 7986815079) (lf 108861583835156) (lf 7986815079) (lf 7986815079)) (lf 3227941)) (node (node (lf 6509830169) (lf 981863889644453904) (lf 6509830169) (lf 6509830169)) (node (lf 8781650092016033906830) (lf 1117010363385823316) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 1062970465587003428) (lf 62129856946281) (lf 62129856946281)) (lf 3227987)))) (node (node (node (node (lf 1138821) (lf 3277149) (lf 1138821) (lf 1138821)) (node (lf 1315106069256880132) (lf 1015832) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 48933972369429) (lf 12818939916) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880275) (lf 13556596774) (lf 16577880275) (lf 16577880275))) (node (node (lf 1206973497100812292) (lf 107214464483344) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1098981675319574676) (lf 837768497206870044) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 136904298930377) (lf 134153237332024) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905708437720) (lf 9002893916859104002108) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 99516339626131) (lf 15033172035) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916332548252) (lf 13825114190) (lf 103916332548252) (lf 103916332548252)) (node (lf 9445746397716005191840) (lf 97865930522636) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17248952545) (lf 14764802140) (lf 17248952545) (lf 17248952545))) (node (node (lf 121506840682637) (lf 981902379597906006) (lf 121506840682637) (lf 121506840682637)) (node (lf 14564270279) (lf 8855301946572114755638) (lf 14564270279) (lf 14564270279)) (node (lf 7449960491) (lf 103358119854116) (lf 7449960491) (lf 7449960491)) (lf 3424567))) (node (node (node (lf 2483134469) (lf 3342691) (lf 2483134469) (lf 2483134469)) (node (lf 837765199679471754) (lf 12080611352) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327135043605) (lf 945860935041040404) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320629) (lf 118758665027626) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731956875) (lf 107215269134360) (lf 9731956875) (lf 9731956875)) (node (lf 1107989974220161174) (lf 117659421818926) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 138003542139091) (lf 909835982755938374) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732019261) (lf 990895279094595644) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12282159239) (lf 981891932828155950) (lf 12282159239) (lf 12282159239)) (node (lf 1153027620231151776) (lf 14630748250) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876131) (lf 945837291111481364) (lf 1876131) (lf 1876131)) (lf 3293453)) (node (node (lf 221199) (lf 1008885487810838544) (lf 221199) (lf 221199)) (node (lf 8634058124478159274122) (lf 963875879145603136) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314408036) (lf 12616957988) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473729))) (node (node (node (lf 1171591) (lf 3506545) (lf 1171591) (lf 1171591)) (node (lf 1974447) (lf 1117002666804314136) (lf 1974447) (lf 1974447)) (node (lf 135804116066455) (lf 122609640030246) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130803) (lf 11946229810) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956877) (lf 900827138327379996) (lf 9731956877) (lf 9731956877)) (node (lf 67623924949035) (lf 16644472952) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398294557) (lf 852031) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007727) (lf 9002956971651933814852) (lf 1007727) (lf 1007727))) (node (node (lf 6107389979) (lf 963877534855512118) (lf 6107389979) (lf 6107389979)) (node (lf 15369576645) (lf 900819993112412214) (lf 15369576645) (lf 15369576645)) (node (lf 7852630117) (lf 945837291111645204) (lf 7852630117) (lf 7852630117)) (lf 3522841)) (node (node (lf 1237135) (lf 9664692240) (lf 1237135) (lf 1237135)) (node (lf 1695823) (lf 8265123239698251857992) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 14764703780) (lf 7449927727) (lf 7449927727)) (lf 3375433))) (node (node (node (lf 2885902347) (lf 3391869) (lf 2885902347) (lf 2885902347)) (node (lf 133603213615283) (lf 12080873500) (lf 133603213615283) (lf 133603213615283)) (node (lf 66526426882073) (lf 14966734898) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528306077785) (lf 1098986069003108408) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161207443) (lf 12215148598) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 136351925076026) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778327) (lf 990910678095855704) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 972886378143219782) (lf 1958079) (lf 1958079))) (node (node (lf 33537050976269) (lf 113262784577614) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023109831) (lf 113261777944654) (lf 127008023109831) (lf 127008023109831)) (node (lf 6912794663) (lf 115458653700116) (lf 6912794663) (lf 6912794663)) (lf 3162407)) (node (node (lf 10805813393) (lf 10469212184) (lf 10805813393) (lf 10805813393)) (node (lf 102158438020456222141603906) (lf 1117012562409111636) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1657395039200723048) (lf 11408850982) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3391829)))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 10847144907794593103878) (lf 1116988373152940056) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 64327135158341) (lf 972882532268441612) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 852006) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537246859) (lf 927848735286345744) (lf 10537246859) (lf 10537246859)) (node (lf 65424767508531) (lf 963869286773473308) (lf 65424767508531) (lf 65424767508531)) (node (lf 136354006221000) (lf 990896933999181884) (lf 136354006221000) (lf 136354006221000)) (node (lf 8389615707) (lf 115461338054716) (lf 8389615707) (lf 8389615707))) (node (node (lf 98966516703378) (lf 16107724912) (lf 98966516703378) (lf 98966516703378)) (node (lf 516151) (lf 14362001492) (lf 516151) (lf 516151)) (node (lf 876645) (lf 107761535320076) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 16375513192) (lf 3162371) (lf 3162371))) (node (node (lf 121508719730837) (lf 1008926176385433690) (lf 121508719730837) (lf 121508719730837)) (node (lf 12175328519692063694914) (lf 1116992771199762486) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846266603) (lf 846774590507466788) (lf 16846266603) (lf 16846266603)) (lf 3277113))) (node (node (node (lf 4630814725) (lf 3260777) (lf 4630814725) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 1008906378532012056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48934106587207) (lf 1098983322371915796) (lf 48934106587207) (lf 48934106587207)) (node (lf 136355885498548) (lf 134151828045866) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 11745222795) (lf 117658683621400) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136281) (lf 136351119769646) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407855819) (lf 990900782491205702) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 108864805060676) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31337759301653) (lf 1080971124630487086) (lf 31337759301653) (lf 31337759301653)) (node (lf 614467) (lf 136355548954736) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 1098959680723779604) (lf 1892515) (lf 1892515)) (lf 3440913)) (node (node (lf 778263) (lf 95667175669776) (lf 778263) (lf 778263)) (node (lf 15906611403) (lf 9150593972437638709312) (lf 15906611403) (lf 15906611403)) (node (lf 1639378441399517284) (lf 1062952873400696868) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178821))) (node (node (node (lf 13355901063) (lf 3277173) (lf 13355901063) (lf 13355901063)) (node (lf 1974465) (lf 119852807913496) (lf 1974465) (lf 1974465)) (node (lf 9076798002144061472918) (lf 105014769418282) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880279) (lf 9003001997752602951730) (lf 16577880279) (lf 16577880279))) (node (node (lf 10805715085) (lf 981874339434151964) (lf 10805715085) (lf 10805715085)) (node (lf 103916399648923) (lf 109963377180726) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057693) (lf 15838576703) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 990899677141106756) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698127515) (lf 864793393975787578) (lf 14698127515) (lf 14698127515)) (node (lf 47834058006599) (lf 1080963978207559734) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564517) (lf 103364025614356) (lf 7852564517) (lf 7852564517)) (lf 3490077)) (node (node (lf 8191210140627507527822) (lf 98965711192080) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12322920488879339945998) (lf 9150666034429723279432) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194319) (lf 972892974139195428) (lf 16175194319) (lf 16175194319)) (lf 3260747))) (node (node (node (lf 11476770955) (lf 3539325) (lf 11476770955) (lf 11476770955)) (node (lf 6863008549520194945170) (lf 109961632350236) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426865737) (lf 1062972119552196658) (lf 66526426865737) (lf 66526426865737)) (node (lf 66527500640313) (lf 14496235576) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7748434236364146507923) (lf 12886237248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860061) (lf 12885590080) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827031) (lf 1098999268176199772) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 129755928952906) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736280084) (lf 1008919579315667022) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486430125394151096454) (lf 119858847760468) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227529) (lf 129752305074196) (lf 62129454227529) (lf 62129454227529)) (lf 3162411)) (node (node (lf 15100813457) (lf 1474584) (lf 15100813457) (lf 15100813457)) (node (lf 102158438020456222074355730) (lf 9150593984532266614870) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663541484) (lf 891816085010481190) (lf 140753663541484) (lf 140753663541484)) (lf 3424599))))) (node (node (node (node (node (lf 286725) (lf 3277145) (lf 286725) (lf 286725)) (node (lf 352291) (lf 13825064984) (lf 352291) (lf 352291)) (node (lf 981902380672499858) (lf 122604942049292) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986896947) (lf 13153894438) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624500363) (lf 3473791) (lf 13624500363) (lf 13624500363)) (node (lf 103915996995733) (lf 123155772080156) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526963769369) (lf 516152) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445145505848) (lf 972892974139195448) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 46731190542357) (lf 1335380) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115557187765) (lf 13422461000) (lf 106115557187765) (lf 106115557187765)) (node (lf 106390194929471084095537184) (lf 81373255860236) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034753) (lf 14093713490) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914386186381) (lf 119859854393428) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259987013) (lf 1008926175378800730) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196226605860044872) (lf 9002956945263654748180) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3162419))) (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 10994520702000933650442) (lf 113261777895448) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51133264076821) (lf 105013293023252) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727597867093) (lf 1098997064119549990) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1171471) (lf 89619862355984) (lf 1171471) (lf 1171471)) (node (lf 65424633258007) (lf 12081020974) (lf 65424633258007) (lf 65424633258007)) (node (lf 67626072694859) (lf 13154902084) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250203) (lf 134153036005436) (lf 16846250203) (lf 16846250203))) (node (node (lf 1677910035) (lf 1597564) (lf 1677910035) (lf 1677910035)) (node (lf 1564847) (lf 1015892) (lf 1564847) (lf 1564847)) (node (lf 876611) (lf 120955675049996) (lf 876611) (lf 876611)) (node (lf 3285391) (lf 9003002015344788996178) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615939724) (lf 131954482577520) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14698537163) (lf 864793388674187322) (lf 14698537163) (lf 14698537163)) (node (lf 16846250187) (lf 115454224302116) (lf 16846250187) (lf 16846250187)) (lf 3244349))) (node (node (node (lf 13221601413) (lf 3260781) (lf 13221601413) (lf 13221601413)) (node (lf 11745452175) (lf 105558753935384) (lf 11745452175) (lf 11745452175)) (node (lf 135804250415315) (lf 12818645028) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147507) (lf 846774593460338738) (lf 8121147507) (lf 8121147507))) (node (node (lf 7600842263877932630150) (lf 10940022812) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1405189058732695576) (lf 13423247432) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 9224371956933029609626) (lf 14093639762) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419772) (lf 120959433146436) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10330573015638421454868) (lf 119859855130714) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1728707) (lf 8855274920576303972398) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 1098959680723795988) (lf 1990819) (lf 1990819)) (lf 3277077)) (node (node (lf 1319055) (lf 109960827043856) (lf 1319055) (lf 1319055)) (node (lf 15906414733) (lf 963880277192114248) (lf 15906414733) (lf 15906414733)) (node (lf 1957999) (lf 107759119400996) (lf 1957999) (lf 1957999)) (lf 3342661))) (node (node (node (lf 1646737) (lf 3424633) (lf 1646737) (lf 1646737)) (node (lf 11289920815357227327522) (lf 1117010363385823256) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 66526426882133) (lf 14966669354) (lf 66526426882133) (lf 66526426882133)) (node (lf 9150697582724241866934) (lf 990895278289027128) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570256915) (lf 107212853706780) (lf 5570256915) (lf 5570256915)) (node (lf 138001260109995) (lf 12214829110) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101305051) (lf 16375513183) (lf 15101305051) (lf 15101305051)) (node (lf 2105535) (lf 115462009143366) (lf 2105535) (lf 2105535))) (node (node (lf 14698373275) (lf 102265521143866) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768159698950) (lf 963875885453852736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134156258156740) (lf 8117450179329202356244) (lf 134156258156740) (lf 134156258156740)) (lf 3522847)) (node (node (lf 6509830173) (lf 8265006115321614434320) (lf 6509830173) (lf 6509830173)) (node (lf 999912930287337614) (lf 1117005965608026190) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911023) (lf 1062968266563715108) (lf 16040911023) (lf 16040911023)) (lf 3457359)))) (node (node (node (node (lf 548875) (lf 3539291) (lf 548875) (lf 548875)) (node (lf 160531180961796) (lf 15033171992) (lf 160531180961796) (lf 160531180961796)) (node (lf 51133264076883) (lf 882810539720867852) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846332147) (lf 13288128550) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944059559941) (lf 10939924496) (lf 15944059559941) (lf 15944059559941)) (node (lf 103366241173652) (lf 810743600907665436) (lf 103366241173652) (lf 103366241173652)) (node (lf 123709622509769) (lf 120959097602104) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153058410315284696) (lf 1098999263142838328) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10182981044251920580612) (lf 14631329882) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105565801365684) (lf 131954818023496) (lf 105565801365684) (lf 105565801365684)) (node (lf 123709890961569) (lf 76972793561100) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249018097) (lf 14496366680) (lf 17249018097) (lf 17249018097))) (node (node (lf 103914654638229) (lf 136347495596099) (lf 103914654638229) (lf 103914654638229)) (node (lf 1477237858288345158) (lf 7600923349557583544374) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 8255283307) (lf 990873288862040084) (lf 8255283307) (lf 8255283307)) (lf 3309875))) (node (node (node (lf 7158066364012550996100) (lf 3228003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082649227) (lf 123157382692888) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045637) (lf 12819005460) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724918087124272316500) (lf 108863060230186) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5301739535) (lf 548888) (lf 5301739535) (lf 5301739535)) (node (lf 135801968418967) (lf 109962840309806) (lf 135801968418967) (lf 135801968418967)) (node (lf 104576584825608357357961242) (lf 972885284470063172) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084845) (lf 8117540273311982485564) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5838921751) (lf 927848737299611694) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705568800) (lf 123159932829786) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925349) (lf 945832894541742092) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 1099008059235991656) (lf 3350935) (lf 3350935))) (node (node (lf 270351) (lf 819734300642705424) (lf 270351) (lf 270351)) (node (lf 14698504331) (lf 9150485886046581620800) (lf 14698504331) (lf 14698504331)) (node (lf 1941613) (lf 129749620293668) (lf 1941613) (lf 1941613)) (lf 3375425))) (node (node (node (lf 2617434119) (lf 3441009) (lf 2617434119) (lf 2617434119)) (node (lf 1071961176664260750) (lf 109956800512024) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116164807) (lf 516134) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896983) (lf 115460666966066) (lf 7986896983) (lf 7986896983))) (node (node (lf 149535729000462) (lf 837759151358033948) (lf 149535729000462) (lf 149535729000462)) (node (lf 67624059232299) (lf 14631207002) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725987057755) (lf 14967046232) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056879) (lf 7969939303522319876164) (lf 1056879) (lf 1056879))) (node (node (lf 10330573028833030774804) (lf 900827140072210486) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 11953940559313576148996) (lf 963865986091106350) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852597349) (lf 9002812830075578630164) (lf 7852597349) (lf 7852597349)) (lf 3424537)) (node (node (lf 1269903) (lf 123154966773776) (lf 1269903) (lf 1269903)) (node (lf 129755929673868) (lf 109959484964936) (lf 129755929673868) (lf 129755929673868)) (node (lf 7584210991) (lf 13556596772) (lf 7584210991) (lf 7584210991)) (lf 3260743))) (node (node (node (lf 2885787659) (lf 3187075) (lf 2885787659) (lf 2885787659)) (node (lf 100617462112403) (lf 123153624596504) (lf 100617462112403) (lf 100617462112403)) (node (lf 53332287348761) (lf 891810589130145842) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528440295513) (lf 945863679390810168) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12013707411) (lf 13087653934) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 12482936890) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123160135155868) (lf 1062972121699680338) (lf 123160135155868) (lf 123160135155868)) (node (lf 2023663) (lf 129755660517446) (lf 2023663) (lf 2023663))) (node (node (lf 18143888187405) (lf 105564056027200) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023060679) (lf 1116998272784728128) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 8117459186528457113620) (lf 7047274567) (lf 7047274567)) (lf 3260709)) (node (node (lf 4362346513) (lf 1008885487811330064) (lf 4362346513) (lf 4362346513)) (node (lf 1728595) (lf 117656066375764) (lf 1728595) (lf 1728595)) (node (lf 70926084186217) (lf 129749620686884) (lf 70926084186217) (lf 70926084186217)) (lf 3277139)))) (node (node (node (node (lf 1204357) (lf 3293533) (lf 1204357) (lf 1204357)) (node (lf 1315106069256880132) (lf 819750793317302296) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 51132995625029) (lf 9396019212) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880243) (lf 14093533222) (lf 16577880243) (lf 16577880243))) (node (node (lf 1206980094170578948) (lf 878301992559493136) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 134153036538004) (lf 864790094971142172) (lf 134153036538004) (lf 134153036538004)) (node (lf 1117015867454570696) (lf 891816086688284732) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140754200477912) (lf 108864268189756) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 99516339626117) (lf 15033983072) (lf 99516339626117) (lf 99516339626117)) (node (lf 105565801316508) (lf 131955220676686) (lf 105565801316508) (lf 105565801316508)) (node (lf 1153045214564941984) (lf 9395699724) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952513) (lf 129757136912476) (lf 17248952513) (lf 17248952513))) (node (node (lf 121508719763613) (lf 1008923977362178134) (lf 121508719763613) (lf 121508719763613)) (node (lf 14564270277) (lf 864791192335286326) (lf 14564270277) (lf 14564270277)) (node (lf 8255266859) (lf 311332) (lf 8255266859) (lf 8255266859)) (lf 3506487))) (node (node (node (lf 4630618117) (lf 3178857) (lf 4630618117) (lf 4630618117)) (node (lf 1053944579064422562) (lf 900819985864507416) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102762089264516544363790356) (lf 972882532805312532) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641205941) (lf 120957688315946) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731956871) (lf 109964249595928) (lf 9731956871) (lf 9731956871)) (node (lf 135252682399894) (lf 119858445107246) (lf 135252682399894) (lf 135252682399894)) (node (lf 121510733439131) (lf 13289119814) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926889558125) (lf 9003002003250161090620) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429642887) (lf 1008913530592428078) (lf 14429642887) (lf 14429642887)) (node (lf 1597507) (lf 131956428636256) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 972858889278357524) (lf 1925351) (lf 1925351)) (lf 3326221)) (node (node (lf 516123) (lf 1116971880478343184) (lf 516123) (lf 516123)) (node (lf 14832722117) (lf 981890277923520576) (lf 14832722117) (lf 14832722117)) (node (lf 13429788193594314408036) (lf 972880879511109668) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3506497))) (node (node (node (lf 1237127) (lf 3539313) (lf 1237127) (lf 1237127)) (node (lf 12953444497) (lf 113255335444504) (lf 12953444497) (lf 12953444497)) (node (lf 9076798002144061571270) (lf 122610042732582) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130791) (lf 129754318340146) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187983) (lf 927848736091652124) (lf 1187983) (lf 1187983)) (node (lf 94905178124558541550665754) (lf 1474684) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605853) (lf 1564776) (lf 68725718605853) (lf 68725718605853)) (node (lf 974959) (lf 8117540277710028996676) (lf 974959) (lf 974959))) (node (node (lf 10537361555) (lf 981891933365026870) (lf 10537361555) (lf 10537361555)) (node (lf 13490495621) (lf 100067638411318) (lf 13490495621) (lf 13490495621)) (node (lf 7315693637) (lf 972858889278521364) (lf 7315693637) (lf 7315693637)) (lf 3375389)) (node (node (lf 1564823) (lf 819754097892048912) (lf 1564823) (lf 1564823)) (node (lf 61028197556295) (lf 981894678251782216) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449731119) (lf 852004) (lf 7449731119) (lf 7449731119)) (lf 3424585))) (node (node (node (lf 5033517067) (lf 3416479) (lf 5033517067) (lf 5033517067)) (node (lf 102816619585683) (lf 100066027552796) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332287332425) (lf 945860937054306354) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528306077753) (lf 13288128568) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013756563) (lf 13087719478) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 12483264570) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 1062972122102333528) (lf 778319) (lf 778319)) (node (lf 9445859000902036996286) (lf 115462277578826) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51129237020685) (lf 963883583041880142) (lf 51129237020685) (lf 51129237020685)) (node (lf 127007486173319) (lf 963883582035247182) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040911047) (lf 118757188632596) (lf 16040911047) (lf 16040911047)) (lf 3211559)) (node (node (lf 12953329821) (lf 98966515712024) (lf 12953329821) (lf 12953329821)) (node (lf 102157552558725185994768402) (lf 1117015860944044116) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1657395039200706664) (lf 11945787430) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 10847144912192639614982) (lf 95665833492504) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734814781461) (lf 990896930777956364) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 15838576678) (lf 2007157) (lf 2007157))) (node (node (lf 86321394720901) (lf 89619862028304) (lf 86321394720901) (lf 86321394720901)) (node (lf 65424767508519) (lf 1008905283047260188) (lf 65424767508519) (lf 65424767508519)) (node (lf 1117015867454570696) (lf 1098983325056270396) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8389615675) (lf 118759872987196) (lf 8389615675) (lf 8389615675))) (node (node (lf 98966046916740) (lf 16644333688) (lf 98966046916740) (lf 98966046916740)) (node (lf 516143) (lf 14630469716) (lf 516143) (lf 516143)) (node (lf 942181) (lf 108861046964236) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 134156257230956) (lf 3187075) (lf 3187075))) (node (node (lf 121508719730829) (lf 119859854671962) (lf 121508719730829) (lf 121508719730829)) (node (lf 12175256455500754599946) (lf 100063880314934) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726091) (lf 11945787428) (lf 15906726091) (lf 15906726091)) (lf 3359035))) (node (node (node (lf 1155205) (lf 3342697) (lf 1155205) (lf 1155205)) (node (lf 1433647) (lf 1080963973643681816) (lf 1433647) (lf 1433647)) (node (lf 103366625961301253300994070) (lf 107764957872164) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1117027414004498612) (lf 945849387216158762) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 13892706443) (lf 117660831105048) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023577) (lf 11677958190) (lf 66524816023577) (lf 66524816023577)) (node (lf 120410684874907) (lf 990900776048754758) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366077) (lf 7969885260326791331908) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 48929945346069) (lf 107214061666350) (lf 48929945346069) (lf 48929945346069)) (node (lf 680003) (lf 16107143280) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 882786895388786708) (lf 1990891) (lf 1990891)) (lf 3457297)) (node (node (lf 778255) (lf 12080775184) (lf 778255) (lf 778255)) (node (lf 14832722061) (lf 1008911877969543232) (lf 14832722061) (lf 14832722061)) (node (lf 1639378441600868452) (lf 13153894436) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3195205))) (node (node (node (lf 1187975) (lf 3309941) (lf 1187975) (lf 1187975)) (node (lf 1974417) (lf 123151745450008) (lf 1974417) (lf 1974417)) (node (lf 9076798001593970114710) (lf 882810541734133802) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 882808885621522488) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319057) (lf 981891931620196380) (lf 1319057) (lf 1319057)) (node (lf 138001394393267) (lf 12214501430) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718556701) (lf 15839256684) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 9003002007648207601732) (lf 2105595) (lf 2105595))) (node (node (lf 12550627475) (lf 927843788759089210) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821735768226848834) (lf 1116992775226589238) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6778560549) (lf 9002857866071852417044) (lf 6778560549) (lf 6778560549)) (lf 3522845)) (node (node (lf 1318945) (lf 7084369458605781860368) (lf 1318945) (lf 1318945)) (node (lf 12322920488879339913230) (lf 981897974504915022) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194287) (lf 990907372917112868) (lf 16175194287) (lf 16175194287)) (lf 3293515))) (node (node (node (lf 13624254603) (lf 3359103) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273753084066) (lf 113260167282716) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48933972287513) (lf 105015977410616) (lf 48933972287513) (lf 48933972287513)) (node (lf 113643749955258445950943320) (lf 14764703800) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (node (lf 68723839311901) (lf 123158187999296) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827023) (lf 134153237332072) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 134153975529546) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736280076) (lf 1080977173353726030) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466154191170060422) (lf 123157382692948) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 134150351650836) (lf 66528037642313) (lf 66528037642313)) (lf 3195179)) (node (node (lf 15101075617) (lf 12214255640) (lf 15101075617) (lf 15101075617)) (node (lf 133605361377491) (lf 1008923972597448790) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 12616957990) (lf 1990771) (lf 1990771)) (lf 3473751))))))
set_option maxRecDepth 524288 in
private def p30634 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3eda7c0c3391f0140762ac82169f4f0c6c7d3469986761a627b5c3231ed5093e193824e87db13fc1f64235841608d211cc20b047108de1058236898313ec26043b5868a0ed21f3c4ff07cd0f9627f83e487d713fc1f542b3864a0aca15bc325056d10161a3840485eb0c8c17a42ef86460bba176c32305d908ee105823a84fb083413e4281841a0a02206c3470819101e1a3840686ff0d0c1bf445f89fa117a22ec4fd08b9116e27e845a85630c9415842b5864a0ad2142c20d050909fe106827e85070834141423d841608f21c0c34307010df61a1837c86f30d0c1bc437b86860dea205c3470815115e27e845688b313f422c433586420cd228ac4f90a29406e2ee8f3e899313ec26444c589f61312261c4fb0985131e27d84c68a2713e4289451189f2144228bc4f90a2d3fae1a38fea97b3082c5ec4f7b89fa3dea0d5c20d03553e161928f848e8b038c1348745022140660ce811c9c1b05246a3c8210e9f21a43a74d459a8a351c713842b1c19388e01d83509003209c400479590d21e526a1cd431c45405e1238081047140563a4885ea027030405e802e86a30ce41a8501189e21c342834e099c12104c21684291ac538267048421083a3592704cd81086a3b3a204c347081135167048e0b086a3512704c42d085234fa6a1d0111a8610d470450118842107469f500f82a205f2806c4211da1402e21a84211da540260b280b503b9401e38284f502aa0fc4404880b110221dc40e87fb1f9e06b4220500583ce20a40be875f8f761d7a7fbc1f31fed05560aa86a107e212ba801c23105dd37166ef8dc11a62106c6e2450b89e2142a1acc04306b14006240847908ce29927ffc5db0bb215227fec82110cf21a44334ffb89e2079c26d85069ff335ac76d84151da93fd66c88edf083e3c9a7e9c3390076043c7e98350881318742044ead9fea2a2a74ac4fd0cc20dbc22e4e239a8e388c20f8e0c9abf357c756841f1d29102607d84089fef13c438685071f560cb27facb0305f22bd27f9c0450b7d0bc619182f09fe303c42054fef89fa13e424d4fed850a00bc117816305e53fae27d84fd080909a6104826896672cb41f88b329fd30d1c07884089bbf377c69a84171a71377e218841f1bbd3f9e1a384089fcb02b412242a58ae6181c152852b043e1cbc41a42f386460bca7f1c15b034d2f662d5808704752f462a88584844f081c037822696df179c2f18548869b0ce41a64b5f840e01bc11645198e2a1462519c48917a1288e23a846f08e62f62510ca2114462d4c15f8b5e94470ae415e8b6e944328cc51082bb14453f8637486df0d2d3f7e37e86c89ebb0cf42cc8f5d1fb53f7601b8fd89fb7081c03b822c9fb3155c1a947c590361f127ebc0e5007210847be8fd59eee043a3a4c81b0e9118ee2b0863a9fa71f1c3a5c7ad0e953f4629b85390d593f3e23c850687d313e405d83e89f9b0c8438c81ff06693f2e38c85169f9307c40568fc790461cfe429873f019d3f16380832a9f8713c438485089f83155435f85bc9f7f15642c9820700de085c1158fbd8efa1da23a2c7870e893ee638c8fb89f7701dc115478790de1e1a7dcc4f903fe14627dbc0fb08190aae18e82aa9f530c647d44fb588c611bc5314279805e3d0c13c82b49f6710045ef4fb189fa3d14017815703b91e1644087848eb321dc3ac4faf836a03327b7c4ff018a3dba7d6c4f103e63ea42848fab8f6e209641388249f5307cc1974fa78d42055416b4fa586461aa42ec86f69f4713ec19186ab0ded06ae30e80fb050106a60d481c303553e5e2958f970b7908562a982148d3315d402983648d2b1a6437086949f43084c28e8f9f908a1db27cec6bd0b793e6e38f87bc9f3314ac7cbc84110de20aa7cac6bd086618c210bc203006a085a7c9c5910b713e460b581109f1f164c2dc4f8d814a06040c681dc9f171f04422c86310893e260c980d901491cae3e2872b1f0f1dc410947278e4e21743184f858cca04e415a47d98fb221bc3de4f838336046a7c0c55b007610d41a94f7f884203940884f7d8aba085a7bdc6650272116a7bcc1e70382141c3b0888110393dde3b7874790961d1a04cc177013121ae34381238ea6209c435411d8246005c08e45bf80fa02922ddc4f90a3114762df851d0b753dd67b881189ee716442de4f6b8d520bba003c007000a3daa7b8c0ed01d607727b3c78710de21627b2c5711ece16143bacf650ee93dbe2f483e89e7708341458f3a9edb19dc73c4f6b8c0a09a23bdc4ff07d11cbe397877a8fa3206c3e84f698dba17d443f888110991f2643787d88e3f1c7c3e44f67800e00042b8821c9ecb21bc41b4f63878e37623bec86f0ef93d8601281208fdf1c9c3f748398b0a1c8639088388f1b1c9c3c647cb8e421f2a7afc34106b11dde3bb88710f113d761d087df0f053d6e2de8f598fb221bc4204f578dfa17d27aac8710eed3d4e07781208fbf1cac3ef477f8eee21c43bf4f5190de1dd23c5c78b0f03218c3c04f4f8ae216127a6c0f102413d2e0688f4990463d1e429873e9e8b04cc09b802e9e8704d4098802e9e8302b40674f3f89f60e9c1f4432d86320cb2321c05f00c600ba31ec6430a6218f279ec47b08f2118c5334f3b81de184c1404f39838a07340d34f37838e073c0d34f35885e105c74542138406084a799c33908560d32798c1f30655) (ReplayFast.packedGroup 6 0x44061d78165098d43162e687390e821f8c42a90c4a1fb0e9c87e508fa11e1f9287fd031019d43f636f86e321f7131c0e7877aa1f31a7c34e8baaa1ef21cc7ef50f5a0da05fa879c75d0f4543c602280a4a1df054c25750ed839e131a875c72110591f7e1ef83dd0ade1f7c1d150e9812a1cde39b87c68f071ca43c150e78b0a439639087bea1c711ec808509d83f2427283cd079065d42c619190b0a1c301047fc802ea1bf408c28350dd8e9e1ecc19750db8b561dea86cc57906fd42de1b683e69ff7079c23d8107216e3fea86bc041023d43560ae84e9034d434e0e18334a1a3202c40f50cf83f213b484e50cd865a05fc865c75d0f6d420684083508e4b055c0ac8642824f04a409382690f1a1c9284fc151213d43260ab8159005d427e17e909ea18f04ac0a650c587be0e242fa50c382ba069a860c6111fd142fe7a38762a17b21342f950bba106033a85cc50b216f351c0a750b58cba1bda859c5d707b942c635282f10c2f185c37b50af8bae090a856c1f71fc542ae2c290a98e421daa853c605105542963db88250a151f7e3ef8764a14700dc04b506585fe4192328c2fd0ca1428626e86ff0a1141ce17f9072a13f1a7c16c509d8e2a145a84dc5a1046d42662b28f5ea12f1c0484ac32d21271b2c848c85d0f61423e3fe8442a0bb057482e508d83e6411281fd03f0be5422e0f884852113142c6a3814ca04b1c24812901ea10f1c84421508587360f72841c74f0e7942063b987c6a0ff1214068907d9e92142a83dc32b20f340f40a650779e860ada83ac0b307bd41ce0f284dd208941c635584c88ca31a7c0a8831b09ba1bfc0f384f1103a207c3cf875910ba0b6416b817d02fe1b2c3648f9d00de164c30280e30b7221043be8787105608ac13486510baa20c2837c32d2092033213dc6a502be09ec17a506d8ebe21f213bc277056141ae11c82f4a0d340942844faf9f5e05fa833c12d02994196380832ca0c707e42768516a0c30574263505f82a6135c258c69d096141761d384c6a0b7156480e90599f3e16f282bc1fd0a2d41561d38f6ea0a7059c35584c6a0a30da41f3504f820e05f2826c6ef08b917de0a38755101d17c62fb86cf0be1412e385832ca0931d043db50478e1a0cb2822c70d065a3eac284504390a217d2820c5cd06ba0f7a42bc7b910ad40fe819850aa07b1d4c3db438f86ba0e3a81dc1530d3a40e61f884aea06f139c20250358a1240ce41288548e871d0c06750318fc61ce2817c5d7048940b606787430be940ae3f787c2a0531a7425750278a0e4096365902390ba207a810cfc7203d4026418881ca00f1cb440e50038102021c3bd4ff980aa015c0ee4f4b9e96407a7f6c1c110693f9606685f30e871d0c42b4fd9909614aa7ebc5dd0bf93f3e1b4845c9f9702bc0674fc58dfe137428347a58f4a20a27ddc0fb0c3a0a0a7d6c013003e04827cec6c90aaa1b2a7cac20d1fd93e360228f8c84f30c9413c4f7989e23de27c4c64b200d0a9610282a49efb38247fc4f5d8e0a3f3a04cc03301313cce2aa8f949e6315547ce488986323eb2443c4fb201105562798154910b0c9c801488380ee3d72440c31f1fc921de27c8fca90eb0c647e2487184063f5a437c3391fb121a62cc8fba90c700e47be48538aba084a10ac2030429209e01f8f8884cb0824132420f8406083a197c319065d090e18f82428453081c114422d840e08b2115c20704550e9619e83a4903707bc7a0450989e214221afc33b06bd0d9619d8364855b0c74156421f840a087a10dc20504350876102821c848b0c7c12243a1867a0e82108c203042109ae104826a84cf0824133480d86323cc2195c31906550d3e19c834e8f7700ec799434b86720d2a1a9c33906a50fe619f83f886c30cec1b0436386760d8a1b3c33b06cd0fd619f83f487fb0cfc1fe43f7867e0fda258c4f309610f7627b83dc895b13cc25647618f761d823dcc7bb0f711e963dd87a48eab1eec3aa47438f761d0a0e0c82703811d76413875c8fd3209c3f447ad904e20323a0c8270e811d4e413875280231eb400847ab8f5a1eaa3b9c7ad0ee51cde3d687368f231eb43c8472990361ca240bc81b102d1cd640d87348fe3206c3f8485190a621423f3c8530fcd1fde43487f68ffb21a43fe47d790d21f5a42ec87710e9202e43b880a8feb21dc3fa4831910220c2396c8810e59202644088088ff322043fc47e391021f8a3cfc8810f3d1e4e44087929097212c42e481590962052403c84b100d1ea642587a88f3b212c3ce481390c6204a3edc8630fb51e9e43187a68e67218c399480590e220123cdc8710f3520ae437882a8e3b21bc38e47eb90de1faa36ec8870db921fe44186dc906b222436e4833910a1b72418c87f0db914ae418852a905f20bc295482d905a14aa415c82b0a551d9e41a852a8ecb20cc29541c18eca07023b1c76303811d863b381c08e5b1d840e040118e5a0042394c72900211c9639280108e471c8c008471d8e3a004216bc31b05ad0b6618d82d8895f13cc257444189ea110221fc4f5087d110e27a844287b713dc1ed43df89ee0f7a1cfc33d073d0e8e19e83a2873b0cf41ce43fb867e0fea283c4f10a0d140e27885028a0b13c428250178416405a808c1f320210d661a083588a3313e428c4ff1868e3fc280fc1f11f853ea63868fa89fb716647ed4fb78c3a)) (q (ReplayFast.packedGroup 6 0x1844613829b04261da47a8821f0096014c6168cbd81b60e54222837b04c2406c2024c8f8abe00f4218842b04261da47a891ab033e33d46288571191e0a6c10f803f0096014c65e80db072a01a2866c1e5219948560cf83128e8f04443a387c306a547661928adea31346240884c8381d2320a8e6c55f1f0700f41094c918abe3e0a641c60b07f52d465a88c9898d3473441a4c238ac219025a8ccb3039207446118c0b03420a3c6288b510536303262fc06b0479308e6208cb318460a3c6598c6d0646466c9138c5e98470a3c6114c5d801a09aa611cacb18e2314419292291846107c21a8c5d05362b0262ecc690abe00f4191832118ba32442c882130eda21142de8ac318d70bec5624c69a42a31ac63485611545317662e91d91905308e8cd8c22a4530c8c913c2cb158521b63dc886ca44b212c423522384d61e463c88766a4431c1c341886d0f720cba57bc2ff15ed487e022921d81e2046a90dc52f16a714fc31c4b5186460c941908b5116a60be45495217894a0fea397c72f0f8d32ce6598c40a38b216431551c39ea20872659cc3f194e32cc90b8c3b234a3e0c20f8cc49f0700f48e24cff86a63e2c2dc4b91857a0afc5c84ced88860d6c1f54cb3a42e33b46594cfda3862182676c03d064a3cec8d28ced1836308420e91c499db0c940778f3b234a33b467e8cfe942f0aec15f8a1699fb00f442987710f8a0d4a676c04519fa011420e842f1f0633b267eccf1082e3e0c67e4ce5a34a331420e8ce4991b10746465217a34a0c94653803d242e3cec8fc85ff042a1dbc4258cc519ca322420e92198cee18ba90bcc2f194e00f410a91a5198a1dc43e2841f06a5485619183270b424782909c77304293cc62c98f30a4233e7c2dc520f8b7248368e18848a41719f42c252098286043a5e0c2cb1781460e37a86e72305481e2b78582a40b18447f351c78d86471a901c2b913812ebe3088548971b2e3415e8bae988f0af415f8ada987f311c2a98551187d311e659855f188d48063f387fea3ff0a5c8fc8290a3fb1c842c051fba37a20fa8fcc323064a47de0778284a3eb048c0a451f38ac218e28f8c4b3080947be37386f30d21479601e91e5042547b633b8ad4a3d7004c00f811ea3d319a431e51e78cee0844854d0a90b0147963b587212309478e8408212a3c301f411e51df80de02528eec7210b05476e8e18766a3b30c8c19391d78b56021c11e4801900220d28ead16f1e6545263059148a1d743ac2c251d38b2620aa8e8c5990741473e3f787cea157154c8558214a39b13dc05981c0935f26bc15d89b0a3971ca43b851c987260d628e3c55904263e7c7b951c58e560d4a8e1c773042547062dc91bf909246f63b98210a197432c0be51bb8cd212828dcc071236f1dc439a809686bf15bc1af51b5888a46ce02c837ea36301dc2cc83a2a35f01c404b51ad833e46ae1918321062546a633a842d0c5d2ba617e8ae896871dbc425862a94332d0c15e8a18a34f184431c51a586460c948d1c0fb0c3a0a128d0c8450b6d467e107919da32202525e0c003000a08b43c5826a972b2f0415e8b94a3370c8c193918e95cb2c0c15c8ae4a3330c8c193909aa02b043c80a862e96c30be45b0519780de025a8cac2cb2327164c5af51918e661db2551c6110c812a5654b8a9505f62a8a8c7c07d046946362b28358a31700e408791899eee084a8c3c69122f21a5a8c2c3870ade2f428c1c5fd23030c9c1908260a2ff11147f4517d8c1603a41fc517b81e2047a8bcc56522ef0e5c1ac4b5596aa289415c8b62a2eb0e5c7af5173842645c6317916f90961dba8b6c09702d60c428b5c6050c5d45a63088ff0a29711d48a5516786361a7c418506f8e1607bc83746178c36185a8b2c69f0d95458e01c820ea2c31b8422e50b3816642ca8afc0a103ea069a8aec38b17a1456e0b386ab0989408e37f9022a17307b485c5159816a02dc0175049a0920cba8abc1510d3e0b5a8aac1ff10ed454e0fc8514a2a307f42dd514f8e1a45360f8850aa29704b43258440a2931dcc3b3429584c6187c14a513b8abe0d425f5cf43005e09bc15a4a658b9a17ca529c2bd22750ab615e812b0c9a0ab2519c47509022faa511ca2314da294c2388a649447288c5198bfca2832ce45868489141d44c68988a6108ee295289fd13f2281451e8a28b3509a22a328a2c4cf09ba2a1289fc485227d450e09c845ea11307b48445141a2822f4c2438a50a28311b42378a54a27f120c2358a66a27b192c341513b825644b289cc157034144de07c80f503b944d60d38fe302b208ea899c48508f62f32898c48308f2293a897c041023544b638281ed090e4222895c15b06160682894c69d09a63f7a893c32302b60772892c4e90a2d0eb60ae83ad098d448e26c847b1fed448615c8a6ca1b708e42f090daa23f17a406283eaa20704bc881511d813a0eac1e6511b8092047a88cc07d222d439e873834ea22f168411c504783e6411a85ec83121793ebe0f187410eba3eba88acf49019942fe85f80cc827f07c427880cf0e723d1c3968823027e142a889c03f0149401e278846f025a401c28551118b5208ea3cbc69d0d951d4e0a687530f2d43ce879817ca21f0104034510d82620ac2885c0ef04f9442609c845ca047141c81186c8a0d31bfc8345107868e0d14261510582b60692881c6530555) (ReplayFast.packedGroup 6 0x3cf45368f3d08d22ff2924c0af0f6e491e3a080cea48b17842a450fd89ce0e9c87e85170386071c26386eb0ef5490e0569115203d22263868888a48302bc2e683dea47f07fc38c8514a45b184c31c522780fa08ea911c1f70669448615d9120a28b0e5c8a252178c0a09a2711c3871c4548260729216a31703948c55189807246228f1c1991fe545762b08b86a28b13f427d8feb080e14c400b8f5e98af06648784c5587063d7a625c0e5082a4822603c4210c5d2e260cc811c94cf007c140410f8072043a42dc571228a315c53381cb180e457462a8c4b081e10445c483c510b5312e2b88c4b228a315c33e86f10dca1a5c9168a60a3a700f41c591e2a2bb299c7db8c3294cf45142b88c571896050c37886e50d2e19f427c8a6d09fa299c2318a60a28b20142b78cba9eb701f411c4f4b808e3d7a633cc67069534060f88f4a99ef081c2a691d299df0a6c10d4ca381d2182c9114c93804a005408d4c7d82f6025a0e5c1cb1889319e8728bd098b70e2c8ae90e5069d0766301862e8397076467181cb006a336c2a98c5b02d6319a62dc1cb006a336c2a98c5b18cf30f48cb4c5b839601bc01a8cdb0aa6319c62d821298cf164c2a98c7d0b7a319c6694c7d806a154c9064c6789f213ec26b9145165d072e0e5922718cd31262b090ae83b3072c1dc803519b6154c0ec87c71eb5076601a921319b5072e0e58c3319463124661807118b607646224c5b89f213ec62d877083b3336c0ec8c490a9a084a62dc7352476025a624c035188907660ec80351891076666d81d90ed2085462441d999ee3d443c38cef19b607643788c93056e316c91f8f3b0ae2087c14d8c7c99df33dc7db8cef03b21bc40058c93056e316c91f8f3b18fa182c14d826899ef3edc6778cdb192633dc1458c4918fa48d4074860b0ed21e1c134829b18b533de6498cdb0dca1bc468086910cee34047db8cef1fde33dc2098b24a47f324c66d86e50de2340434891eca47b15c42c14ca38396328c622523b82d613ba91bc5a104753d6e91b8caa99470f0c66d84f909f6154c01a84ef02d63d6c3e39237194601c404b9191246948de1a78387071632ec4028cce9eb700d49094cf98c260a2c6114cf383e61c341978fab202133ae1c3835094d71cdc1a741cb98663edc66481cb19a629ac20c8ce894d7072c6698cc3094a29ac37286f109f61a445fa4a6b99a6072c6618fb71eb613e427e84fb14d633e4679840f246d29ae66d867519d6106453548019002452a91cc7e907b9201627e84ff100941f605781f1189b41f4067485b8ae2313241cc83910b548de2528bf108da2fa262cc0ef05052e262b88c588397072c6194b878b421712535c4a509f213ec5f884fd17d2333c2378a6a8397330c6698fa10396129466441cb8116072c0e984fb171248dc5c381a7150948de27d8b1e971313ec58f84f909f648da5c3c4f909f60a345c384fb09b22e2291bc4db165d48d62a98216a4671294641523185963f6a917c61301de0a2c141522da45e13e427e922d17d948be27c84fd146548b62378bf6a45713e427e839709313ff67fe86869467121c519404d809a1c72914c4fd09fe48a2393c7270f8548a602c839306f5307660e87c6a44f13ec27f9215810e16ac1da51d98c260a0a8d6c01d014929ae27c84fb14d6118c52e51ab85b60c3a8d4c4fd09f63d728a1c0ef023d42be3098640a12b02cc8574805872a33fa246c48d100a1efa7decfbd065d410e81985f48e471ccc3914fbda0861ed27dbc4fd09f63e1a7d0c6111fd53e1e07884069ebb0d1c7db4f5b8cd23fba67fc05906f533ee2e2859f079933d60968707057e41e265ec6ab02ce0bca658c7010d3a4252657c55719fd32b627884d90c4e3d747fe868299431c3c34b4c8fa1ca160a640c71120ad31ee2a791a898db1d243f8810f08ea0fe261fc053043930f639a8f868f1f1fc43c74c3b8d7a3e8261cc6ef0bf902560388094986f128461a870f0ded30d62508659093130b60388591074130ae33b8da4984f180c072820310c61da43b787eb109630961fc862f08763086334849c983f164c1098fbd16bd30763a5810e983719948a14c1180b20e02607c0710b223d6c1d047a784260c0c3d3876c981b03a41358c09042530167aa876a96a3184451dc4b31fe1088e6208cb316a2088c6368c0f185600e40718a3b195e30146068769187e084a606cc5103b60c9c1908f510f0e09a429185ff0c16087c656804b00a632f46504c0b8aba1814109826918131e1c3b44c05996631b4628829b190128ee6078cb318da28ec61583230642109c90a8cb0947730ac628832519020a6c51d422396a231046598c51064a00f42af8c251816301407182231812303414d82130ed23d443c382690a4617fc305821f1836012c0298c11183e30742158a3b828628ea60fc323064e0e54222837f1fce14dc012823c8447088c6068c5105364762609d0650e5a1eba111c0e30abe00f420f8431085610d460d8c1f183a30843088c0d18a20a6c10987691ea21e1c3e4826904ca1494291821b043e088c025805318220e54222837b080a0f5425184b3074a304a612c323064232446138c250862485463d4c279922309c6168431187530b66488c27235a33ea613cc8f184e46b461c4c2798a215c42af803d03b60c9c190842f082e108c61e8c35186e))) (q (q (ReplayFast.packedGroup 6 0x293c528846714a94cd68848a22a27f15dc1bc4a23a27e288a13cc13504f11b3662386cc9c2315c47085333857e28925eec7070e162f725d5c15302a22eaa998c07b00f20772997c04701494cb60098015018d4b0602d837c8887192c1ae92c108854cae2d28238a587020c0ee5033a0664b0a236c46d14b54ca60e682b49773121c2408bb8929b0af44a65327857e12040a4532589a2054c7bc494d8df6078424081070c4e47d245ac8b5057a253298fc1e907194c0e6088398956311ec23b8a048faf1fa43db438d86ba04b423f90750fca1d3c3eb87fd028e0e3420f843e90eb02b45584149820e07ac17f84df10ea1ecc3db874f0eba05228fac12b0c9a47d2937c2ef24de0bc2977d31f05694ade26f92ee8d131a2450992b716711a26344930316414c8e2489108994708246515321892a454298fc1cd05e94c760f68caca54b166c2e2520181664b1c90090408feb08341594149a54a052221cc481229610e43fa87faa637459c34f82fd10e61b2243fc4f520761a74405887ea1e7137c85082fd02a243ca922c5e524894c6654482ff167d4c5e37d86270d05351e26d81070a0a351c0a3531594121194505531385722b9a988c4ed20ad11f623e8b11142611fc592447d88fa12242408b0688fb281423e8a08a61f0d1c1a1890b183623da986c04502354c2e13882b2a6131b8c37786350d214c1e22d8457026e0df2982caf905722b72623c3470686115a572cc4715c94c0e34492b714114c0645688b10a91248e48f89230a91245e48989170a914bfe97f847108ca2c9297fcb1d08fa2cb297ec48516414bee96d89fc8d9b3d1422e4689890211e450746858d121b3434252f987e23b9a97bc15d08154bd631386c88fcf11743f38456a5e7020411c508f9e1e3b141c38ee8825f02cc097908ea5e3189c51452ef8d9241b6836817ca1bf437c8b2508f86ba194c84752ed9d0239dc1c38e6ca5d72b1415f89fca5d303948c452e782ba13ac26347238e46025a8fad1f50d054b9616d8236a5c7123c28c52e184da3e1296fc12f08814b76550810717014b6e53a810715954b6659c82bd15c140168028508a5af0c1c1428292a5ab34a433b8d2ca5a701641f352d18dc61bbc34852cf8dfe1364283508fa11e0f7a966c3f108812e9615f82b9174949ee2b8858090074b2c6eb412382560af4091927a8fff123c88447e78266102a3aac12b06ba194c22187ff10061f9c3aa9041035e0532717ce2f070e38b2928d2511d994b2e9298dbea58f122409692c6855704ac15552c9898e13040b08fe6a58f0d743258442a58b1c2428552c38e12140a960c1b907bd4afe2b790aaa57b00f41a952bb852609cc18952b99ee204ea95bc47b090e2c92091c12302994ad615c8ac0a56715d41b352b18816116a957c139056d4ab62488696a387470c3b452ab803e01a2954c48522991cae01e872aa34346843b6511583e2120c88a850a987f15d461f52a7838a1172948c1c50b7544c607b91308c47188c415472b8e56239287ac035187a477a3cbc15321ea1e5a881d291098d06b616d8292829f098c881414b829e06b40a552a5836605f2951c4c909dd4a8616d8312a53f1c1c83d529d95aa26b415e89d6a5372b545ae82bd146141ee0f5907a8fa301ec3e85299808601a294bc05708bd3ff63828ffc949b29345de847b17754a560b382f490d719344359000a527067c052529182ce057418a528f80ba11341bf513185ba0a0a86ad0d522614a3638281ed090e142a8d6c01323591cbe3978e228fa3061c05247798ef21f4434c528b870a373293cc47520cd1f5600a9278871f0d741c784430ff21f52944cb11057e2be2943cb25057e2bf24ffc2bb13fd4a1637186ef0c6e1a42706ce0d0a154a0e1ae8442a50303bc140527f804a02927fec4831ffa142a93ec735012949ee3268686a4f300740345089825a422293bc05906f949d630280e304d5323e647834ea4e71604310882a822304440068096a4e3038c90b526f810608e2936c9b913860bf44ea4ca3867e328a62dc55118b547062ac91c0981b182c606500783da401a83fc1e920fd09e62a28278a433153c90c4c7d80de31f28e9c55123a533d62388cf4995b1bec65650b9890a42e28f2c55123c940060f490c69f1311b47c44a6da00229b2921c1f1248549ae06d9112a41300e410951578ac21712899c41b2411388e2a88e22a24b00dc1a950d5890e44ca822c1f1208940ee26a903a91cb157c4724135826a0ada850c2fd22ad41960fc9124875b13ac1d6505d83ca41927eec1f921a925be0f390a092cf13ac82e48858d5222124aec3391fb921de0fd887690d3081c43448638406218a406c70d1019239601e834e91a715bc2b88e0e919f234c467896705f22392467c2fb05fe233a469c95d12de0bf44695269861e0c5c0ad82f4a4cf01bc2c9822aa1c713348715265875602fc1f35263808215941c98f5e9f0715447c151098cca4422812c4dd204932b623c8cac85571934155526182ba131292fc1f90a250ffe35183fea4bb01741bd525b839a07140d143ff82ba0ffc27584c4a4b313ac20552578aee0df292ac05b03b9494e1c38dcca4a33bc41c38f1ca49f038c8c4524d8ae20872925c617050513fe27f80bb03b922fe0f58148917b22f445f85489e7b07940f781eb13512ff640987ec94db) (ReplayFast.packedGroup 6 0x1247af540d89ee13cc5ef540b803200ac08d540980b226daa03c81509c550163888510a807167c2a45401806e0e7c3ec834ea7ff17e437b53fd8fe2217a8dac39523690e9627b84f300ee16641d253fb80de08aa9fccff120a6489a408d3d910224f729fbc70f0bf94fd632c868ea7e7036c4db93f1803e046a40cc4e510324fbe3b9901ca7db0e5488753eb833a0a1c08e53e9891e3ee29f3c04124390e7e27b84f3073d4f7627984f127b94f960b5921ca7c713cc27a860307e92ff606c84fe89c313cc27a8603083213845fe83f489c313cc27886bd083213829f0c07f005d4f7e00f8fe6a7b713cc27a841d0c064f6c43753dd8d7a13829edd02b07e90d8638f8360a7b313dc279859107390d7e27b84f506bd0e7e038839ea7af05dc27153d589e613d407283f690231f244084c55809231529e9c0f1005d3a561a083551d294f4638a85109faf1c547eb53cf8c160ff29e6c2bd0b094f2e3058268a79316441d150038bba400c88b53c78d7e15542db53c5864a196c37b486b891221aa9e1c6590d214f0638a85dd0a2e071c1f553bf8cc21172888c2e3222145ce2ae9172a77b189c56a53bb8c32185437b53b98cba1bdc30c845ea76f183c30686f690db07bc383886d065d4ed634e84d30d894ece08a8117202540be059902ea14b1c340f990a4a763195c32a8548a75f0cbc0dc87b30e9e4e9a800c1ef0572437480053ad986a1a429d5c5a1244d412638993a89d1b07bc8244e879d0e3a3420e8e70a05b07bc057870b0b9a40b27e7c3691f9e07541f55049a092033a45fc12d0c961c1c19787b30e9e1ff443388bf22961084341538d84c203142f4938ca7530c3491153a783d2053281ed03d26ad4e96384914ca7470da488f53a18e064534410882310ce214433f939f8dae17d27d4c2bf1f514e76228805d06fd4e6e32c845c8807100c26453998e2212542885307822e028c0d447e78a5a14c498387e70816007c1be53978b3e0ed29cac379227e4e4e2bc86f6a7230f441e6938f8ac63d7a221c47108854e367b78bd9049d4e2e02d837aa71313b4867915504c14e1e0f7832ca70b07bc3858ba3a4920cb2427c7031745110e2e687030afe17d442788550ffa110a6b6cd6d1af53b7601c82131eee042a769cedd08363b4a221c7e908852d4e2b08b530b894e0e1a283410a8214cc2e283caa70318442024d939b263b8a9bfc4ed24bd4df62e68856a6f7192c2389282a0df02bc83749039202240c01753798c260a129bbc52d0a6e1712635cac318d62b5a9b1c59d0b892f1e3818bc6a3171c442dd41138abe107c8c5410d8226001408651cba396083a6b6cd61070e35b29a9ce6d07163a027c4c4cd1f114c862af9362a43f066c90f4bbf8e0a2efa4ddc1e913754c2e32f930aa55f196c95742ab857a0aaa83ac5d720e94a5e3889320a087199495743ad8d4e0eb2613c421184d31b60728c6c824f04ac0934f8b80b24a5a536c5b51f160d2a519c035208511b6536846d26a62fda236ca3308d94bf650492fd160d4dd65048b2108de2c729b9c46308f6282a1c2c3851d7a0e24764438587160e147764e939d261cac6db525780b2495a9b8cdd31a4a38d48a08f0ea6df0da4884536d9efa382421584111b0d4dae5ec83cc9e5308448b786329bc7158c1ac43e18aee0f8493b47c190261f026c9cf29083e364a69ed36b1bc634f29b5c41d086a34d29b4c03b007a34ca98ac1071ab92e86095812d174140d638490350be541b698a847308fe2c7242bc857209533d60f58cf490af215c83651d180ee4742840d1cd0abe00f484053678ab637c26aacd511ab610746aa4fd381ca107c7e95365852e4d5414853638aae15446f74ee18aa615642af8ee0a6c34874149535fa6be10d420f8e8aa6bf39d42108e6e9bc7107c6f1535d8c0a18c29adc6030c614bfe6e08d310842372a953c3f1020e35d251cc2bb1471467e2ac854d1bc94486301862a8c3b1874953504380de467a5dcc5590425294697f8a5095cb2b945014b8f857a2e3a4ffcae513fe284a526c1eb057e4d5a523ca4d1772291a5e9d137080d2f1e962857f20852e8e2bf85f494a329445e38bcd08d22f4a51ed12117460afc51e5289a51228129accd83083a359a8a0c55321e9435686a9140a6af1c2c197472b8abe1caa523ca47149122d622e8a22916722cc15f88b4a14b42947d4535581de046a523c479148d40fe384903e9f5707cc386850b1f56411a9a9cbed08de29829a8c571215511b62368a5ea69f10a48e9506d8e1617ca4b7ca05020e2c1a365c69f02a21b2a257c69d02a6135c25746cba0da1b2a3d2c96f0f4a427a5d1d12117454d36313847909b2408a9a5c85d22c94d262449000a68f014c10f504f89be413a1c7c57f0c9604b41c74e959d2a152289ec37108bd2efe3838bbe90db21b489e49bb83d607844dd53459d0219d474253439cfa4ca678986771e1d401e0a89006a567217436252a781f6102a4f4c26d26520bc24f1d2a70b75277e02992b2936f00fc03449af936e26bc15f82bd13bd26de4f489b70572278a9a0c1f90b753e5e19d85911f2d4cfe1c39206916722d415d88b2977f1bec5df50df89ba437a99ec03d0072359299dc70706554ce63098280974b02ec1f34a4b8596220a51fca3f0576292a5cacba517294cde09a8bea978f120423a8bc694a3)) (q (ReplayFast.packedGroup 6 0xd0c1a38459188e230c0e286e1132216ec4d1499188f626426c4cd89090e11e445d4d899b1223042408988915713b44554d8988c2311c3708343068e4a4422c497f8b9e25fa6c0c1e502a605f26b9c69d0e021b222ccc0710b3208b20e9c1d30ded2d861a0834716c252ec20d84311d9d2d861a08345068e35946b98d811b12129420b8b609eab196c159478985361e249e54dc39ea24d1a3c5d4c912611e263c48f55268d09ae07482cb04d61e2c7ed407380e6370aa5cc0e51db901ce1a08343211d0136039804ca3b713d427983fca37b46f44305107840615642c891da96c30d141a38987220e52d4260899303861b7c28a94b8952b2a545b054dd9f7213baa6dc6ff26494f36a6989429ce339c47814dc39b863afe3958dd29ce3107c6bb4e0b86820d0c1cc4dc38682370c1a08e0b0aa63b62705c3411c160d041a18ebf0aea151429985410a7608443b4876b1db239c49808f510e424f349a3520f8ab2483aa2bc26d05660ac43749456a68f15d49a34d8d9b1a107c79154d983e21c3428588231e8e206ca6282551f9624ba451c4cb09ba133c45154d7863a0c7c49554d584ba23faa69c343068a2e929b6c46126d953463878690a70713b49c150d189ba079c37f84632076434428354c586860d14a5744d1a98a134447354cf83e240d2a66c9591836265aa65d4cb114148fe24a923ea997136c26688a3911a52d445154c984a223fa268c9a509a2267aa63c5cd207d5316a6284d709ba2672a62c8e3099e237aa5cd4b909be13744c454b991b2136447148d5a9722352a61c659188d2f1e27494b48907120c5e354c18cb21244623516585fa4592a5fc5e906860d1406283eca97b07340e281a49e57071c1274f259e4a107c6c74f219e423b5c20e8f2aa9770d041a38f211dae107c6c454b9870652de011801b00d152d60ae9106a9671bac1f654af8bba0f929c1d0cf27052646243846f295e264432c8984a9630d0c1a3812b025a52a2a57c46108de311c4c254ad85e61b7c9d454ab84da511aa54c95318362612a53c255047152960ab81150349528e313848123e952860d68296952b0bfc54a4b6196c22a52a4fc2fb26995276346871aa937005c00a818b02d152664fe8485158d525e37b84bd28c952561de877aa92718dc34a5491856e15e433291b2a91f3b1478984351aed52366bf841f1e15522e26e81e720d1522604283b4a90f15e432c91b2a4af177492b548583fa462a5d7c34306de2ebca3954838b36167437b53418e224d025aecb5d14620ae45b654819b86377420f8d36a8ff04cca394ee18dde1b8c34b43b3817e0eca6e4cee1264237242a68dc6a3bb1dac29091dc9bd3379433b8de8a8fb1c4ca27547b8266116aa3cce6f082639d2a3bcd6b084a359aa3ac5790cb20e02874c95d006e43a2a39c65908b551c66b4842d1dc551be916828ea8db15442b88c8e9b6336b433a8db09a7737a46db828d1a6d31b620a8c6c98bb0b2c62e822c87670ecc3bd4d0f9a1e05dc69d546b8c0a50daa34c4b30c39482e2b8920aa8cf021c2d58238a8cb4eec20554638aca1902a30c6110966102a0bfc15105fa05fa3cbc4d70f2d517e297853f0c81431e15c90c6a8bb06941e281a0a8b70c9419089fea32b10bc8925085a32a1df43b4901c84331e1c102860501c620ac38e8219242d03363db87e90b9a02bc84280af0f6e1ed43a08851019a299404585af07a142d627e90b4a7a7185c14250158c06039480a539f9ee2047a16ec2dd050929c65ca8a70835f01049e940d187264632065c0cb035e0342343c7030f661ed44338851273e1a1aa2cc31d02561d82a2bc1cd05e15156380815309ae433287fc1ef015e43fc9205453892a3ee2a28c52d0a721902961c7132445020611a80812585513e32d8696a89b1214285535f896a10126aad35f1aa9437630e8c1a8297052c0f590dca79703a49e54c0981d230249e552b98aa6084239bd2b903b9024e39b8092a6cf0f349cb83d295cb18748b4829093ff27fc57251918aa24d9a048c03504264644048544b9e26107478154498416093aa23c65b056909be13782b0972f43240d045b783821edc41a9445172e412c2db54458e021bec1615443806605d404b52118ab2484480e527da4fa1dc2a20c2b9142127fe19489fea87f036c4db543d9ee2435aa1dc1eb03de26d2097c5d7025d50e62c985bca86f15c414d8585106e3d443c3821f001609a272dc28d023933f62ae8cfd26b5353e072842107f7180c1fd4d4d9cb6353c20e8d4c9cb710d420f8e5aa387470c109502389ba079c811543582ba07e427481a482ab134c0aa50ef89aa43ba85fc0ad217d50ce32c8456a863202c3fd542f864e179c37b542d85123e12a0ec16528394f8601f93e0a85350a42fe46c790fa1b1a3e0c7c109c550aea0b9403098d50a63878638a67718747bd516383fa144a848c6c921224cea7ead1630072038c7ea541b86d2506aa13c60f0c224982a11c16720e21024a11542582ce508e35582f090fb21f43dc832ca84315842fe541f8a6a151c31c5403868a1584a014fcf8dc61b847e7541d82c200baa0dc45908ae0754849c6ef07d521ae15e886a8657424c195541987ca0f9c37781d508bd43b61f283e70dd643b2838c16720e1505e35186a70a9150562ee877aa827157420c86c126b5504605d83eaa81f) (q (ReplayFast.packedGroup 6 0x39c49186270df60f640cd84f70a8a14cc31c815506860d141a3896512e64c3c838899d276a3bc443988c307ae3bfa2e8c34506820cdc26585af07950f6e1a2834720e22f1c4684337866e1514299863901ce248c31383db005a0d0400d83471e3212c67668f0b09da107c08d94c287b7039c49186270df60f640cd84f702aa11941a2834712ca25cc9879071133a1a74364887910e6219c46193170bae24dca6482bf11810cde07389230c4e1bec1ec819b09ee1514299863908ca0d0c1a2833707b625cc987895911820af498b88651dfe3bc41eb88c287b70bdc1ed8fcd11fd0f6e19b82ff0652248c45980e70c4e1bec2a285330c7211941a083471e323b3478588ab083e07ac8fa84ed11990cde1ed8343068e306c19b43db86860d1c60d80e71246189c1ec85450a6618e40aa834512ca265c83888bd13390f6628083d906860d1c60d897e87b3055447d84651246039c49384d91cba208443388250e0a066c27b8345068e41c447b831d0c9a4c5c15d94c911fe0f6441a869d121d0f6612e893c86970fc422081b32051066e1a580e70a8a14cc31c8155124611941a08345068e0f647668f0b1e26105c20f8f19299a0f6c37d84b112c225f48388e5d12f613bc40f819b10ba0f3c2d793b489630d0c1a283472832126a1edc343068a0d1c4b4898320e250644cf83f113310f661a580e702aa248c1a18345068e189c3148e4112d2260c4d29071297e534ca6283e5133e24fc45489a70b8e133492181f1181e40d21a5c0e712460cdc9c188b8866f039c0aa8923005a006c1a28347066e189c4b48999118a41c49c1899f02364a9c473433781ce15142998639005a0d0400d83471d9a3c2c20f8417299a3c64276811a81cf05544918345068e52a44b1899320e21bec4c384f30d3a1e2c073897513160cdc4c440e793260d1c1a2815512c641c44c384f301ce0cde45d88d681cf0d141a083d91d820f64232892313260d1c1a2815512c641c44c38989099e397440e880909621a7425680e709e61beca54878b1062174c2e8888b066e2284312862110561d943de87f106960f6c1fc48a18a8a14cc31c8d5e87b32624232892313260d1c1a2815512c641c44c384cf1cba13cc37d881d0d3a52a43c588310bae24c42e985d10a8a14cc31c834307ae0f644bb8ef112461bec44583370c4a188441587bd0696449488a8253114125de1a083431d791e2e18c831f0f15235e9c188d891770d1c1a2815512c641c44c3815309ae1a7449186fb2952119445d94b103c2235c4ba89771262532417f82bf253d25de18f8c6891af0784a588343068a52fc1f38931014e0c7c7bc48b986860d141a3843b283225dc4c188d7129a22e2406c64d1019397638285029c830d041a283471d82107477b4d5f868a3bfa4cac64d05761a0a45ec3f11e1505560aa9383117905560aa88bd9abe23220aac9a302aa2424a5a8923124e15142998639059200b4014854106820d141a3862709b226547fa88bd29920a1411e8e5d1c820b2c75b89a183320f324bfc465093601ca406c2bd263905562658923124e1bec34f831b08ca13ac45e8155295226244a984f11019055626584eb02aa22f44918927134625fc32688f692ff132c4bf84f10df61a7c18d8465134220d24bfc99529920d0c1a283471de6506449e897f125d3bcea6a89958d3e07cca4f4155917a249c4918465132a3bcc4cb930f133a2564a70943102a93bce45e8f89132b265449189270df61a7c18d8465295226244a9880d931625d44d087b7106a175c49894c905f6203245ec923124e1bec34f831b08ca0d0c1a38c1b132a22f4a548989131625d44d088350bae24c4a6482fb1fed2686412850293171194a5f94d3298a24c4450898b274a173c80448bd86860d1c60d89951246249c37d869f0a8a14cc31c831b068a189ca728997261e26740aa83f10f5a3c04779883507ae22f44be94c5134153961a1834718363e2648589231f12243a406c2bb1019357e6af89269ef311941a18345068e3de44c490fd28320f944ca85c71fd9357e48482fd124605ac2a285330c720b24016834100360d1c313811b1abe0c4c29980290a820d0400d834504ba171412d80a5079d21ae381857f10d5538e0f59356a953248c1a1834729514dee68e937b1a4553861f892dea953192c32694a8927b17342eb893c9247151429985410a76248aa6fc1f31f9552b60ad94aca977046c08394bb299b3584a61c41d1afd52ee1a38d74a6f710746964e0d83da38321edc81d0fc620843fe937b06ba06e41ed488d83c207a444648c3868a0d1c41891670d3a230aa3cc1f11f8d516638b93a8a61f0d0c1a3864b0c9a5332882c30b2209265627a84f3132922de05780ad116d403e17e900e92ef0d0c1a38951183625da477c46503ce141c41484f111de0c7c0568f7928b204b4987545584ba1712499c343068e24ac60d89328387070c1794c698bae31a2959d2b3103d432e38687011349362617f9454988f51e421484111d1509ae305826a930b1c04746497386320c7ca64893692e30d7483a48c3933a41c44b248bd8b9a173c45bc97d297e24da232c8bd118625c445b8465117525c6234847312e1230e2308e0a917b230c4c284610a8a14cc2a0853b117a11fc70589729347151429985410a76245a4c8d0cb270d230e6c484612986) (ReplayFast.packedGroup 6 0x23d23bfc77f05f62492015c02b0032047a3bfc8eb004207c42e9877f211a411c924895f02aa25e426789808eff0bdc3bf88f880430084489488b89b2227a3f8c0af1d191e6e17d88f8804323ac129802080e707bc039478b83de492482e476583de4d5a1c7c489071d00863b2820d0042082c47586e3049e073c0e3871100560064a0f878b09da0694148811e8f171e2c013801901491e2e3b2820d00421b7c10588eb0dc6093c0e782f50e221c643c588cf283e249448f89070c4e3a9a3c5c4ed1e6d1d9610680210dbe082c47586e3049e073c17a87110e32095429a854300321d94276925f0b8a1e2c8ba83d28f170c3ca0f820d03320a4a3b2c20d00421b7c10588eb0dc6093c0e782f50e320c4a010c8eb20c6008412887650efe0c5c3c5820b092a16ec7708f2a8f17418ca05820d283e0a4a3bfc20d04160bb417781cf0dd651223b2d40b119e0c4c48388c7262a22b23afc4e7076918a60ea824e8c4b07bc9be462185f64e1a2e9c0c50bd251222e8d0cf04c105560b381548a8b178c12745418dd21b8418390d305e114ee1ae87e30ff20f7c36b92828043006401080688a6703fc14a4267843e148c13344d185e20bb42d48f5a89631a2c34686f6895b10c420f8e888957195c2bd44659c123df49b68d8c88833c2c3058e5887b710a42098ed0868b1094211840f1da90d0e68c8ea102ee35720aac20d04161aac17a40e797060bfc54d40238e163ef200dc023003501ce9249356804701cc01183db11fd01ce232807301ce12544d1402388ca01cc07384950a8a14cc2a0853b122e242445888f300461c240aa8ffb01ce4124464434187e235d2016c3f11b0500a6385900080470d1400dc155005a008c014834100360d0c9768902868b119403980e70a8a14cc2a0853b092a245c48e94d500ce05542328cf309960d14a6543db82aa1194852434588ca53620aac1550a8a14cc2a0853b260105560aa80db04be14cc2a085c506890d1e9e184990d290d161a08345079d0556a5b8155068e23fc15c88f701ce0f640ea80e70cb60fb486581eb0a8a14cc2a0853b06860d141f38441122e24241ed89268883119444c8965095625821a3d4b706820d0c1cc94b701ce124c24a825d01ce1c4c29985410b8a11041a392228883223422044ab815e3132220c4650a8a14cc2a0853b1216245c48488c9025a351a1edc2fb22450d1e014834100360d141e59293079d0cde3e491d084871e6c3b541b58e261c3c1304155868a0d1c8388155057206d41ed8957066e225c255892b09a225643868243129e4aa47a4881a84870d1c1a2907112ae0b24073846512a6438c2668821103a1ff43c288091c16124c4aa812d07e2110421f86d30dae12b444084b10485134607384d1092a382a268c337296d12aea5f8951095609544ad44ab912e119438584ab12b245344118f4729bd12ae44b85cd0e1613cc0f5831901ce53044aa812d21fe033c1ae8739129e1f8c39683ed07ba19142558830866f055415c83db068e0d148388957059206d4129892b066e097c4ad4337a9a625440f580e708ca13444ac94c1252e25544a7812d06ba41043f287fd066e10fa268d2c5103a1e143f1902f212a41d485984b1a68e1dfc7ed43ed8e22125434b43db87b623ca0fdc31902a6304a0dac1550572039c0da94bf03f602bc268895083f7055415c81b503f6094c44b433787e2254a0fdc0e7066e055415c81b504a622520dac1fb036a029c07380290a820d0c1a280ad015e24a449794ab04da0fb20dac1fb096207ec05380e7005215041a18345036a174c4498895295609b42e883ed839a0fb4375906a8ba7039c0fd8347068a41c41a194d30ba224bc49b893512664a5c496893106ba4be22e8c0e70166134619b89428963039c19b894a836b07ec0da80e70cb6029c2328343068a224c44a88a31fee02cc17b889d296627a20dac1fb036a0d1c1a2907108ca12c449a8933099e404440e880920520fc449844b181664f341edc0e7066f09b47aa41fb86860d1449580ad0166225c5d2895082ab0d1c1a2907101ce532447f871303be055419b8fcd066a13440fd88d909620f6c44881b51f9a02b445b893f0dfe23ba258c0e70e260cd40e285450a66196ca5586410d210f6ea6488ff01ce1c4c0ef8155066e3f3446c85450a66150429d94d712a604ac48b8347068a41c423283db133e4c9412e8709134d0f6e23294db121d0f6632d82b687af1bfc283433791fe0c1c47941df8612488a0aac0e711fe0d1c1a290710cd200b41a0801b0686046c19b83071f9a055427781df020e359c6b78f2523ca34e20efc465005a006c08d8347068a41c447f83071f9a13bc5b080e70e260cd40fd81df11ce237c47188d5259e124c41088db0ffa0fc409684410ca6515c466433791fe0d1c1a2907106860cdc60d894b1196251c4a281e102a640ec868880f12921d7c7e682f7209d0cde2a285330c8200b400d811b06820d1c1408d4312820a6c4658d4d020e352a0cdc1fb066905560aa84cd09b6237a0aac8e309aa2672073c1550336239c07385450a6618e40168341003652ec462419b87b205549c189a482ab039c0aa819b066e137c1ed83d703360cdc07384df2706237a1ebc9230a8a14cc31c80e70c4e134c78c89230a8a14cc31c80e70c4e066c016834100360d1c258419b8ba2))))) (q (q (q (ReplayFast.packedGroup 6 0x2024bbc01127a525d6008942e92e70044a1e496980222f4a4b2c0112771258e008924a92c30044998495f80224eea4adc011276d2566008939492af00449e2495580223dd24a9c011186d185e008861692a30044893490d802244da471c01111c5227600890b090b700447fc483980223e32402c0111f491f4e0088f708def004437b41dd80220772378c6fb25e91b967b790da89fb153c41c862e89f71c4424893f489f3168411b946720a5004627c8ccf1fde19a466d8805197600448f28c44802313ec6698cab078632ac27d8cd3076e1b940088ce919c6330c66785550b2213f43e98cc88dcb48ac65544fd802232ac6749229197610f42098cdb08c2004467486e509fa1bc433a868f17d91f4e9148cbb06763edc8d491451866227463a8ccf0412336c42d8fd918f51d2e8ce92348397407401a919c802332ac7d091791992333c9148cbb09f6334c1e280430aca0edc7af8c190396039419f803318a608141c1890d00a61f4c008874b00e2312c64244f989f213f44a0494f8ed61c84903494b8c0a0a6c9388f6724311cbe39793469293009411d494796d22dac2678b70928b0a6c9e547bb828600ec60e87ba924b10f448691cf22f924666e18768922f010408c48978596225a486c43d0d31241e5678ad1099e2b5a482d3c9001a0fea47cc55d26b923c6108876f0eda212c42286310a4a3f02453c55100760d4a452c039215522762ff86030c0a3fac63c44fb913a13ec26988a509f22cea27dc8a509f213ec59748a5913a13ec449489d89f62c7c59384f9099e2c8244dcb27099e2c7a449c4d9099a2cd2447c6ff21150d2e43d87ad10f21ff41a5488d8ca64b7a2a0c54113d20ad436f8892911717ec9ff479b8b82170c2a447278c6e18d42a4454781de0a2c08f43f981ca107c1fc42d98ab610bc35e872710dd0a8e1428281051232f20aac1ab20e10066492888f028a1e6c4a3825d02aa051400c88f1060e0a8c48690fd004202b42a385350a8614f448c892f122d0a8e01080ad028a0bdc18f84f30d3a246446388f90b9e078c0a9888b1f4e0b643c2872d0546220216cc14505ee08343ab82d89117051417b820d0f461e7c3ae82d990e605f47ef80ff111900660138019014a055429a85430996455416c83a728aa0f423cdc79b1116226c48984d9120d226e3cd888b028a0bdc44e488b8bd605541ea814505ee433c87e88fd118e24340f78701065a362426b869d0f6e1ec484b87ad10ba417c7ce888a911b187c149488b985a3d647c947a18e1217d23bfc0ad125d0aa6388877b07ca071c2dd849509220dfa153d4391eb246c20aac2a702aa05144a388c6854f008415485eb0efd055644782a902aa241449286fd09ee23e434f815103c6008405685cf063e08342e987a10ec61b748508125054e22320aac88f02d60514478830702a90aa6154825d12310aa6154814505ee2514452889b211a222c4534945922600840a282f711fa411c40dc7b70e82206a154c919111e251412e8155828a0c4c0aa8021015a0c7c48688c7124a241447e84f30d3a054c0f1905d0bae1c040fd87af024a20c432282a9056e23d24a3c30d11e12516010823f2711250e38c906292834dd49b98a0f08d22ca249fc4eb013a0ebc1e6493d80ba495249bc1670d56456c20482f08faf1f5c526493590521ee47d44933818600ba498c1f1269924be0f89020925b15748de921892571a742678831103a0f5a494c20323951de60f487438e86213a2c4c04922f5161e3bc93468a37162428d85868e3b15dc9c941af9ea2493438e823f18bd006e00d81ae924f006ca15492380364f8248ec01b282d243e00d941c9217006c5cb490980364322481c01b276123fe00d93b291f7006c83b472580361c9247bc01b266d23ce00d924491df006c8ac48eb80362faa473c01b16dd238e00d90e091c3006c7ff48df80363e5246ec01b1f61236e00d8f4291b3006c7a246438036190a017c01b005d152600d85488c33186425a840c91af00e4302917291ab139c43b48d1898a4d9a1a6c0370699233e32c84931941074e0e881d29153079c45448a388f6228a466c1ef065d1886380862087b710941ed48cb86522a52464c0bb292923160f6944c84f3151c13c48c3851a4062460c61926bd0b7607b82dc917b00d442948bb8ab6465245cc55f2321100e2a9920883e707cca1d426f826209ba0b0c161080522de03e9110876717841d948b3803608fc0109012871b175c1c648b18aba309a365c2fd0d9522ae0f3900491531bfc86f48a383c2351a3aac4730ea9049e10481269143078482742798cbe09e244fc2bd2691227647e908d1225226605d877a8f3700843bfc23f04c10b663bf84dd05b11dfe46e84cf11c10b6626b899a85531ebc3c287b7063e02b40f788810552070216bc1f909da0bb2112c2d7044a0b62176c7110a2d0516478877f124a0bb447e8701041a0a3c14880ff115a507c0f58f55065a23d43d982b902561d3c0a242ed91fa0834105879b05fe0bb40ad88c68f371e6c47e48978c162f046064895841a3d523bfc20d11e20a443bf941e9127071419a489183ee430a152c4e722a9089611282a48eff4124106940b051d174e7a38fca804323ac0108253111d008601088eb04a223f2010c02111d61dfc0f885d3208e492448242a3841a0494151888d8562) (ReplayFast.packedGroup 6 0x3b5620d8f451da942466d290811cd92e4e37d909091f71fd447d465d8cba115a51eca3d17252dae5b58b5b945e0ae45ad4b9f94c60ae45cf516181ee07728acc27505dd0cae0f287010655403646c845a9feb018c32188d9121a117a7a1cff51e8640344c545098dfe4acc284491f915a247c15f88fca29b4bac56a51458942332a88aca0f16720afc57f49d993b21bda883cad7228a2b12500ca01140522a617e88a8999f2c348528af8813f026c04f802e83a705740e94b29a22a2c92235d10708d62ca45074af7828a333c14b4ab1a5fa2ac4507847f16190be617c8af6a28b0bfc53a5137a14a2ce2594c46b08e62ca2500ca1505f6280283cc115022e00ba7d2c12d20f1074e0e881d302b63e92897cb1305fe29f2893c53b0e9911ae883846b090a282a88aca13020e2a2a883ca05161a11bc58444bf897e12dc9c8474b806a1d2a820c9092081438e8d08212a1c32be47d58b0c96672ccc5924187830e03527bac71d1ee9437e19e9106a1b7134c59750d98dbe1bac2fe4ccf822e333a869c145034e06a402089089b0f0dbc1b88d86a1a3243c26144bb85ce426a0b1d0cf0935057e29c8163097600bc0af8fd0869b073404488da812700dc049834ca1971024232416585e6057c60982ee82c705940b186aca1930e5425550c38fa644ba85ac56120ed409e37f9026a15342a410a4a5f94ba297c2678a6297670b745d950b18fa6046a63cc85b18f1423e8019117211700741c0507792b618e283ac38b19ad25964b293bf0a91340e01d8d028cc319842bd506b8a922ef63308bbca09f13bc9b35047864607727c6c1991f1a0c5a61cc6e118713e361438f8ca0832e5c189502b8a5a14e431c50239dde3b2c1c38f1a94db155c21786bd14d94086821849c98eb4a2c6df4b8d8c0a376a52ac01118ea0772521ccab2786256251bc97705251dd63ba934681b3036452a8a370576290a30dc61b052103665c682b9057e2e62069c0d901a5315e4b08c56a02706741e6501180924e3a804c3d309ce4852802c48716fd3ffe01282349ff7113c37b4ff9810608ea069c0d30fa6190a75dc2f50d4a3aea6c8cd8d1b213fbe13683129fd7199447b4f0186461bdc402c8051e013f7e37981d708b93ea63c7917c9a9b1ba47d440819a9a02027ecce6d0cee3b327dec2e50976526a45ac6f303ae22d46654fb78b3e02221fccd531cf63a147368f8120560fe27d8c56119913ea62d68d889f4f1aac94a4fa592fe1ab27d0c713130118ee4ad863a8a87150c29a85c49f2b257c7f34f8d85ea0c4a7c4c3ab0ef53df622a83e303b93de638989889eeb00441bf4f71804a031a533ca6706f93d9e96484049eb3154c76e4f4f8e4e1a427a4c46126693d16218898a9e87262c21a8ff493c327944d982b913c13cae2ce8f018d4a15224ecd0b50cc215224ebca2f057a2d6a4d6c9d9135a0ae44eb4d4ba75a12825dec36f0af52e4e5c98d4b17793bce0f689b09da313648344ebb8d52152213dc27b05ea1aac2024eb79e3e19dc78d4e8f92be3a264868fe69cbb065c28782009c83067c2df4e2f9c5e10c42198e749c5f39cc21a8e8e9c1710bc6ac4dc393e2121c4f74d8d885610b42138ede9b13198c32f85489b0f2474263c90f098d360e29f82848b4f169c37b4d6f89024c5a6b5c84b243106b62d58bd90e4e06b26b3cd1f1a3a0e1c6944d638b4215226afc56f09f92e5600d8b949a9b0b840ee4bb3976607726a5c2bd1491115602e8454999325fc2e24b4599922d1475d86791d612d1633b867d1d6528765a282b91439351e000836499d73a4475183871d2d33a67178e3899c702ec9604cdb8e1e1c9c481869099a74b5468b4ccf822a23ba664ce6b1cd219d47324cc38cee153ca3544d180fa134411a4cbb839e071c0d24cab8dd21b7c3484c8f880213ba642c5230b0531e609d81dc98d315bc6344c75889a0dea634c551191d0cde19b883698bf328434a856112050376077802e81ab037406a81dc98a701549694aa38aca2a8a626c1cf03aa03f2625c31725420a4a088c1110ee10ed61da8c45921e131261ec089005d044601987490e6a04425d9c0f302752e568d1829294e346dc1074a3f972a28fc5384b9b97660ae45cd46c18d861b0478f4c37887a12943e487eb279200341fb4b67806a30f46134b5996ce28ac15c8b589867236422c4c27806a025260ec03524fa4072349c6f30dce1a4a60cc5912421304e30b8280981f0bec53c4beb8b4e0ed25e9c6c30a390bae175823a978f387c6ff86c31c352f0673f8e610d863a0a5d2cdd91baa1b0c6da4905923a131a417cfbb20a63d72295c5550b220cf42528603105e14ac3ed87ef12092e5e0b18b6f82be00ba22ac45521b12da62898511038a45825b0ce6d028635821c2c385211d2cd624290a4926b24d49464a9584b626fa2a0c26d060e15024d3c55f2579269647389a39166093a4cfc54f086a33aa1fcc60307f1267601981771efd266e2a78f4e9333037c0ee4997a08610224c9c18103b9262e4c589931b0e10bc6b14993882e10646b5498ba6b236424c4c65b0d21261e34f82fd2045260e2b08c2328be1834307888b0b89260632c84930d2d24f62ac82108023004449e471d80221c72445c011111512c600884b092ff0044a41497d8022525a4bdc01128c91cde008873692f300449cf40818022)) (q (ReplayFast.packedGroup 6 0x48225ac95f096908f64a8823c979f3c845e7542f9ff64c725f9cfe91f0e14e44824bdf888a10225dbc1cf038e06824f6cbdf13da2edc3128bf2a857173c41a4933817e24ca8b7d16f0a3d4f860f894c69eeb0dd4330496991824f847ba84b712d1507e0ba8c2e82c3058413e4ffb832206140ee4b7196e22e1445f8a34896b3fc425a8ffb07b550760c2811703ba505e04488d8a7ff15745a18212a3873b24783841d1e390ce619c833f1d8542fe2b891c29e4f28a45b2893516fd119e233848114553c8e7868f13085e3b12771c68729c53b6e45c855d0aa63b8a767c49509220dea1edc95f1fd10d161ed83451db610bc7674edb868a3c8c76d4f21899e2f2276fc6e1217d0f6e79083db1dbe104479353f583da531a261c15d0985269613989a4a17f1ba437789d8996306a47f18c5896fb0c7c85f40e796ca2a6c5c18b7d03ca039c6584bd797ae36fa92ac0371a1941d637486ef0de62762827cca720ea332a823d04705013b3e20c8ece91a310bc6ed44c9a09e23441de84c895db2c6c57d82fb15d9402e92a8f849b27364c8058d85083a35a2175c08305d525262d482e7129225da9f8c591241d4f860e781db1ee94f4e736841d1cf518b694f801d003e18b21ffc3ad07fe152215dcad516ca0aec5ab4fa786260a1c7d353cd994e1cac620451d8a3a4f167cf893ca4ff005c93f53bf8b22416a040d2f30101258e0778962a777519c83852ad8cb24ab29dcd33314f54ede3098f54a11718a41ec4aeb95f22bac17d8b1287670ecc84553b3a08627fa9d8cb9d05722eea9d6cd5515952d6e7d58b5aa663195c998539f9fce35529cac29b1a294d761b5837509314c4e50a931316094cce4fa82b914ed27164e289aaa60b2c148528b3a8d8f1c043634ae195c2283a901c2e726b921d67e58875019d2b8657f82b915c1271690189c49c5f4c14502461b8c3630ea705d0430931356e2c9920e96c72d8c9998ad49aa338bc6a88e0b1ab54e4e4e290a5139d32be01b8caea713164c657538384ba27fa9bec163062d0d360ea834ca6eb27144e982bf13554dce1b78f2b13b14a1e821849a936b4a1c50449a983c626d2432c1f103ce26a233fc8650cfd4db6736872b1b4936ae739872b1b553a1e14291a328f5311e6238e86a3ef257c2024c3b852247dc14b4a2f8ab230ea23ccad508f21204517535f9cbe1cac6d142c7940a2c242348b0684870b1c1218212a6bb16a4356445388a63a229acc28d0c794d262b291a6a66f164c90842338466093a328c65104ed4cd66c482b6a4bb410c1bc925d0af20ada995c5e926554cc632c837e88ab0acc22a82b0a657031412752cf84624b3a98fc6f70e3a199a98ec01327e14c566c482b2838716843898335209a070c4bb530da0a618724cbc997234543c60ce8c9281ab4c3464980ed01d603548784633a2c20a12316c1690021147e319851f0c594c3e8db8c22a60301f497fc2492655118e515846314514bf632c8ca0a5f3173c81f529581724bca07bc0f705e52dbe47983e485df0bbc178822f16dd36360738b6494bf4a5452f4d659b1a359294ac46f2529306e7258e49070e395225fc49d1f0a306c25f861c97d70f4c1e784b917d546de29f91b6a53f4a7c1bf4bd78716375a266c4cd09b22f5a804d009079d4bd621e8586a5bf374420f8d32a5ab1bfc83e4d3d9a7a4bfa969c49b07314b3e4598544a58336d44528dfe97ff3b1c3958dd494d3118c23d8a6894df2ffc2348a6ea57b22946be52b3950e054457852a989264e6a6eecddd0c163682953cafd11122c825c6cb8d1b3d3cbe2ae8f2ea543374420e8dda84d73c1471b8ef904d6394a0e9c1d303413ed65938bf995fa0bfc5404bef97f23ed45f7529f9fa21c7294acbef099e2fa28bec1cd22f9062e0cb818b03b94a4e1e28516a517243c2645283828a0664a05527d8d2a2a8ca19510d864a45848864d4d8dde353292ad0dd093545860799160a497114422483989e871e6c2edc5db0af53b5637986e70d2d262e7a1898b08663b52924c7110c794916388944ea08f03dc079904704fd169e2738c808b47168c2d3523596fe33cc5b2522b8966101a914cecd0e56376a90cccff2366179444c51f5857e2b52826c3250cb625fa4b2d04d12c9341601e8d04a39f1b5484b51cba73611aa897d12f15f130f64848c3c9fdf3a8469381751af13cb614b8fef0525362e76c8d8b086a3cb2681c0371a05341601a80391a091d7e3af83d29e47105c79151b78a6217128d4d40307993afe75f8ec48cbb18e48d3865ca33b12f425a83cca32b192c43f46cb83c2041c26f86caa323100424d465f8566197c31c517d838a06821a5c4d30695175e2eb931e809b0cec02641fb83ca07ea76bc6fb1dad242e0a2890a917f07ac45f499f8076267a8acc5592871265638389948547184c1514fc58d4a456213bc1e71f8904c60988276a27700f489d479ba2fa1e6a0b0c6a302c145f612f8018a2eb14c4205501580ca01840338019005d26460f18990975f2ebc9cd41fb89e607ea76bc2bd294523ae2109014917f119c45f47f58fea23aa452c57111493646470857a9b1b108c6c84d659aca3634a3b4d659dae3b6c2198d648ebf1d7c1e74d91885236428b9ce6d1aa610d47424f4599223b12641c29305ba0a5a63acc751ba51e3e641878f27952efe5df86ff1785) (ReplayFast.packedGroup 6 0x3bce0f581ef1365304e0f88ef284fb09f4609411983060462522cabf14e62aac4548ab893df279485289ee92eb27244dc89c113aa274c4a689aa8cc7198c4ba49f99e7a27e251cca39148939be20d8e6e9e9f40149cd4f378ae2316e33e8c5a9a6b104469a46c58df61b1279ac6f70af62472791c11f22f63cd2790c90329a139d6a378296989b093c62689a29acb039420d9188987b154c8fd8584973706a479b81151879057e29e815e954322545504b4b96962e6a478c6bf11e1358ea4f932897f305147d64bf38bce12aa13dc40904f522fe15f88be97c3030c85b4baf8bca3dd22d2c711255908ce05e8232849b169412640dd841a03725b4c20b1ac506be10281ae844b1b4c1124b2f9aca523a0d6c20b035924ae279892a948747bc521415f8a6e057a550c65b1e9d14ae20c852a8f7710ac3dd48f18aaa23c2493c493175d20e62b089268b971bcc7be427b81f209ea23cc5c90b9620aa0abcb3b165e135c54340eba5fe4bca073c0eb06ae055c9b280eb01ce055c1e3801908f246dc41c447981d6158c0738157254a0f1c0d4811506ae09845c389a282af03ac1dc83c70ac6039c0ab8479023a232e1a18a7488f34a9479b877b0b5e497c55040eb82ae039c075900b24be0a5c14880ef08f22b9449f901488f3039c0ab83450d123d121b6c36d1f1103ae0ab80eb1f720e0c23c8ebe81d709840ab80e7070600645f0851126fe144c07586e10dbe07145b4904308b63c841b881ab00ca0bbc4654be188f22e3e7918f4490734ea40fb90ad0dc220e461d493594ae2f8449a8be283232fcc2988fe881cf039c0ab83c31f720e0c5c740e781ce09840328291052e0ef47b7832707920f0c0ab801926ee46dc981819126c92e3e3448ebe81cf0f0c26581570b5e2e3c9bf84e701d6410c56a80e714ea2b044fe894d15ad2e3e1de82611ede16bc550c47927e90d361a6933490734c1c47b8135013a32c20abc15710723f34247801904c22a8473a4b1f872a447a195cb2715022c7c57e8bf909ae0caa550d1b703f213b48319307294a1b8c7f389a3170e2a841aa83cd013a40525a5c2bf171d287650e8b4a86db0db4a2a505189ba2c82805c06526c940160e681d5282d269613a89a4907320e40ab8e75a6ca010414b4d5594120af456f48399072126c0ab8019236e0a5c12881171aaa027488c94ad1fd630ea6aac83902ae46dc9bb849b003235542b183c307220ffc856900b1875355641c8157052e045412891b708c20e0c2d79015127e3fc49b691c3245219dc5098b3913a62cf455e81e925f129c601a8a709073055c6aa849b1cea0064983809d11b2098414b8327003223fc41c4e759aaa126c8218e75072e0f3273ac383077236364ff936c9aab46dc1e483bd0936055c00c8297052247fc13081918322045482188ff050a50741179004951f3a443958db482af055c7e68397151d32c648481a6951f055c24780ea926f01f488940eb870646dc49b811d1fd207e427690630dc22a3c022811f01de03ac15a8a211b5639d45654a8f9e7232c47f182b5144231ac9af4937a36e2a3c1c191b70b5e35547908d8d1196262c49b84049e432b54975935e9aab2b5426584e701ce10149758d54951f07e42768f2113162b2a0abc4610b5e055c54783910772162424d941927e918a631482b69fdf2b5c53a84dd15a13d8600a8f609e4f4bfc37b4aa197b2021ca33915b272e00bc1b6911e951f0e0c5474a9f94424db2547cad715964ef4914415782ae0ee41c885630b5e00648db8b6f151d03de14080f704fd2a3e23093f482af3c9c550849b08c216bc128815707822a7c9fa41578032055c23085af06862a3a0abc1a9014652f40fb9223236e0694370815702ba2424205913c86870d0c7f74f21834a055c0ae840c95433c9c1de849b153e11842d793f4953f41441b481c707ca1b8c19a4a8f953e2a847908a8e9e4f126c91a904314422b546a88f26a46b132c24d8461208628848b992349e6b03ac22f4e75a8763cd473a54a99406429450752f392921bda790c5cf207e21960f688649197232c562424d849a4bca125c24b04c10aee15d923488f311e47908a28a7eb27f45698ad127ea2b22a51d3471d79266e33b899a9233246410853d3a1224f4c74251c39d92375c8e19080a0eb1b8483a534595aa4d0e9a19345293f19e433e8f1ca9373cac1794fd99fb23b22a4bc495268150c61f283e70dc650c21b5c1db0dea1dea0acc36b0bca0f92044c159011152563bd83e70bca0dfa986d30d1f755196a328433083235d2629cc5300d1520e78c86751e2940d681a947b806600e468650359a6600d46834343a06a0d0aa3bcd331ba210846ed546ba8ca3c142108d78a8cb35fc785841b1e312fce7c3815d17e530ce0788c32a5573c3478984191e053b6e0c7818310b5372e7c08d6c9b8f005c95548b99db622e46e5854f1b8d319e2a88c66a8bf07dc869545592660faaa27c0ef2029119e2338ad49467349c6ea8a331c6d09f6191827c9e8b3d146e9544d992648748064f89805e24cc7c454499b6a05ec68645778aee46ca5a1cb43042125ce4b981a0a87b071c2dd543b95aa2dc69de8b70a863071c28b415582aa09fa81ac17902f6341a802c11711b23fea7d6c8ff176d3dc636a9034899f133c5fa4f21a00a2b52341c7050d0525567d689551ee2))) (q (q (ReplayFast.packedGroup 6 0x29cc0118a83015a07a4064871108d204b401680cf0e7a1d3c0a380ff25b632ac8f78957266629ec7e68dc7060e28da21fc0ad0b9e1de20a7c0231506094453d814f117e2a020a7c43f151612542eb825114f607ac0118a83025a231c1f68695248a195c53b868f29261c9c5408a8d08d21c040a685e120f61d3411882f70f26053c609468f95024b6c08e84691aad17865468a7b14f20c4c17d8e648baf10fc1288a7b057e4ccc545865b07d910fe129825114f60c9c016843f057e4ccc5458a750cb61c447aa86f70c5209b42d487d5047510fe0118a8314fa11cc12989b904a229ec09693a70e9e1ecc3b2825515110d6e0118a8308d22a0212bd25d2645008e0118a8b005a124432c8711231607247f086f68047095c5448715004629f424791511372008c53e848f1f7229ec38382bf005a09643f88a7e84b3123c1b48fcf287a0faa12bc25914ee193412b8a7b057e538c3d98867151a35bc540425984ae29ec15f94e30f6e1fa40118a7d091e19943ff936f02723dec1ad8a7f248226e48b184e70c3a0ad212bc02327d229f2011c02304ae26e41ae8a7b295a173c9b042578912097c544857f0b9e29cc12c825714f5096615f8ee2804709644dc825f151215fc011425983d20d7453d904314ee21ac44f8a890ea209647a383df9e8229ca1aec1e909121c1c15f93af1d1900b61ef8a7d005a2a2c1ae8a8904be17744dc8a7f13ea07a47e5873d0e9e1ff444f92c714ee410c541435d93ea0d744dc802d1516171c1ef8a7d109e21543a081e90ef23f2c05694b286bb00b454583df14fa15fc2e389f50047096c53d81eb057e008a1a0c0af1f9614ec39c402d93ea00b42f18a730bc229fca5f8a8707be0d0453e402d93ea52fc54383df14fa00b42f385e514e629fc1a0c5a51dc22a0c230812d12e20d7454087e50bae1ff44dc843f07e2169c542402d8dc61bbc34b834113ea52fc54383df14fa231c2308491150604b49688727151a4b6c08e802d0b4e43f44dc8a7f03d202bc8938146805b2a045418a85272e4e040164341a97e2a1c347849125a22a0454189f5118e1c9c96d811d09ce2a149c083408d1f27d41ef8a7d0dc61bbc463868f0e4e4b6c08e8a8108fe35da2ecd0ad15010f7e37189f5181e530454083df1372454424794bb150506de325869d07e2452c3fd87fd101620cc0db902887bf176454494c113ea303ca588a7f0b8e02bc4008a83091e278c7dc835b14f61f5c1ef480193ea303ca6085d9296e2a222ecca8113ea303ca6184e7150a27d460794c30996530424085df14e60c7ca588a7f09ee171c54686fb0c4e1a742ec8a7b03fe4b8c541864b07e220022ecca8d04be26e40f485df0bb21bac19482bf24422e4c32682f705f6441c53b8a7904da49baa61d4c113ea303c37191550a2229ec24788bf1505530654586ef13ea0fb460754b1a5aa52c2607cc0f150d52c6a588a87297f27d4607cc0f150152c64fa85dd15122a0ca5894b7151552ee45f94baa96f171c54088bf21ed52c62ee85e929614b561b489e2a1ef192c27a870314f645542658a8114ea3f3417b8307151a29e4313869f22ce43da607c47b181e2a2412f85dd137229fc96a8a8c981f11eca5b89b9181e52f623d8a80981f140437586ef04b629ec98c90a505ee4ccc53a89e9181e2a32a5dc25b14f552de38493a510463d1ca5a8a730bd241f453f54b583da3d02a59ca730bd229fa4f1c6e30dde123c4f154b1a52e514c13050fb874e0f3487d815906aa2472a56c25d15114d861288a728a5715c42954f27a2223c9a851d15d0a8a455a535c03714d6428a681cd051a0546968d29360968715745a1544184be5104571549f8ede212c317916b0c06393a8b7d16f10c5302e14d8c0aa8973b14a258f44a5b34b64507549b921a5182a41c4e922a50176226805c9deb523c7a24e1180aa031a2bac5751c223bd2a37c1cf01f92b9e4358ae6a73707349cd546b8afe44daa32cb230afe2c927fec6d71ff951562e78856a877520c786541da6ee2e1c64a4c1d983a34a2a0cc42d14c1505e37893f58da64c5a60ecdd7183a3c6a9cbc4d309be2a1209dd46528d5017602e813aa6332a1c7d58a7aa26f44dc5815203a6322c02482d37712093a262248e889c4b185c90186f695d32ba458245758ade15d4712535f8ae2087a994c40f084a3c2a983c23f004212ac1198726a197432c1494ff99ff2093a972c6410d294b5e38e837ea55b15646f7523580e24f2260ecc1d1df547ee2048292a387354c736841f1cf5437686e8f84a2b74ef456b50ada15a136c26c8a8ca28f39cc148513f86460c4c8ff513d8d7e2d0a85bd2d7052d398e7318e6b083a397a856cb3b09be2a1a479d309250a23ca739c565281d32560a2949a991b323464a4d599ce612b46ac4ebb85123aea805cb211f562bf27e2cb370afe2ce27b5d10715a23fbc7fb8ac498273dac6094fada14a29ea7becf2d062d3cbe127932b227d2b0637486df1f6104be5648acd158204bc5534d8385b6360c97241fb816607ea6f7cdf31bde15546f84df38aa6153c2a68df2912f164c44b46a7a2b62f6411d86a709811a1e2bf868698273f142a44a4984262ee47974157a28e055a0f9c1f31825279e0f98a4903d2279a07ec1d501fa24ca4d4c1e1135129260f98c1314913dd637f850a9e7b2a1c59d82fd15e1) (ReplayFast.packedGroup 6 0x3a6c68c85df1b6912fe8fc8041014207d48af8cb11e723f8c02c863307b212fa1dac397014207d48bb85350a5a0ed402c9277251e1c9486984ff076e0daa1dac397014245dc2978041271e0ed427693111fba457c1e886e3282252221dac397008230d424c91471e4501761f68397014207d406491770a6a14b4020938f231a0bdc0ce81830df230d4250849910ee0454186828711de47bc7c28cab10b623740ee910100ba0f441da8a332016224e44990db167521de0c181f50082435c791813324ee47bc27f46f9833a07d40209057190221dc37086e7093a1be44bc8ce31e451be605080c9022a0a1c3218f8500d627fc4b843ed872e46340208dc700d2046c1f686f91db647bc2508801a19e460237cc041072e01a402a80571b8e046c88d87d522ee14d4298938f231a1be440084a1146e19a44a8818d1a323a946da8ea11d4e259e35e881a90030e5c8c691770a62371c88d8041023601a402b80550faa14d40fc8a7287db01041cb806900aa015c6e3811b223645dc298918d05ee0fb437cd1ff1ff50fb61cb80411b8e046c8c6806900aa015c8bb853110020fb44a881f9186a128424c86911f1632ac37c840b12ce26ac507907d140d0fb61cb80411b8e046c8c682f722361f548bb85350a620fb2400c2f7072e371c88d804100d2015402b811b0faa45dc29a8531231a2004539c95107db0fb461d865b204128de61a83ec90030bdc02083971b8e046c0b5911b00d2012c3ea880122ee14d4298854b271e46340fc8c35094219a41f682c9146e0c0c3d487ab0ede2184108862b1bb528de17b8ba5178e2f0410887690ede3d443d483010572087c9a388d31dd91d1e218803b0e8d0d6e1ad9480849b0f9412683e693eb009488b827a93c7022c065411981da04623c7c4a50f1d27667308ea30cee3a9a4dcc90f081522760a28b97113916ae01a91de876b082c04385ab28ce00bc888911f076e24341da49998b263e647c749719d06345c0e58da4929f00d49a84935852e2b522eccad515a21764566422f909e08bc13686ef0dd64bba467c54911ce08ca466c6eb21923f82463c465179923163018c068bef04b40f084d50366041c2fb489fa03a1dc439a87690f9200d42c880710746025c251923a911f156401a87330eda084a444d2770709115e76f8456909f009400a822f134520ce2b28f4a8f77038c3dd481b806a4ffc292905a9017010c400c059072601a23ffc56322ed1fee56292b513f91fc62a9894f24111f967bb810c8faf035c4cc4781a03a48443b5852123f91cce03787810e6621148c9809705fa50e23c9c54d0b06421c7c7475593b24b5a39fc69f05fa522a347ca0915aa0afc5b2426b84d63a82312c55921c5188674481dc8bbf00d48dc82168bb327f42438705211219a48a689fd04a22a9c94688231e8e52d454a45d78e1e1a3a29dcac515a23fbc883908c82d30c1c0b4450b85260c5223acdb10cfa19e46f843ed822e23dc61d43e9839e056c7fc43df8c4a24d21c6d10716890d6e1ad842b1a690d6e6e084151a61096696a8258837712541f69493120506ce0a99038829f177c952402393ea008c54381ed151a1bfc0a78a89071a26e40dd835b258a0fa441482510f7229ec0d993868377008c54381bb14f64ccc2ec8888837706ec53e83df1516008c543871313022a0c237825107d3008c54381ed029e2a241c689b9258a208c7a394b514e50f7e0118a87029e2a241c689b9251a20a43dc8a4d14f6208c7a381ed04a20f7a1c6c1bb00ce29f21adc023297a2a1a0ddca7500462a1c54686ff029e2a2446288290f7206ec53d835b29c506ee12d81ba86b7008c5438a8d090a29ec98c933305ee0bec23a41bb80462a1c54686ff118a20a43dc88231e8e12140f689b907be09440168a7b26324ccc0d9c62105ee11d4883402d8dfe223c01690b8829f053c54581b31506008c5438a8d0dfe07b44678a7d118a208c7a3825f037626e20d9c023150e11bc0d9825d1f5906ce53a8023150e11bc54686ff03da142c41487b9036506ee12a83de8367097c4dc8a8d00462a1c0f6825d14f61f5c999414f84ba29ec15f8023150e121c852413f904606e439f402d837206cc0dd813e8047008c4dc825b06b5008e1ad94ad005a29f40118a8308e60d6c7e682f7029e29cc05681e90bae187c09680cf0e721cec29d885d14fe2a3487e8a8122522a12016c35b0652175c0a78a7300462a0c0169453071a1d54545438d8e320c84a10907686b729ec3f280231506175c30f83e915160e344dc835b119a1c04546435b80462a0c53d835b0fca07ac3c947e580462a0c2eb861f07d22a2c1c689b903d6053c539933314ea2a3440d87d78e020cb431082f708eb515c53c43e983d611d432582bf24410e360118a83252e29f453a8a81029e29cc01687d72666196c09a83e914fe07ac1c643e98e22255c192929707d2415ca0884b9253e515c16f8f548faf4a5c53e8023150611cc12f8a890e1607ac7d247938f661d3c83345d780462a0c2eb8a8b1502053c53988bf14f609743aaca890b9e43da2ebc5d713724a5c53e825f15121c440118a83005a32ac348895714ee1e4c3aa8a7f290e50423c9c25b2771175e2eb8697892a1a522ebc14f14e602b40f4802315062a04234812d0bae42ec9d3468f8d2217f42f0c6550cae1e6a2ebca81029e)) (q (ReplayFast.packedGroup 6 0xe0c1c387690f0e0fb4146880114f61262400c1d306460c84400831294f730bc65b841f088a33121f6cca719221cac1c181d30dce352c40083ed19ca0a4a1f6ca7b00820fb2400c6e726222002424c55121cd0c9e19081d306460c3a0e9c3272332322419386f50dce072419286f3030a022c424945b23de184c79d81d31932507c011484998a20c8c1928c9918c631c414d82cb15b10c9e0c28cdf06460c9c424858b0b2608dc6314849994e00dc66b8a8310921dcc10a8c409507329c66b85510b7217ac8c080c901160c8c1938c41079e43d48eb8c62830b061460a410b81c6042a53ec323064231ac64e4a7b86460c94143910a844718448bf4185830a088a45ac56118be23842584693888a48122e8c5d11ce6067437391ef20ae12841da45d19ce60674020806910163b6c2e886e70d26454c45a45d1808201a476d86e7064e0c8473985d11a951efe1a887bf0e421f0c425862f0a462f420bacd1d02ea3a4253bd1550941225e35f85550b2650e4420877d0f0e181462e45858ade0e242c24471a2ee14b48da43678ab2225a1b1c36308e20d9a52fc28923b1279e3b7884b0ee200e43018c6d1189034e0c280d287af22541eb48cf8862229a013c027119d13562a8933e836713540d944f98dbe13e2229c1c508a526c6033921886ef13641bb45018692340a0f9c9e70a0207ca4d4c1e7135126962d090168467178c119408184be02024c9c045014a25960c68185132525261919372838716740e1492b8692372a46ec50114bd083610689a49133502ca2648839f4e0c5a0b2c32302c91f9e7ef89648bcb1bfc495453b830a315a27cc6eb1291114e0ea845281ab061406a42ef828a0bba274d25d22110f5e32d88f686ef07b423d83d6827f04fc896437580923d321b5d27f26cd08f60f081e303ca26c20fad3ab17b20dac91b408180ce07d404094851f7208f45c3937722a2458c9bf83c30dc21b8c27388c90fce2224528912f1d3d08f62d09295233207d40fe808122ba3ee49bf90c3189507d65c3808122ba16840fa92952332018c06f825321361a549a18ad529420c2c85841f5810245740fa82398d2a4d120fac0810ac614c403385a122ba08e40fa80a1226a13aca49829721aa3fc4a254239a2ba018c9b240b788da39f2040c2530101020e9d5936a81032e1c2b19377010245742d082391926020c84d919900ce096c3eb928f29420c5c8838ceb151d02d683a8903093d0206129823d00ce4e3c04080b5222e13b488e88dc816b13a427c408180ce08f40fa85a1093202dc0409117016a08dc043832312a241c48db8e88847b005488b40b783ea007405b8137047902060338499223207d48ae837508921874040890b052245ea040c5a1233202021bac067041624249c78499223207d40b5915d0b42405c8cc823903ba01ac2268375100636fc9508b0686eb29c468e937b19210dae00a939082d30c340b44337a9263d7a15dc043072e01a20d0c023215a4144593415985ee06a47da40fd82b214b41ac853b0a6e14b42e282bb0a7619a42f2877b03aa0f941bb889902b20dac7b785690a7a14dc29683d50bd617ec801933501fa01a46e38031066e25da07ec2bb0bca0f941ba837707aa15a47b7836b02b222643bd81cf038e02fc29d81a10bd6400c29b852d0a7a3c842fd9113079a14e43208969221e0974334828f01fa0c4c01883378592186c19b82130ed61c842c08e3911063bea0d0c5e507ca0ddc0ac88990a760aec9bb85fb20c626dc0d04337866e186e30d8dd70aa236fa30dc5530abe3b2219bcdd71b36373c19b8580834317941f2837506ee17ec0ac889914ee1dec0e381cf06d614e429681a1079a13ac0ce929f22564d74972453b8bca0f941bb889902b226dc0ac853a857717941f283771132056415d89b70a7714b41ac83ce857714dc29685c50a5a05641ac85e507ca0dac0ac889906ee15e444585fb136e17941f2836b02b222641bb83750ef6073c0e381d514fa097429685370a7214f42bc9335079a29ec52884cb0c72230429d84eb253e06840ce830b08ca0aea0d0d10f034114ee2778fa30626186c29d4a819b4a32447364a7fa21e0a5a53ec5e511321dec7b781c714f614647dc826094f717941f2837502b2127253cccbb07922eda53bc52d239129d614994a1234529ce25282a6946f484c3f0416180b2097c4db4155835605548388160946707242dd88b492f3343c6f54971883e32421a1c3430045237690a807d079921de0e781c703451be668b81771aa51bb6995938b1e5d12fe2e18d910f350fb6628921d0236323407083ed1cb2251467843ed807a314420e8c0b18ed061604583ed030a32cc0e8919b0dda0c847c6832319320a4463543ed830a47bc1f686e703924a4a1f6c1850dce0ed41cb8d4a876b075c3798ccb08da43541c9845c830b06140e4806723020ed46658ed50a321a221dac185070645e49e641858dea1bcc02281851996036c04892831b8e4604034811f00b215ec867849909423e2c31b83ff22d1061673981851ce64f320c2c461209d024602293f280bb0fb4064839722ee14d4298854b0a5a01049c7918d02d607d4050805d076a450c8fc80ef15ee12fc0c28ffb076e13b425088e3251e19a40358c1d11a61be40488ddb1bb2365c6e68dcf0d7e08147cb4091812234b489e8d2a8df3) (q (ReplayFast.packedGroup 6 0x182c07491da85770e2c2a88350837f1f6c9ec41bd80ae01544b241118222339c60b81bd037e0aec6638353195210d44f543538222305c1e281bc8577107415d41bf837a044460b81bf05770f1465441bf837a339c0df8ce10aaa044460b8c43007a0d4c3de87c927b20efc66041bd99ce06fc6708cd1037a0aec65493dd09c320543e186d8857733440de81bf19c2339c0888c170776204466041bd99ce044460b8419085e10942198cc71952333461893e7014206040c6885b057506c60cc80d4822306fc6738ce10362334462181bd186210cc0bb811110c510a61c88800837b06f466386bd0c4106c667381bf19c206f46638429199a310c2708ca9036230c40788c2d198248ac2228cb9194e1caa270c3b7185a33020d8c1bd198e10a46668555011613cc27a84f106923e0421a8c7f0f7a1f0c25994690e3e1e1c4258be9281a2fc4639844504b249c48b58cb9179206c452e4429988613846548429006e15541a993ef0f8d13861db82ad855a33020dec1bd19520ab466084e1076e33423a9c7f30ee6407462142ad89ee1f8462141bd806e4f6a0d8c2bd091206c40de88190ea60ab240cc4f709ea277a3eec6771035188627984f127ce05ac40c44b593ce31e20dfcce7037e12d43ee88bb195112de25b86209177305c1c1855b280222ec66047dd896a0e5c3ee4be587720e7c66047dd896a06fc67384f309e2305c66683b907860d5c6608cd1073e10943ee87ef102a4f8c64484e3198e4f9461844b598ca32a45f28ce70ab632743ec842f19a232346188be5193a339c2ad87d9083a500464c8cc7096a327c8db917e994f0e1c66c44b58bf617e425a8c9f99b20e1c65c4c9d837e305a64ccbe518ca06fc6738c17195233342ad84290fb12f965f28cc0991b31945f281bf18fe339a644c4f309e24f5a640c7c302ee501a63fcc17198232a42ad84350fb131965f281bf19ce158c60b8cc118ca0f0c6684c6589e613c41cf87dd102a503c618843327ad2f960df8ce7182e22ec1dc8ca89177336445d83bd19a122ee01b88bb0f8e1dcc10a8c428fb30e7c3ec91248f7f156c3df49e79f360d7a1d2c55d13cd06fe67381bf074927ae90f8c30874b0f041e483c718ca33046548cd1074a10bc3e487bd0db3269c62146d1870e0d7a0dfd1190102022c2d786d909ee13cc0d881bf0da232041e08f6f18fe27ac7f28be49903095488c4c7fa7560f248294c798aae0d3a616c4f70fc330b49f787e084cf0a6c1334c779472420c0a34c718e224c42636c6bd084a23e2184c15b06120692631d11f04c1317633b90a8802300441bd4c5b833a3f320a6c1e91042208c3a78f47029a06e451c4c57805e10046224c5195be0ae45044c41a086069a5c0c55920b2084a5b2cbd907a1292610a8a4896af0e5c3ea45e78bce093a014cb6513b62e04514802916ad30be31482609853276c5c08b6520de2dd245ac0fd236652ba0c2c185116918ce0c28632984b06148584c1d830a3b6a3aac1850ea91f5e0c287d688af061422b4c15830a3c9a609c18525ad303e0c2949a981706147444c07830a38925fec18521692f460c28f3481d706140754bc7830a4bca4b9c18512e525a60c2896887b706141ed4bb7830a50ba25ac18509692ece0c28ffa92ab06144aa4963830a258a5c9c18523ed18b60c2862c89f3061427c4453830a114a5c8c185263d2d2e0c28f94838706140e14af7830a45820c5c18503152ba60c28cc89583061456045a3830a168a56cc1851f612a560c28ff4951b061483b4a8b830a2eca544c18518f129560c28a54830f06140c3463b830a18ea4c1c185130500460c280108e3b061438e488b830a222a258c185096125fe0c2897e92fb06144be497b830a25ea39bc1850e6d25de0c28976950f06145fe4961830a25824afc18512bd256e0c2895a92b306144ac44ff830a13fa4a9c18512a5185e0c28616921b061448648e3830a238a443c185110d216e0c2885a8fa706143e946f7830a1bda0eec18503b92a160c28e8e8c4306143104a83830a060483c818d002129f61458f52864b10c41924a7b942615fc5084a59a8ca2c1a51cc1e9019d28ce0f590c69213008c17cc2f915d1201637488048f4f120c2bf8ffc8deb154c85f46f3823a3572373c429085635fa341c90928b911d601c87a6876b3aec189424da23e519c1264325885e35fa191ca3505fe27da190c6030842039461241db83d240f49d341d7863e50aa0e4c4751bd236a20d3c1a7172228220d3d3b114c106161da818506b214b40ed86f5034e0edc3bd9277231a1bcc3739187008607240eb8323064a0c84519849d08be469434141c9830a1b9c3799187034e13b41da81c893f3100c3b7884b0cee10cc2e8c6bd0a3d074633b8d7e839343548a241a7876a06140e481d113f228e452c85d1034d29661da818506b214c48c68321227e047251cc9f906460ed40c28359231a14c40e481d10642068c89f831318d629f464f8c2908662b2a4fcc185076a010c9c780db230526ee3b7884b11892006a07853122fd1a0e18886828b772d2c51c8a58876b06141cb85bb0dce1bcc8c383b48d0728846358c7e8b771b9c0c281c9072e16ea11ec23d137627e21f6c64d0d050c9e02c910e830b335c0c28c8883a7111424b41859882329c1938185006e31442b88c5b1996074c39582151922) (ReplayFast.packedGroup 6 0x144c0338fb926fe0c4c18b83c307320ef41c1826126ee3dbc60892e10b4a3632289c0671f7200641c193d104c2018428893990a26497c37086e3038a071c15b8313049e428c4278b871896158c00d8913868a069c9b64901977a41d4780489b9726257c83548939126226c59045558aba15546f648efa6523c142098f1891cf155428f862f0d7a180c782487ba4fe16fc4d147338b261564037803504263efc82d920f03961da43b8876d015a1bf43be87350e66464c8cb869f02ee05bc364924710f523867d493ca91771b7c9304835815a033c81890b2906315642ef481b8706420240cc2e7047520565a988138bf217ec5fe430983ee0c22408c11d1afd201e58c8a07057e2bea400cf170d7e3c623f9d37f08d91fbe7818f13084235da3f6c12d25991f6e50e8a1714310d0609681e906811f662b88c5c85531dec06182a88ddb102482181aa829f4b442b0814e8b974c7488742e19ede1bb40438c1517b20b842e547cf8d2a29823e6c6750072218c855876f0a46212c63d47c388320762311c591067a084c5c086230ed11f06262945112391e86309828b28c51d8e02a8057176d1d8681987a08ea72cdc7d58b008e5b1f541a8910f00aa264a37cc55910c61af48d0409193a6270404889ce8dbb3a946da8d19113e3a6a368c293061625da331c25f00320c3c40292688c7f00e443187710e921da43f58cfd1a9e135c7bf45e18faa00fc4db87d1104e216a2dbcc0912791456972863e89ef184c144863e89eb1be473f44f38cc6009a278c25f003223820ebd41118c5008611f802111cd016e02d81d6836f016c0db44e380b62df2270c05b1fd912fe02d90bc896b016c7b444b380b616da246c05b2635122e02d916687fb016c3b141c180b607021fac05b0e590e7e02d876086eb016c36e436180b620d21afc05b10610d4e558898112810d4602b910e837f4ff4919418581ce1282088c4612396435207ac901115a244c59a88fc81d3118434a90d481a74aec18b409f9956126a04dd015236502464d589d50c9a0af40f68cad139101e612f801900f201fe2e08c5e80f301fc12f80190e1e01e4345897f030a1e6c25f88cd281101fe03c868b00f7183c445407999561784445405b80b63334074803f19b201e40df81111972310c1ca805900f630c420187690fd60d4466384450d2633fc07a80f9150e01a203dc0e9221e4a0c048809b01a5016e02d8cd900f6016c03c842b007613d4278838b091a0aea03dc143191501e60df8cb919520e4c1a9405b9862016c03c8375022101e60df8cb880b711840df80e902220d7c3088c31008a3fa402d807900fe258403d8451192e066490e407f81d204443088fe9013e00640788045005e47ac03c921f243a145454186e10d9901ee07481110c223fa402281bf09ee01fc03e854712c211446378c61149632d203cc1f92439016e074804500b601ec0c6921c80b703a408886111fd2027c00c80f1008a06fc03c802f00b632e203dc0e9022218447f4809f06c2073403d899286c303a408886111fd206fc27881dd08a2487c65f84231641027e0788045243a4a0c0c0818d013e23bc09b81dc86bf3364621838b09ea13c4663841122761f0c403848b0cfa322a0dfc1bf1952336462183870da21c7c3de88e4837f06fc1a9c1110aca3d2c07441bf81d20e0c66c835f078e0eec3e68ce1037e33021a8c41f27a90ab632c868d12fa117a074c111073e30c40748c73024303bc14590d681d3305c0748ce1055a03a46708111073e30c41a98c1716a2331c3a9835081d304840748cc682430d4c3e78cd881d30e7c0888c3119f231cc09084f309ea03a430583fd0fe61dcc8e68c4286a70e7c6188121022213cc27a835319c20d8425a8c9b051a12cc6218cc7134e1ef43f583f50bfe308a25ac36119a2048460b84f309e205ec27084e289671844259436186a63384668839f186204840888417198e18441b084b3851a308a1b0cc9b19a2305c0bd8121082e331c2118ccd073e30c4088861122fe32e46538c430242305c27b84f50abe239453587bd00120d821a9ccd102420e7c618811106a6108c20b8ccd198e18448bf8cb9096a33621a9c12119a20e7c6188c17022213cc278895d0f862054271835302d6396c64d439f982e048401b84f309e21f04670839f19a210c4640886e873f04843e08ce10aae04441cf8cc70c22305c27b84f319b212d465c87db199a10ac1c587d9198251848f884b31f660da45e447db8f82338466c84b5197204441cf8cc7024218441a4844523e20f3a25acc17024200dc1c384b48f8333641cf8cc70242305c27984f10aa21f3c668843102ee1f0489247cf824215440888561182e469c1de8cc128020e0c1c58387199a32e43468059088a2304609439f982e048420f93d50fda1fbc3ed88130f86257467084f309e20e7c66083bd27ae3342090c11102420e0c8c68ca88f8f4a942588b528db312c48f9462188ae50cc90d4121824232a46188cd9188618843b484028c43044438f835f01a232e2090cc17022204841bad2631951048665c8111195233641af87cf0f9a1fbc40a87db17ca0e7c6708cc1076e33441a98c9b051a04840b5862122f23332090c049022213cc27a837514fa04846638c7301c24f3a310c11109e613c4271840f1546331a1a9c4f309e205ec36184e486a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xad6126911f18120e9c1de826122aa0e0c4498bfe849b30242d783e707ca02fc60191b725a20e64032901508be0f2429d83e525a20e6422f86eb17c2006415a824c8a77266480c42b589ce4644945424d80660f94968839908be132c37783e703aa0e0c126861d056e4db415a8b251b2634f49a88d42856b00cc45c8d551b2634f433b821317921dc2126c3e50dd6171c37783e703aa09341c1801928de0ad41499269080a2b549f489d726d9117e1f285c70dde0f9c0ea81c721da50c41e6853b0936117c86e861d05262b2c56a89071aa2275e4eb929d299e4a6a604c56307724a941f24c03a5a2039a170cfcd03fe1c64170911e9147228c0dc892e836706cc3698472876714dc1d948ef91de4aaa5b2c025186509c615982711e85130e96885d683eb07d45b241918322130a5dfcf1f1dfe376c4188d2c95cf04d43fa470d8e1a2efa536c38b1cf90b66536852505b1277e33b8dda93330e0c0d8828d26da195c4cc8dbf1bae376c4698677109126663958ec91d9a297475e47ed85ae047231fc4190c7d11ce23487ec868311cc1a048058ab23e3a280c6df100900ce28080328a7b14f457347db8e16277a30ac1d50fb5114e30a8452840f081c4cc4b9b828a2e6a0dbc4d3036d070e2cd81c297e309b415945f788d217da444c38311111f6e0e28c0a8b774db43ed89af106a16ea5f4c26d05612f9618b831305be0a4a5e4c7c5069e3b325dbcb5323e61c542fc895a80f7183403d4417976e363c6b484171b092ede76984311e4926168db8ac10db123ae1838fcc90af473c42b41db930a06e40ed408f811e23aa5c9c49507012df60248c2491973de485b41a98352232a1a1c1a906852db62ae85591e3d134673e842b1aa506f601f893723c606f426842bb8aa20aea5acc5a124de08da5a8d4a31c0d2d165b691f514612cce2e79194965b256c61149898e222622573c52d0a6e4c52545c9d5142a2c4c59f8ae7168125569968954895f1eb425748b1916239ea32bca8b007a00d468e45db8cae176a545d2551b7d0f8e930931d188903f627783cc810b24cc01780850ef5030e06183e301fa0dfa13aca871e5a0a4c14b8a8b04ea0c4a58cc6111ecd2a1e883831700b900ce6828d0b006634c24ecc56f1091259e03c84a0926b1a2c3468ae890fb07bc43e4085810a07723e8c65b11f5004e00e8013104e036c3e8885a924b128c8d84919817604d4031904311f60eaca4a4811a5f6204240cc5a910311c1e3838703160121f6380887d1ae506960fc84ed03491e068ad8aca8eeb2cb450989d314a22c441a08b188ddb15643c0405d86aa01741cb8e9f078e34641c18ea31b6a2a1c4a78dfe89a305147f9807d0302063406e802f09a2091c3e946dd881e249228ac14328310d5602e8393072e010c030835488c73b84255435586aa118c28a8dbb1cd23ae47028e991c8e156414d89188a2b3a7c1c185151b7a368c6ca8db31b3a1534905829b0ee9145674f83830a2a37f46fc856f0cfa30f228ace9f070615c45438c3c88c70e0c2a380dd26aa1a545a2809d08c638047588db7129e346a231d37f0d110d561aa8d5d08c639d41c1866925823a8a1d4c3a916dd118e36e8d5d06aa0e0c31e86691dc249f428a893512ce118c3764967a5864bea49ad24912b6518a28ad3b70a291bb66d18e69114a37e2231cb6b16b23a7c23784628dbb1a545a2893480bb010c9c78ea512ce463475386ed076e36d48c68695078a010c334805d1aba3d7c298854b271e26ec36e8e9d092240da376c05d1aba463414b8ea713b23ad473386ed1b71276635e843317051bb602e8d5d007246340218f5f0a96259c3348ea7052e08544fc89bb0ed23aac70186ed154639124b3c05d231a0a5c08fc9d915a90176021918d00ba02869b2811c80bb0174050872c80bb010c02e8b7d09da0edc9c786dc80bb2d441a8804300d201545d9918d023e07740fc805d168a03a47578eb31a36259c6db405d808601a48c68d1900ba3a9a08fd18d00863d7c2988b7d1b8e047c3ea880b1e7205140ad8b3318763fac1ec849c966705740218f5f0a6225f422c8043231a0cdc5a28a5116663aa25bec1450e4a457a5a8c043271e3a9202ec05500ae11845db931d00ba14941cb8043271e3a846da8ea50d7a416a4ddc9bb10c52a8e3c38f510536485c005935e950f398433e8ea295070a248574a7d8b7a3e7c95c47e98ade15b492087e906c1297633b92be8ad715ac2b684be949719dc3df42bb8716482c87282ba943b07140ea8f391849133e2678bf694333f342504283804a213c1414a17a6a639f2503c29315a912b66ac84ad1cdd060e0c1818f03b927ae248934093cf1c3483f46f3a5ba1bca4efc7070e02300a4bfd1d510c5068e83c81a292fb03e497b495d9baa35e49748f04901f0e7c4074519a77a3a12289c039238d0e3629691b287030e0428c81ff00ce01940fc85f90e2a144c00c85c30b82317c54693650d2a0e3248ec297071b0e3456a438180ce144c7e6806100ca09844ae839912fa4ddc1de8f6f0702169448e497d80ce0064288939924be1b8c073887b12cb4ddc8db91a892bb019c28983c3273224765a980e68a27144c0338fb9003216bc9bf83c3077a139c1898399123a170c28c87150bf217040e281c718be2524a0a8bfd1726304499a871d0d3627fc623832a923b) (ReplayFast.packedGroup 6 0x9f223dce1d1c0e479470742f184ba069438993a908be0e0c6e3866925da0ca4075838504a2200c30d86570426090c3b7879d05860a641788d6d08f61a2c31b8ae9090a041c0114485a046187c10987710f8a03ac1e7886f28ce34743998ce888f71c4c3488655216d0bc638993a908be0e0c2e541a588be0e141c181a5221e1d8c53b41a584a209741c1845f1b8e35b440192ed05e249440d2925125da186c4018d6d24121dbc3ce884b0ed20ca456a82c3140e231414b82991b060c1c85b8ce9234617fc8db83391e0e408c4698cf685e3117c1c192ed0c36200c904876f0f3a0e14178847b15aa128438c93a9165111ee15e8383094218f438c8fcd093a4ea4a1680b912ea10fc55442f187064bb419483850582128431e8fcd0512306c14d8a7b1c3906967ec84350cee324476440eb88be0e0c3968d6d070a0e0c22f87d5007e02940d282d708f61cb40b5808b25da200c30d87d11b8e178401c920919d64b0c3b887490f8a12140ad80eb24a20a5c655892b1efe0bc40d58ec281d709843e8868b0d1a03ac5ae89ad26722dac680942513fa279c4a340eb8fa20a3c31b80eb041912166358297051e18d414241a5a5da0e0c1c2845f0e5a1f5401f80a51b8e1784675848504a2169c0ad81a52766127a2d3c25118d60a5c1478613050a2b9c82186e120c6127a242c45f07060e142f0847b1432098223dc38308be1cb46b68803007203fc30d82130ee21f14242847b125601e42e185fb0bf22a3492844858c36200c01c8383070a084c3b5872108be1f5401f80a5219e17ac7648ebd0ade46ec2c0447b900600e48118dc9070a0e0c22f87d5007e029486790d90bd6084c3b68845100a33a497f895288bf0e141c180db01ae037c23d845f079e12141058087093230d454a453b98960a5a242c0c901b611ba22fc0db08f6117c80480c908dd11ee06d80c9010211be401861b19d243d46b3445fa8221bbc976838304b624644ff843911e61fea21cc8fd11ea0ae445642eb8b520baa1f8c4e70a210fbe90291fa87cf054434f84e087cb371c8878c1d122d0dee7429343286e38821bcc5710ade384a1bbc1dd121a26e214ac05500ae007406d899284ef158c033835884c7124c34a420791de069a0d9c37906f614e49ef419b81de446a0a4c30b28ad02e650880b9165606cc59b846f0292192c59f8b2306ee22fc313880d10422c045718ad30ffa15048a5847315e60fbc598898700464ea427588ba82932cfc59e82070046052405c8b2b142206cc59b846f0dfe09dc26e881d103e1e7c3ac885d0336054417e869f2142261c454909f11423e74302862f244a3e3a0cdc0b916562844237827710421ff437f871315e62b4c183854103362b8c4e8831d111a0fbc12880b916562844237812d157602b49928b31277632f2103c3e502932c040d98b371422081c17b814908be0ae459f8ad315c60beca2b8af2829306cc0a48b36840f02e45958a1103662cdc23787528293052459f41b3840e2c3c59f8263167a0b5ca2993990046480c58084e703662cc2131cb3f142202e4595826316021c648aa90630996139c59180231662041c1f886270871098e05c8b2b142222fc5914207840e284405c8b2b05ae2cf467a89431601081e59f8a1101722cac01182071602480c67a8b3d03662cc487e85a704c506ce3808a1103c20cb43db87ad0f661ff405c8b2b03662c8a103c2951662081c5914295942202e459588d521fa098e4e88341162d081e50880b91656057634e85f6817302e4508414989b22c8a05cc0b9166e052459e8a53040d052605c815d166e052412d8b0104c6510459f813915a60f9c57982fb22462c8a131cb37166a2c3a0a4c0b902ba274459b8b0f090a052459f86ff15a641245809001040f410c571415d9646196405c8b3708f6260436f8713167e2c043a990a505ee0bec15c853a8173052405c871927522b4a05ccb0103d62cfc59180b905f62b4c579815d167a0afc24086272442193445c415d93d6052205cc149167e1c040f5832d0f661ec4433885d017205741038b3d0e22520c5988d730c3e13ea103c2bf0de212049fa415d81722cfc38081eb065a1ec442e87b310ce11842488b3d057e505a05cc149167e1c040f5832d0f5e1e143d9886703f2246c2698b3102ba43f44f58b17167a0afc2408627262e1a144ca86d30c8e192457186c7027215340ee8207212a2aec05c89d126fe123c1ae8b0e8293008c59f82631602480c82e87b70eba0a5457182b90d9e2cdc591932702922cf423084df0046041c6c08b3109ce5012367c4dd08bd0a5659f802304c62c0482e87b110ba1ebc3cf87b70eba480c591829525c20c5c379426395a6266459f80231f9a0bdc1838af302a21b3c57182630f461d744508b228d9f008c4cc8fcd060e2bcc0a88b3f0d3e0bdc0f0894d167a13ec591825b0c3e0a3408388a121e6274495b8d530eae0a6c36782510f0a220455d494d967e008c4a68b2293332cdc4cc8b2284c7098c7c2499980462cfc26e81e106ee11ec0838821103e1d3c3ac900f15e62b4c011810703c21504571812b028d22e69708ae2852b008c59f84df16021c0490181e515e60c4c34f900f21421b2407f829515a5098e131826d21422bca29dcae315a627a4579445f99e62c8c23d8a1087cf0afc15c8b3d29562b8a1f2d04915a5)) (q (ReplayFast.packedGroup 6 0x392410c8d611b7e00d42c98559194a39b41098fbf0ed21dbc3b687c9109621147988ec727d63a4416786bf278e173c2d591210c923b0a2d5c66d0ce619dc25a417d9b7e421474882191ac200d42ac82130eda21147988ec7033a008c3b8873505a639b42ea817d03c616aa2eac0350ab2084c3b688450ee21cd43b48fbf0c0a164c3ab875b0f0a21442ea85b90b9e3d5c8ef8aa3110117562ac82130ede212c312862b0cee17d210cc06f1b7e00d42c9855910c63efc3b4876d0f0e1f244228f311d8e1ccc0b6816f0baa086408081070c92392490b88d7057a39b210ccdbf0ab2164c01a806f1f7e1ccc0b6816f0baa218c3b688451e623b1c3b487c904323924324d4690c3a249476042199b7e218c3b488af0432381a2eacdbf10c61dbc42587690fd61dcc3b88203194a0ce4761860310e203942108d4f118a1d9c394935b0d3a1bec32485d5025202c4270473d9fb22312399cdbf10c61dc439a8035232d1bce037878324cd1bc63028aa323891b8e1df8ec68da70a1c6b046cf9d7a3b2415692be8a072d5c889405b8e121abc35e86bf0a063eac40e882515f62b6c556878500b60a7c8174687a26e333c3d38aff26ae1a1c89b46b5a2ea3d7a347cac10ac21f1a342c695168106ce1c881b2873b128c1ce46658b9635ea32fc29705260c1c8d146559cfa354c20a842d1d15193e2d08c5f170d19368608409052117667bd85d88b4f523c2d38ecd085a358221cca9713ee0ae454940f5887203d21b3ce511c6a3c0c7888e9f06ce374a323cda31922397a256c4ad1aa517de4ff922d0cbd17d62e787030be90fae7e493a485c3272415082e1017228240f4871304a22acc05683531f8e4e92170cb2105430a8438990628543272415087130bee2c1a150ca09004607845658fcd060e02e41c182e1164e1bf45778b15063605442e680af06823f2c8628b1d0e721244274848b07ea39f41508ade85c328240118acb1f9a0c1c1c181e115de0c6c0a88fb909222c74170812d156602b41f58a388bef17dc24a83f08bef1254a6e923e817702ec0fe85e7808230921d6c4eb075a249c46c8fe12201008694280208bc7324c88b45d792de008a2e5cdd71e3a3c1c31f8f148b5346b44db424d86d209320d9c4450365082610182091b3d169e373948e8a0b2e5c17944a79a66341c6bd91411a9112162b8884888f70e0424a80e688df2abc5868a05138e2c4c05681ed1f8e3dd21eec05918250e3e0218c5286eb2bd45a0873f16710db63c088108633242402e42d1a0860b4415b8499093a071417642d18cb6127215fcf1f1a5a376c60c8efe83f707ec0338383034e1a3c237836d208609bc80a82bf177628245d88bb50c96173405781e90e0625ac4b6806b1f961cf439c87410ffa1f8c42a914b07ba29942fa85910a9a0b4402d835f15660c6c1178ba685a30f7430484a70fbd0afe82183190e163bcc15f898f131a29845f68be3025a02bc2e6902d21fe3f2c2b787391e8e1d043f183f50f6a21541ee904b14ca164417b854d21d6515c3278ba905a20dd215fc70b06320afc52b8a5b0b9a3f2c3258f470e820dd43da88552096299435a8a6286db0194033801904de40541b692650dde1b8c1ca9291056d07ee0d3868f03f60e3c2218043208612745288f44871f410c24e838e8887371c3ea801900d223dc499805921250e3e8a8806300be02ec370949507561fd20fdc68f034e49741c78ab308f611bc03181fd00be121424e937f22c6139c0fd8bb517762eb45049201176107ee2218a6117da2f8c5fd8aa5025a07ec5fa44858cca04e486e88870fe911ee1c78ab30b9e069c0568485208611ea242cbbb175a1de4504438f84a63104237847b17762eb45048bb1071e2ed223dc44314c22fb45f183411799110e15f8a4f14b6110c52b446f93e226cc15f89e487fb1d8c88743eb9e8e0ff21c3c52f0a7e167c5b742ad88be0e0c1c2814f223e0924a5783870bba0fac0ea8dc712a6126425082ad19550e1e7eb83bd2781053e0a7825501d6117c1c1838728ce1f5488b83ce870f11ec1c381a508be08f401180eb070a118423788751e8e208c3da8485229e3dd4582448595fe417459d447b829e069422f80eb0cae33a497688030bd600646ad90230bf217042e1847b0e2a175c2ed895b0e4e190223dc5c30b8200648a689ff1b1209c21c3c16b100609f4674806f14e10bc68be81f310ea3d1c4118505222a0f64570414f829e09260d2845f04c1053e401814f047e0694075845f070a0e0c12492ed0c36195c10987690ee23d443e282f11dda3af470788d3249a086c02582990536443c60d84f91256494425889fe85e330fc70e83871c0d09f60758d66829f4bb41c1814f070a408497681a513fd053e1c1845f1b8e09f46b6814f0cb62fcc31490430dc6178c55089fd159226fc1a08acc84fb0064887804100aa268c2f3854525a21c9c86b414f900619a41c1845f1b8e08fc01c827d0e22200c334823f01d633a430d847b04261da43be8f51187e3bb468f88d31f7e089c10d902305920a6c0a78977183509f640181a501d6117c1c2846103e633a430d847b04261da43b5877d1ea21c8461f8eed1a3e234c7df806f0b022b8411585c9207d06961c1845f1b8e0694389866925da0ca407582f11006186c32b82130ede1e74161829908f60a6c60d933925a2) (ReplayFast.packedGroup 6 0x3b2c74886bf1b7e4ffc022c5251701000e0018ecb1b7e3b2430d816f0cd205e47668695008a358420189bb0ed23b0c7a880b10532196ca689377236a2d42058c0b11cda3b246df80451ac2100c3b4816f0cd2186c0bc8ecd13763b0c0d58e4902172a8c70340b19d9236fc0228d6108061dac3908179021501160b780031d9605e40228e91044205f4761816f02f2061c6df8ec90cd201147488ecd0c3608543b7884b0f863b1c0589018830f011474881b10cad02c60588e0682fb03c40be870f066646dc2a18ff1110624fc0c7897d11c505f696893c307b505e60018ecb008a3a440bc828d130505e60018ecb008a3a442b08179150639220bcc0031cda3b246df8d6108061dac390876f0f3a1da43c38f510efa05bc334861b008a3a44071817904d20b1416185250a4605f40f585811a3a51549fd41798bea39b20b7c0031d9639b46df80451d2205bc2b084f71c923b24703829b234e3b0c9e5878d0ede4ae20b7ce6d1b7e3b2430d80451d223b347ec8ad51c0e042c41b883f15461dcc72492090da5042e7648e071d9a000c7658e6d13360ab402c8fd90c3615c42c085eb070602c476180451d2208848db9377236a46cc1be939d1d8a410c995810b1c922a8c0b6c8590165042e14382dd0cbe1f5c13040b395460a6c8b5879908fe0b12058cec90ae2000c7368dbf0c36011474889bb1ac20a1c7248aa30de20a6c3cc883710b20b0c16285810f8607ac42b404f80ce039a022cdbf00063b2c76492b90ede212c3b487c90efa01140588d1d1d9a0f041e48ec11d8e48c48d894131c92128c02740b19b7e0114766855d000639b4652803500de22f43b487710ede1dac3be873510961e7439080b116be089c29085250b2a165c7648fd90c56160437e84bf0be621343c2809723be0bfc440829f058502c616480b11b7e011476688bd0ee21cd43b487c900de00d417b80031d9602e404b8c7d23be05ac17c8ec71f9a0ef479e8ec1299e17348e840b19b7e011476688bd0ed61c843b7884b0ed21df401a855d00063b2c2f585fb1d923f6436785810a3614842b4852307062d7c8d9862b27860bec12e8b02808b000c7658dbf008a34740588ec925721da43be85991d82195c3b88735077a31f476340b1808a34746df806f1d924ae43b8873505920b2c724922f28863582022c0031d9636fc76492b90ed21f243be83c11d8248c472480451d8e46c425184a5009f1874761404580060f2476540039b7e164c022804f1d2202c476492b90ed21df41168fdb00063b041df8ec70d862e02058c0451b7e1564058404f808a36fc2ac804f0163347432b8c1e809f06c4027407584be02e2027cdbf1ac200e402285930ab239b410987690ee21df47a88749232608b41148fdb1a3a0024006806b00ea3b0406d804f1d9202cc748926b016205ac4df8edd03d204f427140b39ac202cc0bc86e2816736fc6b0803904261dbc3d487691ea23b7418082b926be381a058cdbf1ac200e4144926b1c9205ac0be810a809f036c00c803f1b7e358401c82130ed21e1c7a88ecd016249d47618e4901f600bc02c8b51053206ac0098296808b36fc2ac82c9009e34740b680b3008a02c47618fbb23460a6414b8dbf1d9a3584431876f0f3a1da47a88e6d1fb20b145b08ec501b617840a0c39516a102c66df8ecd1ac2218c3b7884b0e7901160598ecd1b7e39b40b682c90b2615641018ca501de011488591a3050a0a1c19c85ff1d220b3c35f893d16861da43b6884501624f1a022c16d009e347402280b30592164c0a08c5904f202747a941419d9a36fc49e876d108a0a1c7e08e90816739b46df816d059248bc6b08ec9009e34742ac84030eda21140b780b305fa4562059c16d059248bc6b08dbf0ab202cc97489971d8502ce6df8559009e34740b6816f059a0b3c164922f1ac23b24201876d108a1da43e4877d0072164c652920f22b21bf42f686c31d8e0efc760833d10d246c48e884a30166187476194b907e6050409e8cf70ada13820b7c2c9245e35847648dbf08061dbc3ce86131d22297c14480f301f62b5c187827f062a061c761869f06520a640b589bf12864ba4161893115a105b60278d1d1b7e156472482cb1d2205b46b0803904261da43b88f510e9205bc30f8ec91cda05f40858fd50ab2084c3b688450ede1e7416982cb0b26483c8ac86fd0bda137c866829d091905f67368b611d8a036c2f08e07072a0a6ca51416f9b7e39240b68d6100721564109876f1096013c68e82cb1d220b2476686051e663b1c0cf850a82db013c68e82cb03623a42058c4790b55013e1648dbf02fa3b34736901d0ee21dbc39a879d0432013c146922f1c9202c419491e90ba902c6146806f006a45b2027cdbf203a1dc439a8035232e0b0410c817d1d9a36fc0378e6d203a358417b85930ed21df4115876d108a1dbc3ce8787006a0b240b5816d02de0c441448e4901c60b542fa8e491b7e09a42948607125202c47248e6d1b7e16dc76185930ab232947038241009e12cc1588453056517562fa82c2858336fc164803502fa3b34736901d0ee21cd410c85d506521da43b7879d0f0e0c5401182891c920b042fac29b1c0d0b066b08e4901c639b46df8ec90b6e09a416182c11d8617fc33e81071d8a2b7c30a82b0853b19c414e82c28bab05ac8cb42199b7e223c748417d82fa))) (q (q (ReplayFast.packedGroup 6 0x367c551816d286d02c6015846104710006003802b08c21a549a18ad507860a1c0008f191ca639fc2a78aa302da330a000c2870ac615c40588e591b3e390c0858f5120220e0c85583c70001042e41b8c55133502c62b180b11bb63a142a9829b02161da41098035078e34b2085cf51268e472477840b18ae210943028c5509f9001e01584611bae3c742ae80b107863a049a182391e2a0a1c2128e5522d60a6c42c88610f0e1dcc0038852816300ac78e846101623954143823881633c6c6eb855d04221dbc4258c6d1e2a067405880d51a5102c678d8dd70aba08443b7884b18da3c5466a8035076e3bec058855d04221da43028205067a164486f8479170215cc35b86af096900ae7398049051a151c2c4802b02160e0c6cb8d9f1ba20a6c97a83931b9904662a68dd880570a342c48e73070601242a3802b0216498c08c85530cfa482c41b8f5117124d44000c001006a4e549af411983123bb2085c28d0b1239cc1c180490a8e11844618393021500ae6fd8e1d051a19f456a828d0fda16242b280490232230c01587c1120e386a005c003028205bc00591791c41002e0ba8e731e3a06c4739940f0a963a146ed90111e3e14bc17b80ff1a5a40743b48f510f0e063c71e819505920b6c72c829b04ce002c132419583ea43c411d418fa03a1db442287710e6a1da43be80350b2643d403791930456465c8ac880501921a7c11f81e302a217ac2f78261256e0b8452c41899e0e1e2472a4175872e05be0248e191cfa3c4c739828d0b12151c7818e510f120e4c774414180060504143819a8283000c02481410332487410483c7078a0eec0b781751d02387472a8f071df60a6c20c878e82eb06240ba8df71c9e395c2958e4c831337ec73d8e830a5639e20bac54f0cee05d470b8e15083206fc3e141758cee153c55186f110b21af43e18f0882df082470d8e7f1e2a394c2aa8f051e2e3be42b88605067e25142c887908283187c00182f701fe08240a08da51bae365c6cf8b8d198619dc2a78aa30ae20a6c1c186f10f3220dc42c9011288a0b14161858122d637640f585b10d7a0cb46ea87b3076e1fdc6e78437067a1e444a241418282000401a8d171a223454694829b000e1ddc9af41418aba0824109876b0e4205bc72a8df71c8634542b8899b0cee0e0ca0790110a62395c3ee86bd1ca60edc726889f0c46139c7f8814082df1574109876902de0e5c302901102ea37ec7408e830ae2437c73c83b71cfe28bc35e8187968605f62bf8b1282eb40442ae82130ed21e1c7a881751c3a0a6c4a293471e0e10a477641758c0a157410987710e6a1da433b8aa327fe313c6888e1f0d7a1adc35786ed1c3617b41db8e1521be1f843f48c2682df3c3c70c8aa31cf905062ae949f0425042e6fd8e7d1cf639fc72186dd1ced02c66eb93f11e35020638b92ff0bf9000e00e8081079e02c40018e2d17b20b6c72481411cd902c600e8ecb1b7e020468e901d0ee21cd43b48f511d92000c7168e91016235840ba88311d82519c11f8e07249a0024a2140b1803a020473680b1021639241e78141803a3b2c6df80811a3a40743b48f511d92000c7169467047e381c2b88cee821700747658dbf0102347480e87691ea2000c7168f3b01de0a641e79467010e094c5a89015064d02c600e80810cae3f640584081800638b403e801d1d963b241058dbf01b600fc49b81bd02d6358401c8bb90ed23d440408e9102160f2c0c4819510b600bc0708f59136e381c1c18e6d16c24d4415e81411d89042e6df801d1d96186c0018e2d077e2f6476382c90d8611d2040c0031c5a036c0de8d61126e05ac03e803f003a186c1058dbf0026209c720802f1d8e0f2c07094672312091c20d890d1d8500767648e6d003a19f47628fd9030e000c71685a122ae17e42fd895b0db100766df801d1cda05f40b78ad51d92042c0018e2d0102381ca2b93510706063c3ea9116831f09444ff410b800638b40408dbf007235840de8656803b36fc0018e2d0102186c00e9209042635848f18656803b000c716817d05b63924764861b0ed21dac390810b0bd600742b48580821739b40018e2d1d9245740858ecc82fb3b246df80031c5a02049d592370cae05f4703418782de3b246df8e6d030e3f640018e2d1d9a2b540cf909b04a2186c0c785310b421ab404184eb1d5a0c4c748419f85ce0b8c148401d8b4217aca5382550a360074801838306fa0ab20c7c18f0cae4d8c10585eb04aa317484d85690a01063e17585a100fa4eac45b94a72839061e37586df17fa05be7648dbf000638b430d8669030e05bc6558ac10c1e15842f5807916d2195c2b490a8830f17e49688561254905be7648dbf1cda000c71689a50b420204105816f036a446488b94670dee195c00e877b120651d42b08ebd055a2974766416f800638b4105816f1d9a1584258864e82df000c7168e070cd202047648dbf02de4eac91b865702fb4d441c187d482df187c34a8e6d1b7e3b2470385710cd2186c427816f1d8e05f432b821526a231743b782ad0bd6212c9bb87c3236a3b0a0becdbf000638b470386691d92269403c937707821b940c3817d26a1061e703823f0c363b247b2817d870605e693b82ac82df05bc1e4865682df39b46df8ec9000638b47038571134a186c9a88c5d07060ab42f59377077a1b9493b40b19d9a) (ReplayFast.packedGroup 6 0x3246d28d1716ce39e20cacf710a11063e511849f1cf90626883815b18d5016e12f805b0171061e22481dd12fa14fc1f44183918a4ff41fd417d852652847ff8d8282eb17342e78b4c82df2fbc5348a6e828b12dc20540f98e161c1c581401192b2004407c86188167316c8aa407b8d2a4d0c5e1407180e20e5c059407187860e5c0b6402b801e000c1cb802a8093158c31c807b16a500ae015800f0002000c024807100ba1b0c7868bc1028a19f478a41458d862e942ac82110ed61c841c98f150b0a3baa073c8ef164901262b18175078e05b434a83b900ce0e040a2804907264d0c11c806126ca2874073945f1736170499a85fb0bf213e43f383db098223bc0b7417582da0a442c488ef159505be26781a71cfd05b61dc856300921e841e3816d0c1e183444591b682db0e040a291f31fc205b4260864f112609aa0b6c14522d24304a1291011b0e48dc7a74071828a01247528f11001615940388bc102da18e40b7916921820eb490e417384b60b820b7cf111e2e3c2420793990aca0514024839300c23f843108b21188a23720b6c00b0516395c78b8f110092184431a860f1e12103c0b6925f284e1fcc50484cf08760af4470416d82da3ee47da407180e2002a0b6c3e302ad01c62b28f170b1218f43208f092732103c5bf890709ba509c54d402b801e0004001807100560f0c0b683b71df905b60b683c31bb2154c7888ea5078a34ac01a816f1e3e1e8472b85df05fa30340ba8f0882df154c10b876b0e4200d466e83830d721acc33a90ab0ad6146a015c0030002003c038816d07860e0c015835507261afc778856f078a376c6968035268642aa015c16d0a9a0f0c1c18565078a1e841db839302de0cec2b78355041205d40158ef71a4239346e7860b042e1da43b5882b0e4216c4903402b841205cc68a802b1b3d05d602480f10c22496490e41738b2215bc19d854d02e634346919149127905ce2c8856f067615340158dd31ba210f43058ca3105620b417e87310f96351c8d7402b8ade00d4015416f876e1e841e28e971dca347c7258dcd006a177c44f82fd09ce30348b48ee682db0f0c78d816d1d461afc78e416d876e1e841e28ea31df634a472a8dd70ab200d42ef889f05fa139c60691691e0d01c60018397001d00ae95f90df0cd217fc31c400f8002000c0248e73281e4e3c2a5853100ba003c00583c5076e00ac00586bf1bb634b477f8bbf006a227c0b582fd09ce3fc47858c0d26aa3962007c003000201747398049281e14c42a5938f001e0f141db816d02de05cc6868dd71b9e16440388fc11082211c3e4884b0746128c7f88dd1185644820b9c003000239cc024800f271e0f140b783b702da503c2a5893d0eda21142de85250b222d0c7b68efa82df01249c783c5076e00ae6958dd91e363bf4038874b01920ff2007c05d1ce60124a07852f0a964e3c0b7817300563c7c78b8dd91e3622f40bd80350ed21dbc53887a900120034007806f060638ec16481af1c3d00ae085816f1ce60174a07854b028a00ac6ed8dd51bae51240ba82c906061ea43d5884710c216f42928c2b0c5505d608581451ce6012402e938f02de00ac6ea8ddb07a22f646cd8b27112e10646cf89971ba100ae7398049271e503c2a5817307a214bc80e905b006a1da43b785270b261ea40158f191e3a38f40bd8a710606002400682c9035e3882015d01d0ede1ea44258771102e1da438f851d20b6163c2c685250a42503c2988e73168605d40be802a82eb118402484291fd23fc421d84a3097a440462b804b02ea3c54775857f06c905d60bd8303060a139418d85ab214905ce6968d0d1a5624f43b688450b7a14946698b4282df01747398049281e14c42a5938f077605bc78f8f631e2e3bf40b98e3b04221da43b787c9109646c4a0984a31fe23c220b9c049271e3c5c7b18e731e3e0eec02e940f0a6214bc2a582110ede212ca0993f91e1105be1dd8e7300ba503c298852f0a9605bc6ed83bb1b9e37547b98847109605cc6cd81751ba210649ad417587764fe20b9c89714e60a9c6cf8dd109462b940cd416f927a14743b688450b7a14942c88eff030e3bea085c17502de042c73981731d421af48088ea482eb05bc0858e731d4e05ce808800a82df042c739804907860f141db8f5f268608e42a5835502de1afc35d8f131c4234b477f82bf1e3a376c5df894f00e200d42c8874b02e628dc1d080af218a3f2a0b7cd2b1dfa37642ef816b26c905b678f8d2d1dfe4efc6ed410b9ce602ce9a186848163036c0de402b9e3a3c54a098f0680171b0440040078a9e45c495c40018006002c01580011c42118434a8e1d0cea365c6fd8ad5050e37dc3028049000e104c2128e171c36067490e4007925a3872000c02b08c2001c0008df301620a1c34a934301663a1472c829b02da0dec1c183891de21154085416d9d0a396414d85ff088203c47f3843b2086042c5cc858707263bc2085cb9d08fe2902059c46126860a1c6f98049021602cc2ff86030c0a393c0788fe702820e0c1c483591c9614b429a927708a2113c4998183113105062b88c3c816711849a18571237a30f41c483830c5e104c21283590a5a14c40a080b31cae393c7258e53147649dc1e28e4d07aa1f8468a414186b214c42968e7b1d0639dc73f8a3b24ee0f1473c83d50fc2345a085cda5171a)) (q (ReplayFast.packedGroup 6 0x9c434d87ff04f20dfc45a80c30a720f0480d83bd04fe0a2c6e380a081d3186c4ae8b5b128d028630f818f0ffe097c02c93ed00660e541bf85690bd616bc24e82d10cd2126416b80a102b2105c0748dc482b308f40ac8afd016f1b1c5cf40a184be08f40c787ff00b24fb405084ad02b202da145ccab093909fe6e3840c84f317ec8218baf04f2063c22285dd04e2097412f805927da0e542ce86e9003209fc3488727165909fe5fe827f14424eb213fca7f0da22f9213cc18f04be0e546e34271872a1bdc22583dc83230a5c11c418f8092063c12f80190bf217ec0c8838d0b82317c02c8a8d14fe08e20c8c5c300b2097c88785f90bf6063c97e8a8d1cea08e20c7c0491bc6063c97e85fb24ae097402c825f0032170c2e08755151a01ea0c7c5fb00b2304c67f91b31fc222d41de83a70a223f4416f8455031d05964d388e507163494683849d083e111469141638bd619a499894d10c6a03a42b4879a81d3154c85440b7942e1a4c6a985af004602dc25681070996280c84b8a14816f16bc19540a19aa601242eb407b8dbe1ba403d906306262f94352804904be0c9c7a1407b80f6012412f801901420c4c5f2820105ca1f5447140a1898601ec37586df0092028405b80e9033a12844bd8465136903a626186eb0dbe12844bd8345136902de02480a1016e130c37486ab09d6467418783cd074e1284103925d04e1028626180a0816f097c2f040a1894203a473e407b8092097c6e340498b82097c00c85af009217e42fd825d02ca064429c80a10e3a0dcc1b7869b119a01941ca838103e6058c17b80b717fa11b4115826f034e28f47d58ed100f508ae017822b02362f92115c30b127e1ab20b1c0a103220e541c080650bf61c74466836f02ca097412a85f90b82170c12f801902c60ef41e48bfd08da0a4473e84bb069a27fa0b1c0a1009206441ca83810bf61c74466836f0bf2170c546846d171d02860c880490bf20e642ed8bbd02c605940c885390bb608ac13c85c30b82097c00c8f431b12019473a8f3b014109e68f9829084570974115831300c2019412f8019208217040c885391e861ba40b28279050e324ca5382f484f3012412f85c30b8209740c885390bb617e45de8f430032362411592d3176e0e0c06989ff273e4242115c191009217e45de85db02c60e620c8c1650092097412a85fb0bf20e0c2e085c304be00642a48cdb0c2e256c1498291262a01840329041032208ac8679079013a06740f99265079a0e6c2dd422b86263cac2f182f48323018412e81650bf617e42e085c304be00642a4895b0c2e0a44032904104aa0e540c8831312923cac84782f4832301242fd85f90b82170c12f80190a92185c98a816512b60a44149895f19b609741c1819d122505962e085c304be006411585fb0bf218ec024825d00ca059430b879b177a064413c8d89266a23ec7a181cd038a07541ca827f1ec2247213fc09d12e509e62e185c10092097412f801904560e0c54f4191862e0c3c86782df0e3a4b4a0b2c04900ca01842e085c304be006411585fb0bf218ec12e9315144209e41cc81650a92064418b830f1202058a0c8c95f113a31ac731819082cb09e42e085c304be0064115825d262a28842fd85f90c76012412a86610af61ba413f8b5902ca2b54635819116e239aa13fc5f904f2198402483990b82170c12f8019045609749be42798b82170c12f80190456097498a8a210bf20e541c08e7d04f22ef42364279872a019403085c10b86097c00c822b0bf617e431d804904ba09542a4895f188e064444e8949211e198a0c8c30f18d6191a024c0490b82097c00c839718bd01261cb8279078e0f0c1dc85c10b86097c00c83810092414c02e827f04ba24248308f3903221a8c74a427f8772414c73a811f02aa3eec2ec4279872e0d5c1e183b90692170412f80190702317c02490530002047c030899721a101261ab83c707860ee42e085c304be17e42fd804904ba0e5c1c980191136115c2368e7d040e36241a68c07262909ae1a4800102750906808811f823e0e5c135411f84d2090414982790e2a097483184c3220e0c5c08f427984d2090413584c3094109ae1208293047109a612082930ac64d8c5c383c3078e09a40d4825b24d109a613483c70786158c5c3936307720904149826b22aa06a417b910304f20c242d78ad7120e2b3c4df8ad115861a840f89499204d09e61e183b90ac64d8c1208293078e2e1c13591550352440c17b85af01722b5c56789bf15a2008c34e902484d749a41a14269878e0f0c2b18b87236e4d8c1dc8241052609a40d492692206241c1328f191ece3e843c0426980ce4554934847a84cb04ec56542418ac6378c12083b915824c3c5a991b7254a2e1c25883c306ae09949648b19189a099e03383c317260984824815712823c32132c2411bc6019c1ab83c71582158c9528b5309622e1c1dc801907263d3a120cde30bf217ec4ad8241072201242ed879a8483378c03380190b82317c024418fa706063a116c90527364b22115c9831e4108a600782279af23c646ea8f05044315744dd4219a8ce38e2105c25f26ee232493b42099d0239dc1c48e7c840b0d2400741f5888e2d2a0dfcd8b0dce51c20dec349055a48a43958dd71b4a373433b89d883634504719406f819234346ec8d9b1ba201bc20f90e8835f) (q (ReplayFast.packedGroup 6 0x4e246cd85eb195e162c12f87d5294d063e20f8497088a3742087d1cd0eda211401a8c91071601241c18349055a495c2fe871527ee4c8412a85eb07a60f3ca33810f1f1e128471a410f8092097c78883fd092e35f4222841f1e1100d612a803d021e01242f580351bae3c6c908859128ce3bea01ac18f0aa600d410a876d0ed62114390923d0b0614842dc8e1e831f37642a6818f03b3210c39081d3a47a365a0c7cdd91f26519c6e7410f809217ac01e818f006a375c0878d9a831f063c6cd8e3b1c72154c10a91dd2421063e0878dd7266e3c6a087c10f1bb21e4c089c5711b2d043e2a982170eda1dac42287211f1e48f470f40b7809217ac7418da51ab638aa01ecd2902b2012468680b7239a1dac390803d1a5a097c2f5810f09aa436468f8059031e0e0c1c592571a4a12c42fe93ed0e2a341c08981d31a45063e0ac85eb1a1a02dc8e6876b0e42157c0c741659a52343405b91cd0ed61c840ac85eb0abe05940c7d23d1a2105960ac85eb1a1a02dc8e6876b0e42135468f804921b200f4696810f07060e2c92b8d2509624d6468381131a4640ac8da403d807a349468680b7269e34a20b1c18b062500f630f803c82b302dc68681591a5a34a49a78d25007b345c6868d2919a600f20acc165021e056405c80b706920f4c1e7839b02c6132c4fd89ab2486032c507873909da139c4048023141a417c50a4163817202dc686855f0692195c0878067140a34a41c5857f1a4a084c0b18c9082cb345c69480b70692195c8ab859b130a344479b8d2482b3345c0ac8d251a52344405b8d0d0cfa0e2c1a4865726a105660b2823f04a602dc686855f021e01649f68d171a52344468392090ae2044c3b48d231ea2111410d829b02b1059611f8d1f016e0d2432b8d0d1a52344402986f4821f038c05b83491a1a195c2af82130ee21f140b2810f1a49059624484812275043e69480b71a1a157c1a4865701c6345c10987710f8a1da47a882bd1a224d7c9a3804b1a3e0e5433488e502ca15fc9f6849d04be096c8218a3e81c7038c692810f1a52343405b83490cae15441098163192202da0b1c0b71a2e34a4686876b0e42461468f87710f8a1da43c38d1102c601041118d230a8e251468a4163872a34a405b8d0702ca10c420f868d1a4e348c8da844511821c72087cd2901c6349468b8d0d007b02dc696855b007a08548f287690ede347c425810f088a3444551815988123452087cd2d016e0d24691937b03b1038e05b83490cae34346948d1107164d4205bc0b51a4a01c468380b7016a34940ac8d2d01c619d469440e382c634ac0388d0702b234b468688630ee21d2405a8d25085a043c0718d15001a1dbc42587690f920e946918d1d0a3e1af469383b71a42187425193c882c701c468380b51a4a05646968d0d10c61dc43a4842d021e0034086876f10961da43e4855d1a3a51ec2d78d170cf2090c28f862f03ca1c0417f852507721e5c1d18d2082b33434038818f1a0d01c605a8d251a3a0004007802b00e20e0c6958d0d0ab208443b688450b7a14846948163187902d668e91791a1a34a4696823d1a3a056413c8d070ade02d400742799a5a34a411e8cd3187908f61c1800f1a0e218c3b487eb1a3a15743b7884b0642348c13c827f088a08f43ff8d2a84ff218c3b7884b0aba102468a8c2122d508f613c8383001e341c43187690fd634742ae876f10960c846918d1f067615bc4788d19047a34841db8d270d7a25fc28f85250afe1be211ec7c90aba080c2c8882b0c0a345430e84a3236208f468942798706003c68388630ed21fac68e855d0ede212c1908d23040610cc69383b707863484695833d0b2209e42228d11081215c48538d1484f30e0c0078d071a3a10cc69383c31a5651ec2ae83b71a42080c68f856f0c4508f616d899682b351ec0ac8d2d0f9a349468e839128f608543b7884b0ed21fac2a9832108e2348a0c7d47b1a3a45e4068918d1a4a347c1c18d29257e058e33e8d16816f050c68b40b58722347a03fc04922ad01ee2b0804922ba4ddc1da4079804a0daa024c079009252bc2f583b907820ab4001865700f5012612f8019016a01fc40980b50d2a4d0c05b80491621030e0618dd6816b1ffc05a8657000602dc03c85eb00f5056668b8d1f1a52343452e8d2c8187292c6ed40b58792030c84e87ff00f2097c00c85c30b8201242fd85f902b21f5405a8bd126cd056602489668187097c061803f014a01243ea407b8e5601ec6eb40c38ffe195c001807904be00642e185c100921f542fd85f926ce2f444818bfd037902de03c80b70ffe0ab205bc079070a158c1c18358814305dc21987e510c501ee3958c691b9901e603c8395031d01e605092770a5a063c8bb857900b2097c9f680c304ba222c03c807b052d01e605092770af2063c445869b04aa0974296917719fe1114226853700b2097c9f6925d0186118481580791d9e1f540348dc71c22529c05b84cb077a056414782a301fa058c8e192a682c7097c17889c482b339747de81dc816f028412e825f031e3b3c0f98079206a187c12a925d0b5e0f349b3839b05460a3c17b800302b202dc6ef8163082d02de55989e1016e20d45d84159895a2a02061c18f0ffe260c050818f072a17e42fd825d24ba09c45218d4b20c6288403d91071cc102860c7825f00b20e542ee825d0bf6) (ReplayFast.packedGroup 6 0x1a5423092d10176094c06f80d700be018c0648b6d042e43d43b48e391c7638f46fa8aa30fba38a402d8af71f1103d60648e831b4a3a04715854d21e902ee12d889501e902563e98af7052649a489c8f6a80df026403a85a503fa0bb4388806700c6017c12980d701b6025422f948712d226c48d9857707ba082c34885a328ce14e425c8dc928a21ab40af8bf10e6e000c05d80c9094e25c403740bb84be032405d8159094e06c403740bb9a5e378487a8e3e812b01d406b825b00be018c2d281fd231631c4612917904e901d603380db0296025412f807526fe13b41e993770a861c9410487d7251e117a03ac09900ce035c0a581fd012a117c02c81cb01760dfc2f3814b21fa025422f825f00ce036c06b81fd00ea2d4c90d863d07a60f3c60783e10426285c7dc8f7b13fd084e0fe844d0a1a13fc138895b0d5a0ba4172828e80eb052c21d809508be000c03a8213088a0fe4040825b03f5084e50b8fb90b4e07ea05dc14b039602540338baf093a02ec528902b1de9072e04a845f0296019c06d80d703fa097c93b853726ee40ac1e983cf0ebe139ca448c9314aa11f477a414b80ce032406b80db0396052c02f82532086288c24f949528ce4dc20a5c0950295072e04a81cb0297096c10489ff0295072e033809524ba0ab404c409581ae084c03384a104ee0864109825b01b60254033825f0192056406f910d2086288c6e98f11123e072c03586428433096c4ff80948427096c04a93b30426019c24e421383fa096c04a804300ce4dfc543918d0426035c61242139e5a27fa0b4c4e702d1025606d80751d02096c04a857d04a603246d28d17035e43d4a338e2a8297019c03a8e8104b64354a3540958296036c04a414b80ce4a2457c80ff00ce097c5ee821302962812109c06708f902560338094813308241a4804300ce003c06f80db00be096c04c805d121644ba04cc20904b6036c04c866904260bdc0338349001e010c5638e2f066e11848bc8f7d05ae4382109c25f02b23694740894f1bf50266033820904b60d2400780db012b40d412f815901924a246d28e811aa608543b88735012a026410c42119b2e12146eb42098006097c03380db02b200dc395825b1b2e4db46eb84850cd24a220f2c4cd179d029606d85a8801b00340358f910149076600c803f0b7e14120bed07d100d058659781a6821f05f414b40b788560aea040d48d083a10d46ba401384aa004a01ac3bb0005004e02480131e36375c49e85590eda211401a8efb28ce38e42f58804806b01240098f1b0bd63e4a009c255006a0584009800303b2020408785eb239a1db44228c91100a02dc2188e3682c3004c00181d90102043c12f85eb239a1db4422872b100a0e0c3968d48816f000c04091cd0eda21140878049023217ac1df80b681d700642639061235902de7c988051c61004e05b808100920464108876b0e4205840249179078a04642f580eb04be0eec1e28019008e012486c8013098e45e49e8889282c3012408c808104221dac390876d108a02dc1e29179021e17ac02e8bd301d73c3473f8e1b0cfa49ea05bc1d90102043c2f580b7077603ac2c991c081d702040878049023217ac71e8e310b2203ac02e91bf278d03ae1a48081021e17ac00083c501d502de05b80030e560202075cd491c7a38dc71885910df102de1c181d901d60d240078081009204642f583c5016e35fc6a08d530ae2479a05bc081021e012408c85eb007202dc0b08d5b1c79058601c89f918ba15c470d40eb82c203aa0ecc0351eb6162c040810f0bd647020e9c72b000502060408034831f19f46d24081821e012408c85eb03ca020469980b11b3607647c740818102063c1e28002831f07942f5818e810317ac0f280810006063e01d818e8103375410480490aca020430884f1285102066ea810f0776373c2c8820903ca012408c85eb1ba2106c10985b5174a020441b81d28103129402487c90fd646c41d192331b3601ac6cf808104370a248d542139082210c3f58721190a44ca104c1e5021e012408c85eb1bb6084c00183bb0412373a109cddb00760b62104c6bd0b2207642da41e583ca05861c1816083cb022c08780491872097c13e8dcd07760e24a578dd322f20f142818da503ca376c6ea90cf0d7a19dc8f68be713e63004a2c870d20f9043e0248dd904260124741810f0412000c1cb9179001e3adc95e8e1e84270124741810f0412000c2a985eb0706003c6be803922f23c7c3ec8e1e821f012478882090aa630e42f58e831942387c33e85710b0220fc3b9810f00562d02104c0490bd6082410d8f11071619f4109851a8437086c01a825f00b20e544db421b80923bbc1a48dd9006a022c13e81190bd6481c109c83f0ee64732104c0491d05063ea368d968233154c08c410f9bb248246be4035806a0e0c087800f206a000c02485eb031e084c7408da51d06354c73b820911a6080c2a98215067645e43b4876f0ed63a144258721043649cc312421ba2f23a1429285911e66086673c83b71cfd084e01a810f0706012461c800304be010c109813500d1084e0248c39021e000c9c181e58e1e461a0c7c25f1016000a087c04904aa17ac01e810f1bae3c6c90885910b26086477d410f806a01241c18349055a495c2fe871527ee016401e803704be17ac1c5810f1bb2374c9f68d33031e))))) (q (q (q (ReplayFast.packedGroup 6 0xc849bb8067062e08f40b5925b10ee053c06d824f236a09c4353814d131603a200ec4a100be096c163801d2586245c9358342803b03d43ff804926ee08f400e814f236a00d200ec0f5003a0b9207ac4a1009203d202fc4a10092017c07ac5611269017e25082c70ffe012400e82e505c64ddc8db88cb047a053c93b80f52655007625086690ffe016400e82ad17fe1cac02f8dd71bb615c42178c66844f053c7b792768423324411b414f829e00749b4872b046e0842110c3bd2545087ea3c93a4843b4c7417241d1842e2c849f08b14830701243474177856a0d548ab4155a4d60f320a7d11f029d053634a87130e2211848b98b23164207cc962832b029a2822095c65904bd043e1b882a3191e00ba086d28d1042219c3ca84870e0a0af409582ab07da14cc70640a58c1e1aa40d7404b80064db43958ebf1a661eec6cf403b878a187c1a483c7009600ec78b80a50452155478a820310c611c43b483bb1dd63be419d856f0b2220ac05086051ca5029602580ff014900ee07f804b1b4a37546ed84331bae00d401d8d97129602846cf40a58d2a2b5417a82968143265c30e83bb20a500ee6eb803f000600ec3df925300b201a2025c0a101fe012c01a40a185f60dba025c23701fe19a401f804b1e3a218c3b7884b01420f1c9a18e811e2a3adc8bb84330d7a0b440d383bb0a620b1c47c90b70d6a055472a40a1807e000c21a9081058e0ab402c825b005d012e01c80ff042a4d0c3b4825b01423d447428f191c42012c19282d100061ffc2388eb707763bc477f80530a26396475381ab234649ac4139104809715c47428039042a1dc43e287490ed23d4412d803f058e00bc0258059043e3bc415e8e23021a000c0b582e0814300e410a87710f8a1da47a8855304b600fc33b8e7f1bf615c4163802f0096016410e8e77047e267c00187ff22ee3a0c35a83bb0a5e1af4087905323c238aa01ac0050cca08dc0bb81d0800b04ec00280a11baa376c6e88dd70a9e2314072885f03061d243e284a5133a373c01e88a70069028600285cb0aa6001409d8227014a00e410a876f10961dc43e285530442239c73d8f0906e600f489280a10006050c3ff8f0286e70f1c4678002800b04ec6bf8d791af635d4699854f0f86216443087eb0ee608547c18005206a000c1fd83bb094a35c21b7c1d11af508de11b8dd682ef19942a980a50cee39ec31f8e7e814b3c2c78c8d6502d605dc052803c83a307446a9423793be3692116c31f015a0e7a06bc36f046d016e02d80d68123016c048400d80b600320ecc05b03b101e602d80788033006411640eb80b603aa03dc01900f508ae00c822a86df016c6e1436b80b6110a1aac019070d0d4602d93ec869b016c1fe42a180b60a8219fc05b08dd093602d824c8673016c94c432d80b60e3a195c05b13dd0c9e00c89648643016c1f2431580322d92188c01906ed0ad602d82b4861f016c4aa430980b61dd2182c01907510c0e02d8a8a834700640d1430180b621ea17dc05b0e590bd602d85e085e3016c1a8402980b600a2176c05b18510bae02d8c2e830b016c0c242e980321a0a173c01920f10b9602d910e85c7016c53f42e180b64cba16fc05b101506ee00c81ba85bb006487d42db80b638420f9c05b03e50b6602d89a885ab016c4ba42d380b649b2167c0192009092e02d824a859b006426342cb80324c52164c01918890b1e02d8dc6858b016c4f642c380b62192160c01907fd0afe02d93748577016c4e242b980b64e4a153c05b23590a8e00c900c853f00646a6429d80322e5214dc0190e4d06d602d81b48037006400d428b803220e213fc019124509f600c890e84f30064a014277803223fa13ac05b2719098602d89ae84bf0064366425b80b61f5212ac01911c5094e00c88da8487006446c40c780b6031a11ec05b04c1080602d8200846f016c4d9422380b6276a10cc05b13b901a602d8068805f0064017421780b62722109c05b13a9082e02d89be8413016c4e741fd80b626aa0f2c05b13a5072e02d89c08363016c4e141af803215220d6c05b1379057e02d89c682b3016c4f8414b80b6273209fc05b1395006602d8018821f48348ac40f5835a3dba06fd06d058d036e82183d9093d014e14d805326bd035e1308309231d0326250933a817704fc94640af814e06e46764099815e2f12042c1e517aa2f2c2698bda80eb1364559406f802602e2033c3331a95018e419800280bf365c70d8e21085e420202dc06704be01d4334806f00c6017c04c80d701be016c05d92d119561a543ff845f04164ddc2a1928f236a49dc0428c4511261f4c11340bb80b6019c031938f00b6158404c80db04be117c67d805b00ce097c952820a80b7019c06d805b012a026405d845f07c201d4a4383d304a6519c06f80d704b601bc12f80c915624dc4a4e84b10932168c4ad84b90d5a13bc22689508177019c8c6805a812b46341e7405b80ce01d403780db04a6037c06b825b00c632ac34a846100b6519c1e783491ebe1264007854b0a5e14c482181af046e043c823926f05ee2d6c562405b80ce01d403786951c16025412f80db02b203d403a806f0d2a1184129825b02962b849898dd900b6376a04ac0750d2a118465592d100ce01bc06d80bb01be035c12d805f00c602547c4414b80ea096c03780db00ce097c0ac80f515c2) (ReplayFast.packedGroup 6 0x1d4439592a10ba6024a03cc06700f61a5458f80650ffe0e0c01288b3010a09dc2778078810b01248db8025080a00a203dc049236e019c01093770ac22b048ab84b1170e009c2a2932b039e071c060804926ee4c0c1e383c3034601ec0b6834280cf012438d801900ce46dc9bb856115822ba4333826f09e64052033c06700924ddc8db871b010a40541378098810b019c0249377236e021401340998cce2ba4042c56309364c0a033c04926ee46dc38d80c50bd2447c3bd83ab04ea4cac0cf809b04de2e42012c0250032019c00f808501320ebc148944f052d026602491b7259232ac0274085804a01249bb91b7158209e49644067803200940338395004a00640338019009205dc008802526ee46dc032806104fa0a2c04c9101059240540428fe9294209ea04cc04926ee00948db801900ca018413e828b013d019e04c839900ce01249bb80c30dd61aac60882751e7e0b7418680bf24d5030e02493771822019403083a70599026602491b70772158c9b192c8810b4054032806104de0a741644025810a026401290550021021602480850cd22d4c24d9342810b13ac02485af01722504011837505b202144848f3d04a24be4522408589d6008c16c8941009202e426585af018602cc06387090a0e021440f81b12696084a063cb3b15e2283c37e86ca8187008c16c80490172412c7fb87b716764acc5908a0f0eba2282059c17315f902be80a8018804b01248db84eb077a059c012907128460c1c1398fe900f60a4a04cc049236e13ac1de802513ea41c2042c4eb0586132c2d794cf0e12407c36b86d50db6171c2e7882120d21ff40b78085169205d45488a1f169e02bc8034085899616bca6786d520d2173482a8b1a804b1aac0b38fe70442131200fc067000a0044024839502ed00160338049003e012403391b726ee00440428669003243f424887ed004a10141de8004810b2b1c0248ad5017215fc3c08f1c804b4b44154401f8ac224d431e401d96ee22fc5ba40118022312400e85630006007c9b480250e56376c69982371bae10d43df402980064da404093d32102030a012c5630a6214b40088383055a4974533401f802203bc86b401d809200a400891b701320ccc19891310b8a167c952801f12c64a04042801d03ba0944187401f809200a40088c49236e02641998ae9254a171403380b30786000c06b8081003e0a04826821115a9007e014801101320cc4012801f018e2bda06bc0fb03e902ce0248029002202641998ae90b8a167c03380b3088e20ba059c0111892099204cc0670ffe00440148c4900ce01242e2859f062e02149b192e705ee1184001809909da1874040900a81330f34045930d02760bb2042c19b0332404a014c0290022019c02491b70132158c0018085009e4b446558493081202cc32d8957036a0a0c15b80f3202902ce94080811595021604c8563000601248db93770052004404281ab25020a04040801f06fa0ab45b940858132158c0424099809246dc0148011254a17149b18b8701ee02cc04c83c3281e0f1c0d440b38092013c826865b0c5206d204cc049236e00449b18b8701ee021692e82ad158d00a66248011802214b4042824102f22b1a008c09900ce021412080290a1a00440248ae9093a2b1c22582ac805302648aa80111306021400180291d0a39fc2178a80805328845b1925d0559004604c806708c20124388801122aa145c0e294470052026438880110a2e07e408e811f038a511c8aa898309f6021406b91728023019c04283c30132143c4c184fb0e2200448f5811d1d9e02cc8328f8713120ab45aa93d280230f0c56380111452088c5ba834116f50046001808100220ab206bcb5519fe0ab2063c251018d026600c808593060e0c042800326da1cac6cf8ddb1b2e330c6eb4085872e019e4c1823880bf01242d78e7d0caa02e452383df01ad00760248b8726ee07341578c9506662ba200cc019009246dc611801d04720066024801d003219a45a99342803301248db805f00ce15848ae915700324cac182823d06662b64a438b528033019c00e8de300924ddc30f85af24ee222405c8b1100322c340af81f1125e065404c401980924ddc8db82791582158400e84cb00320212033c04926ee017c00e869500ce0bc4143800f06920ac4074825101ea222406c936c81eb036c88f40e9801e0d240248b110492036e02c82e480cf012400e869500ce036c074800509960f0c1de85a71ede02e45fb81590efe2aca074c0490cbe29d4995823c81b701249bb8695140e09b41b5904304ea010c8d981a51621019e0249377003a1a5493b80db00ce13a418440678092019c32f8055047a0ce40a740db8d2a00141e182ad118d019e024865f14ea08f406d85c50ac6053a02fc049236e019c2b0805f0c81036e2a2823c80bf036c033856100be01248db801d051e03a40e781c703aa0154a0e8339058e0a1415b83d929223d2437082ad1d260cd489740e980be0a3c02480670ac24a942e28b87049e08f416381c316a5036e02480670ac24a945c3805f14f2036c127823c81b701249618b5280cf017c00e819080bf012400e82f105f6087408582e500aa2ecc193869521aa2e3a00ec18300924ddc250801d036a352a00ec01d069a0ef43ff8226803b128412d87ff08c2012402f80f525a232ac00e82f705ea)) (q (ReplayFast.packedGroup 6 0x2be0098a30813f004c5a3409b80262e2a04cc0131275024e0098938810f094c1584085807219f485540719ce60d1a036c49d1f7101462688028809b02ac067402980060026004802880930edca0240098092002473c8591009a00ac6d28e810a9a29f2026ce790b220cf46d282031d0215346438e7d1aa600e403682150ed201c433486750cde19ec9a193491cf610548c68383072639dc2b787f1105617b43f5871f0072164410180e5087a182402683f706ca2e041b084a900a2021c0b881c080e33a046d28d53007208543b587210a9a39f42c282df1ced01b66a98da51cfa20c401e806d00e2109c1e28e7e80e33694418803d1aa63a040388e850f9a02141c186bd007501c66d28d531d02153404c920880db3694418803d1aa63a042a68e7d0cd24d0c2b283c51cfe144c213805d09ee493c72140099d0215346d280491cfa024c74283b71cfe00246a9806d00e2026433493491aca39ea04cc76b0e423a042c280d11ced01c680e83bb007901b61dd84f4801301240498e85076e39fc1cd8da5190e3a0473e80011ce6498c0158e61070639dc1dd856f00e24ae461e905b02f61da4337867b0b1a163c538871f06c20024036923906c5024e740854d1b4a39f433a83b71cfe1af42128f28810b36948b78d52809301240428da5076e0e5c0078d531cfe1af44bf85250776416c05a4085a2f23a12024d1791d0a02346a991790092024c2388e811b4a39e473b820310c60cf42c8856f0ed220ac3e486051c8618742518997246a02148294093872e02346a988b11b4900a60148e82811b0e5c021834d05ca0a549c8408982d629aa00fc6fb0c9611cc00f834b276a1fe42f6867e810f1bec34e84d70d9221e4439886706be17b43404025820e0092042c3c50079020e2f480c5049e3dbc13a80870262405203dc013047901e6053821e80bf137480f881f10ba1d6440e879f10521bfc18d9165214205440bf869f0f4a02343648605024e08b41fa80ab0de5013e12e8172809717ac07c40498b5e4ab200bc017062900de02c83508053158c00a87ff07020d62012c1e918ed007e37d81b680330e0400ac01f002a006402581a1030601241cb80b9070611842d780030e5637541de824d03a24a8400f80150032012c0d081830092124c027839700060e0c3958dd50792059401b84450379005600c801f00f2012c1c18015078e03540128561249600a2012c0150096007c03c80d5009246dc09c813303aa00945c392a5049e08f47d08b53216d005600f80790266405402491b7003e01e409c8137026607340258025002a324c03d852f0ac61584a49804f249642dc17b822b283608840b0805e80f707540e68049170e3edc2e24079809601ec9f3801f08b61ba4025801900f6324c06a807906d20e4c80a80ed099101ee00c801f00f201248db804b004a020c7bd947308b62d4c37483931906119411084c500f5020e00f8019004a020c0248fa116a6410c32f408380f200641c9801f089e0dc41b48049236e012c11e820100ca0c4412580bd11660c04087840126cd01e60248019003e012c01292a908b2442422e8b530dde013c9f3865f01a608f4189884f2029012e012804900960c2c0ad941d0ac201e4027801880f3012c02480250616056ca0e8561003e098c00c404b804a0124025823d061a488c36f86e1209207dc8db801f23e601e41e083c90146027407594a50486102c0c2845a80f301248db8025009608f482491f3061a488c37081f7003e061403c94a51e7222449584079804a0124025823d061a46dc82484eb23e601240278025003e30ec0648290809701e41e48025003e012c5fc9043009246dc8518c3a8097007c024904300f246dc0128197033a012c123915d0c660a4a025c079077a0f2400f804b03aa04cc04480ae809701e40ce83c3003e012482191b70316030405e80190706020c32c84931d0e012a041c3c3004a47cc14e802880f3094400f8025010600640248085254a4ddc16085c50b3e024c04c91b7208601e41478e750cb23a1a03cc38302d601e4205861d01c2047c5ff80030c361d1c3958d3280f3007c821802527460e0c04d83cd014631344d1828928fe01e204dc2f7004a007c02483c706ae09a4167828928e6081c02f4099822a045c4d140938092007c01280850b8a167c9bb82c12746124c0c1818505ee0c3438d904315d2111c04c826b1342024a04cc0490b5e069c1628e7f1cf2129473d40858ac2007c131856307060094024804f061a410c03c408380922e1c2b1808280f3000c9b68bff0e5623440d34025803e0044024800506d205da00fc025003d019e1838333066218b2012c049236e019c0128049080a01e424d904902e613bc04980d50109024e0c1829704d6262a042c01900f2126c024802500ce41242778c930ffe0e540bb936680f301e434a8019004a101404283c32686039a042c69500ce009404284ef068a01ea042c049061a013a03dc69502ae50ec5924079809200649bb802500ce15848ab863904f24124277807907260ecc0aa407980920e64128826680cf012411e8019009246dc0128067080a0e0c03d86950ffe00a4012804900ce01ec34a8b1f236e008403c824f242a01843ff81f308c210141c1866901fe02c407e83cd02d60b9c5d9819d00d6213c0928a8f14022bb407181470006) (ReplayFast.packedGroup 6 0x2240428a2700222b54039937f091e0072044c7010016082c0f78ba280230214a4b807280172b24042820b03de002c04d8a350e160b5c2768ad5019a2932005c011010a0b5c276863d001501ce0448ad5010a0b5c037820b016e01cc9c28ac880e702f405b8ad7158e022456a820b00de0ca404282ff153201cc1a0843904ae023205ec0b700de082c5138323270902de56b806f0e16082c04290fd016e28a44fb8323145a137c82e815310fa26443db8421095d02de042832901122b543f680a1a20e0c5c96d8d5c811b082c5bb878b15390226563820b06ba27f202fc05f020222aa02fd01f103e1d640f8805f020a403a042cacb011a2a9c10580a115a2022417b9045010902260468aa7010a2b44050806f0416407c41487b910463d1c0448023065241143b292eb15aa06244fe92b50cb60adc0e281d513c625ca050c0a115a10236568808d0143136456b408d841601bc3bf8ad08113022456884db00de1dfc1054089954e09445628ad103ce01bc26d8fc310521ee40b58089220e4112044cac520ba0862042c2511589019e2338a2504b2289a031c1ff28a63ee406b915500ce0f0c1db8063078a1694128846109ce13b4042832d012a0b1c12d82db06b23de45448531190604ba033d15509da139c06b945304a2169403380859626008c5848aaf02be2c2c502812d063e02b40f48153101e40ea03bcf7912ed019e8aa84ed0046139c06b85a500ee455427684e728a616947e68067055901de56789fd159a057456b4069863a194c43f4063a8a6014e1a6915480a335ec2158f0e808f0f2c13f83d2808b001c01c81c90d2a006c0228d330a2a376a022c0071ba600e600d80071ac6006c00380190706011401c8047037e420476c4047a67a42ac9a88a490a461dbc6a28d6b1c4d00e6022801b000e0e0c1c98f131e1e3ba46bb803914b90116023804507260e0c4698c3c808b01146bd4047808a35fc1c1804700a242046b440518706474c0a08d3e808f001c00c85670d2a2b541498e092196019482189970cbe29d4106807a808b006c00383830072011c02281bf26a23512022c42d07060e4c0228f1c808f006c0a180070f9d011604287cd06f1006e6d2801b103600a200dc029000e39f4208842300a200641c1806100361cac6d7401b80520d2400d8dab0e56487c6d3401b8052155c39580410052369c684801b243a01ac0444007800e0e5c01dc38303a5001e1ca83970706375c00180071b9a369432b861b0ade212401d8236806b18dc31a84ab035d00c6069826f017900ae1569288800f00d401583951b9a001c006861b00060e0c0188da50077365c6eb856f10920d3c3de871f1ea21a6402993470876367c14c82bd1e7634cc7e98dd101f64812015cdd3005634cc6eb818f007500ae01a80191bb2374c1c18dd7023202c46d28d9b0b26365c905883b108a16f40158349008a0e6201ac2fb1b2e375c6d280631a664da405b8dd3008e00d43348d331b2e018c1a480071bae00fc6e682ad00d20b1c02a807708624b7c2508dd50c22143c0a240779b4a1cbc15e8a4e80c7018c003403180c2365c6e69369006201dc04e8c9280ef369400d80dd1ba21e246cf4045806e374c6eb8da50cfa023421184111baa487c6e84035806a000c07f9369055a27646e6403b806a000c2158bd7011900d600383c7001a0f146ec81191ba6375421383bb231a37546e78dd307060e4c6e68585106e1c7c61b8dd1006a10ec58c8fe1269100d634c8d96800f00d46eb8ddb008a000c0038dd30cea34cc21683c71bb2153c01d83931b9a161441e884b078a17446ea403b808a000c1e38dd900ee00d46ed8d3300761af458940779bae011400180071ba60e2416f8dcc808b375c1a4804507064b2c023c059287d011601a8d331bb610d46eb823726d21efa01acddb006a0d2402280471ba601dc6eb8675011b044c63340778706036c63a405b8302027412a4047807e011c6e880f127ce45ec0c6818103320954326844912c1011e01b8dcd008a376c30180d5031a060442d82e50706375c11b8d5e808b00d46ed842f2542487c6ea40359bb6000c015800f078e001c1c98def1ba6375c6e686750b0a20f4425851f084a0f146ea400da2f2001e1dd808d000e0eec77f8d7f078a3c641e38f1f1bb6144c7538039008e2ee43b487711ea21f243a4803500d601dc00682e11c7a04ec0c9930100b6091c45b890d030e03ac2034035800e3a1471083c71e3e0eec77f8591078a3c641d183a1094a0f5478581b301423bc472c80531e39001e00383bb0119001e1e280071ec634cc6ea86bd08662c9a003c3bb078a011c1e38b6d006a001c0228d79072e00ea022c6bd008a35c49e28f72808b1af401c804512fd001e5b6808b1afa337477e8f171e3610cc01c886300de1da43b8876f0f921d2442580e300161bf4358800d01ca14942e480070cd612fa072c21700de0e8c1d084a320de224c8aa8afc81c701bc66e851f0c6223e4381866b0a4a180472b84bf0c3a17341ce4035878a0e5c01a4005902a0a5c00240e1847e01ea059c6e115cd004e00980b28107004c041405b8026016a06cc0132939035e00982a081a7004c5a240d180260c0a064c0130fb5031e00981d6818b004c17540c3802629ea060c01314b102fe0098fc4817b004c51f40b9802609d205ac0131435))) (q (q (ReplayFast.packedGroup 6 0xe0c33480490011003e0068061000a00ac007816b05ce0454035802f006329c401e400f80f60b7c00d80070032010408d8201243a4d5400787d30d2a091c146804306cd00ae01d800c801f08045be811b014e00c4137801704c228f4236821e801b00141728059001e0d240254005800a00e400685650726001c0158fb9008e012432e846c80931c4c1a94047800a00ac128805f000e00341c9801b0706011c15e8ee91c323c3c9a38c052571011e70c8f0f114a35da015c00d000a00e42b2801b00f600ac2fb80438726010c00380191dc23f842319307053604ac4a0937f2732462c02481c5038e16b41188163063100ae002800d072601ec11f80071dd238647878d77187e154c6029208801b00ec00240099e1e15d461e4005801a0014015833900aa096c16383490012010c02389ff03fe3f348aa816910b5011e03182d7213201ec968853b049d00ae19c805704b6010c82187d1026a2fa4370906300da2424189805c80431c44031865b00a230540624005801a00847e6807b010a0a5c01582c70006324439582ad2056001402c837f24ee011c8218f6f28d2019a03bc06f160e085c3a18b24804300ac006802111d63ee4186825122aa118424e801f0996139c821803580de008c06882d50b9e028c37e80ad006a01dc3a18a050bae3b5c56e4077814601bc4908af514262eac87c8098806b28240608b2502462b7a010c2f5006600ac12d82c7001a01ec010803524360a2403f809507a61d7ca30911f08aa019e4ff91c280a3018c922865b011e0312015c00d0b4a1c44031825b00f6027402880b9018e4cac0159457290e2f1c042405199fe000c025c2ad0e5500ae03d80c7265644441ee40219922027c014400d802a0084021802b0776003419b804b00ce010c163825b05ea094411a8297015e159414f8ae680970eec1a4800900f63dbc86a804a805701440108251231a007c163829701060c3418380770942435403785cf0342265c3f7802a80a301ec01083490012010c12d82df0672015c88f90350222083c3b8873500960f5c84c9035052e0bdc05a404b80de012c15f817d222900d60018083037a02045ef85a6805701bc060876116410086163825b004200d401f926b287e0bd402c802b00ce4ea405980ae805707cc03790d500561a1a01ac03500420b1c00a83d3079e1284a3080031922014439540b181224b64052c3eb00dd00d614b82f50149008612d82c7016200fc935943f05ea0f5c9618059052e02bc03d8635259e008401a40b18162029205acab100de00b48058ae126260aec7d584d9043e340450180a90126025a058c25b058e005400183d3079e1cac6489461055a0144a4383e10d1a12c424c85a317d62ebc14d40a5802a02940414077860e01da052c00307a60f3c648946901010146028838b1ce1027e0fd806e813302b42e7831f0dfa0bf406787390e761e143cf848b07ea217412281291f3a089203ac251003d017e00f805f00de07f45078a150efe1364504405f803e1c640318fb9054a418c2478a09063e01bc50a8a0d1426008c50587031665007e02f807b0112007a02fc07b003e004455c8abf00f62acc03a92c3004601bc0d6809313f5007e4fd8abf003e017c55c80cd00e9017e0118aab003e01bc55c82fd11da23a402f81ac803f01bc0318abd003e02649f48aae813306b443590431551007e5598481156a007c1528ab6809b013406781b9028d01360818109019e032c02680a48127136c4514075835a2af403d800b012627ec03a81f1017501d6037928d103a121c18686ff013201d435f80b1274215042f6867109162aaa03ad28d1046214440f885d0dfe17c42f986770daa01d43624099861a07c4058854115561a7c9a68ab28127008c03d800b016e2af404989fb11da23a455582fd00bd024e0498099016a027c2438650816f0c1c2a080b6816302c44fd40cda092002a064c1f103da07f205ec30d001502de4fd8abd01630434554402d80de0ae4a548ccf260a076c0168afe8027314400940af80e64de4042401f8c4e007a052c0a90e45017e0a886fd09ba017a051c1e303c207f2050ccbd28ce508a04ed3090041026e29e80872616009a047c08500e62064258408d8616002a044c8eb00150216147800a805f028c04e802e81070a4c00540778e264b4403b405b801603540fb811500b5019e008806702b6077c36f82f30162019c128815b03be1b7c1798f5b2586486c039406781aa002c0338073054e18dc0ec943f119a0292033cfcd0116019c355926b0106150412d801b00de055c0488d0125b1020e31e8073852e002a033c2a703b100762a0800a80230c1c005c00b158a02144a1808500162b14031863d06d9002e194800b00220284005811c802328d40578073010a004456a84950e22002c10581ef13ee0c8c82e87b70eba1eb49cc83f1099628a451688571f5e1a7443e8d8121de16cc0474011946a19a4042863d0016082c4fb832314524bc426f887d1e32139c516400b80e60e0c1058329010a002c1ea8259292e2b54008801d25e228a4515806710da2884041807a803b0214039800b292e47d400880c915aa18f412c820b003a14645bd401d83de0cbc3d9874f24f1004604280730016525c56a8259146a2e1445f8b828017021410581ef0016004404d8b790e164e1c27680cc8023) (ReplayFast.packedGroup 5 0x4070808500b603ec0799473128200aa006c09d0fa23d541ec80c100ce01f4090917d000b2424004400380de000c57c815f140a07ac002928916221d943d9874f24f22c248218add08fa28ca002c003140a2be40f5806f0e16096c070809d000a16945848b0708d23e9471787d100820082002c0051c5e005a002cb0d15f22c4c8398023255e02cc2358aeb21c1000e006806f0afe000c0f280c316062d04009800513fd004e00c846103b50016001904314a21274015400380060b9402c82050559000e070809d04b60b1c00f80210b4a02bc0178013013246340028002803f007c00c84610059007e0f980e1013a01bc12d801f156200a40b5803f05762b84962821f1046029c05480ab1e8e0154065808b206a025c3988f51249a011c06c868b182a023a01fc0e1013a1f447aa83d9018200fc10d917c805301bc011802905762b8498990731406024c57e402981c23d54060805704360be4004401f81c20274037825b058e1a54039808308c20bdc00f808d1c160a1415d8ae10a7e1c2483e8fab0476025457d401f80de038405b807b00aa0aec03c8ae0803301145368028801f001c00c400b8016003c00f40c1a116007a04ec01f013a002a02fc23f00bd028611f80a0817706ec00540b9a926002a05bc53b0015001600292de816b08fc19f40b38292002a057c3ef0015027e173800a813700144bc4027804e007a04cc00528ed0256995801e810f0bbc00f40818466007a03fc0051bb901ee796800a80db00141ad406b8016001469d4067a8ae002a02ec26f0015016e46f801e80af09b40054055849e007a028c2730015012e31a800a808f00146cc4045800a36b2021c0051bc900f60028d36807700146994039800a3682019c0051bcd00c60028d388003002c000807b000e1a54144800f0706006c1468030801f001400386950086374a000c06500f6006c000800f050e0a342b3809b13fd003e002800f00ca001c00d8045051227fc14c904304de021c15882b3116608bc11981c50dc21bbc1279227150a0c4c019846d06b605ac6d08d371bba1d12007c065003600e4143828d0ace27fc04382cb001e0ec41e7403980ca001c00d8045051227fc043822f26fe0c4a000c005000e006c1a48dd31bae0004699867d0286284a018c0051ba634cc6cf87bb000500be0028da4805700146e94017956200b2006c0051bad00266da800580160014020800d000e006c0048fb926fe01ec015811b26aa09bc4ff869703760a344428318801f001c9bf80d48013003400d8007000a0104007825100b600ac16f8009002e405408d806b02d600c200bc01f04de005c23680b08013)) (q (ReplayFast.packedGroup 4 0x543348695019a3e8402780490046041c73e803d0066467c00b4003800201d403785cf000608240af800903ca032424140098002000c0af820900ea01bc2e78005063e1a547f08ee10e260334027861f0dee084c01184770c8a19644c382d90362179400880a10295000e000807500062ac4052806f161a283c21f8b388007000400280751fc23b8438986f70cb2000406680230342013ca3e80ad00de000c4978a0f17420092002c001000a002403a400b800201bc2e7831f04122cec59c92d9015a19c400e83e715e100260378461250e001c0588091008a02b410f80bf16190016000871308c201d400380b5000a00dc03882ac800b00040668023009e068400281070075001603781fd0efe283a001cab10b4a037a000c003003600144ff8003001e0004002800b00120174003806526fe046a004c0672086006c003806500c20214004890903f250d41748f5d00da26d2005c0050006006c4ff8003000a410c003846d00550016001800f0002001c032806101c21a547f0800b01761c440409015001a048404f808700090036042800900a2418c484400b81c2000c03280070036003c0008695001a012c05c809d0cd201841c180130016372400b865911322ef4013809e802f0484860894100fe010c02394370071004e0258fe1001e) (q (ReplayFast.packedGroup 3 0x18c00281e503fa0af481081ca800b000401180a300de173c2308063015a0014821807709be00d4273809b0062175c2bf8b28800b0004031849c8007000400280750006017c004820900160794243802a8017000403782090e12017c2e78695019a51f47d0804f0092187c1098023039604fc083806900d6052c17b80a105a500260048689000201bc00583eb00e9002e00486890002002403a800300be001473e800125b20074578806f16721c0c488891503d201d42e780430ce2002c0b58b3b09161d3439c804d1641002e0008023167219dc96c801d00de1c0c79e800b027a01aa004c00100ea000c02f8383000a) (ReplayFast.packedGroup 1 0x40018fb9000e000400180750012002c002802e8017014c0004009800201bc03182131682285421f8b12800b00040018fcd05ea02f403a80890002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30634 : (runProg 6 (evenMask 217) (s30634,get4 s30634 0) p30634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h40 h68 h76 h82 h84 h86 h88 h92 h102 h104 h106 h116 h126
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30634 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z810 u76 76),(R (R (R Z4940 u22 22) u76 76) u86 86),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2122,(R Z5871 u126 126),Z2122,Z2122⟩,⟨(R u49 Z2917 49),(R Z7348 u83 83),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1285,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1285,Z1285⟩,⟨Z2258,(R Z6454 u92 92),Z2258,Z2258⟩,⟨Z3093,(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),Z3093,Z3093⟩⟩,⟨⟨Z460,(R (R Z4274 u22 22) u86 86),Z460,Z460⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5370 u22 22) u86 86),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2454,Z6712,Z2454,Z2454⟩,⟨(R u63 Z3268 63),Z7807,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z702,(R Z4646 u126 126),Z702,Z702⟩,⟨Z1817,(R (R Z5569 u26 26) u106 106),Z1817,Z1817⟩,⟨(R Z2669 u20 20),Z7158,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R (R Z4966 u26 26) u76 76),Z1023,Z1023⟩,⟨Z2146,Z6098,Z2146,Z2146⟩,⟨Z2966,(R (R (R Z7382 u40 40) u83 83) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u102 Z288 102),(R Z4024 u106 106),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1351,(R Z5112 u26 26),Z1351,Z1351⟩,⟨(R (R Z2294 u76 76) u106 106),Z6534,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u63 Z3140 63),(R (R Z7714 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4307 u22 22) u86 86),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5399 u22 22) u86 86) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2514 49),(R (R Z7009 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3320,Z7833,Z3320,Z3320⟩⟩,⟨⟨Z718,Z4712,Z718,Z718⟩,⟨(R Z1894 u38 38),Z5639,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2733 113),(R Z7222 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3810,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1142,(R Z4989 u76 76),Z1142,Z1142⟩,⟨Z2212,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2212,Z2212⟩,⟨(R (R Z3016 u106 106) u126 126),Z7485,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4108 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R (R Z5327 u22 22) u26 26) u86 86),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2342,(R (R Z6603 u40 40) u104 104),Z2342,Z2342⟩,⟨Z3196,(R (R Z7741 u40 40) u104 104),Z3196,Z3196⟩⟩,⟨⟨Z577,(R Z4372 u26 26),Z577,Z577⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5417 u22 22) u86 86) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2535 113),(R (R (R Z7061 u40 40) u83 83) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3397⟩,⟨⟨(R u15 Z741 15),(R (R Z4786 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1960 102),Z5750,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2782 102),(R Z7251 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3635⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3849,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5040 u76 76) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2242,Z6315,Z2242,Z2242⟩,⟨(R u127 Z3061 127),(R (R (R Z7636 u40 40) u92 92) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,Z4174,Z406,Z406⟩,⟨Z1481,(R (R Z5348 u22 22) u86 86),Z1481,Z1481⟩,⟨(R Z2369 u38 38),(R (R Z6647 u40 40) u104 104),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3249 127),(R Z7766 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4484,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1787,(R (R Z5531 u26 26) u126 126),Z1787,Z1787⟩,⟨(R u113 Z2572 113),(R (R Z7130 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3460⟩,⟨⟨(R u15 Z759 15),(R Z4831 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2015,(R Z5819 u106 106),Z2015,Z2015⟩,⟨(R u127 Z2846 127),(R (R Z7280 u82 82) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2133 u106 106),Z6042,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2929 49),(R Z7356 u83 83),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z244,Z3885,Z244,Z244⟩,⟨Z1321,(R (R Z5085 u22 22) u86 86),Z1321,Z1321⟩,⟨Z2262,(R (R (R Z6466 u40 40) u92 92) u104 104),Z2262,Z2262⟩,⟨Z3097,(R Z7674 u92 92),Z3097,Z3097⟩⟩,⟨⟨Z474,(R (R (R Z4288 u22 22) u86 86) u106 106),Z474,Z474⟩,⟨Z1529,(R (R Z5376 u22 22) u86 86),Z1529,Z1529⟩,⟨(R Z2478 u40 40),(R (R Z6905 u82 82) u92 92),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3272 63),(R (R Z7821 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z706,(R Z4660 u106 106),Z706,Z706⟩,⟨Z1826,(R (R Z5580 u26 26) u126 126),Z1826,Z1826⟩,⟨(R Z2673 u20 20),Z7163,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3764,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1045 u22 22),(R (R (R Z4972 u26 26) u76 76) u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2150,Z6126,Z2150,Z2150⟩,⟨Z2979,(R (R Z7416 u40 40) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u15 Z302 15),(R Z4048 u126 126),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1361,(R (R Z5314 u22 22) u86 86),Z1361,Z1361⟩,⟨Z2313,(R (R Z6543 u40 40) u104 104),Z2313,Z2313⟩,⟨(R u127 Z3165 127),Z7718,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4316 u26 26),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1606,(R (R Z5404 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u49 Z2521 49),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3325,(R Z7841 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z722,(R Z4733 u76 76),Z722,Z722⟩,⟨(R u102 Z1900 102),(R Z5691 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2744 113),(R (R Z7233 u82 82) u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3817,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1159 88),(R Z5008 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2219,(R Z6228 u82 82),Z2219,Z2219⟩,⟨(R u63 Z3023 63),(R (R Z7590 u40 40) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z353,(R (R Z4128 u22 22) u86 86),Z353,Z353⟩,⟨Z1447,(R (R (R Z5332 u22 22) u26 26) u86 86),Z1447,Z1447⟩,⟨Z2347,(R (R Z6632 u40 40) u104 104),Z2347,Z2347⟩,⟨Z3200,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3200,Z3200⟩⟩,⟨⟨Z588,(R Z4408 u26 26),Z588,Z588⟩,⟨Z1712,(R Z5453 u126 126),Z1712,Z1712⟩,⟨(R u113 Z2540 113),(R (R Z7075 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3418⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1970 102),(R Z5769 u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2808 63),(R Z7255 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3642⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),Z3861,(R (R u68 Z189 68) u76 76),(R (R u68 Z189 68) u76 76)⟩,⟨(R Z1259 u26 26),(R (R Z5046 u76 76) u126 126),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2246,Z6326,Z2246,Z2246⟩,⟨Z3071,(R (R Z7640 u92 92) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4253 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1492,(R (R Z5352 u22 22) u86 86),Z1492,Z1492⟩,⟨Z2378,(R (R Z6652 u40 40) u104 104),Z2378,Z2378⟩,⟨(R u127 Z3253 127),(R (R Z7777 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z669,(R Z4512 u126 126),Z669,Z669⟩,⟨Z1796,(R Z5537 u26 26),Z1796,Z1796⟩,⟨Z2594,(R Z7134 u116 116),Z2594,Z2594⟩,Z3488⟩,⟨⟨(R u15 Z763 15),Z4857,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2027 u104 104),(R Z5838 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2852 127),(R Z7286 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3742,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z4949 u22 22) u76 76) u86 86),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2138,Z6066,Z2138,Z2138⟩,⟨(R u113 Z2946 113),(R Z7365 u83 83),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z3988 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5101 u126 126),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2274,(R Z6486 u92 92),Z2274,Z2274⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z7690 u40 40) u104 104),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4297 u22 22) u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1549 u126 126),(R (R Z5380 u22 22) u86 86),(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R Z2501 u104 104),(R (R (R Z6925 u40 40) u83 83) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3296 127),(R (R Z7825 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z710,(R Z4668 u106 106),Z710,Z710⟩,⟨Z1846,(R Z5601 u106 106),Z1846,Z1846⟩,⟨(R u49 Z2706 49),Z7169,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3561⟩⟩,⟨⟨⟨Z35,Z3771,Z35,Z35⟩,⟨Z1064,(R (R Z4976 u26 26) u76 76),Z1064,Z1064⟩,⟨Z2154,(R (R Z6143 u40 40) u104 104),Z2154,Z2154⟩,⟨(R Z2990 u26 26),(R (R Z7461 u40 40) u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z4060 u22 22) u76 76) u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5319 u22 22) u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2319,Z6554,Z2319,Z2319⟩,⟨Z3183,(R Z7724 u116 116),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z550 79),(R Z4344 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u88 Z1646 88),(R (R Z5409 u22 22) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2527 113),(R Z7043 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3372⟩,⟨⟨(R u15 Z730 15),(R Z4740 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1907 102),(R Z5725 u106 106),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2755,(R (R Z7237 u82 82) u92 92),Z2755,Z2755⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5015 u76 76),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2230,(R (R (R Z6266 u40 40) u83 83) u104 104),Z2230,Z2230⟩,⟨(R u63 Z3036 63),(R (R Z7613 u40 40) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z4144,(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1457,(R (R (R Z5336 u22 22) u26 26) u86 86),Z1457,Z1457⟩,⟨Z2352,(R (R Z6639 u40 40) u104 104),Z2352,Z2352⟩,⟨(R u63 Z3235 63),Z7755,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4440,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1736,(R Z5509 u26 26),Z1736,Z1736⟩,⟨(R u49 Z2544 49),(R Z7108 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3436⟩,⟨⟨(R u79 Z749 79),(R (R Z4796 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5775,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u63 Z2820 63),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3868,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1265,(R Z5054 u76 76),Z1265,Z1265⟩,⟨Z2250,(R (R Z6422 u40 40) u104 104),Z2250,Z2250⟩,⟨Z3080,(R Z7647 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4258 u22 22) u26 26) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1496,(R (R Z5359 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6670,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),(R (R Z7781 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z683,(R Z4564 u106 106),Z683,Z683⟩,⟨Z1800,(R (R Z5541 u26 26) u126 126),Z1800,Z1800⟩,⟨(R u49 Z2598 49),(R (R Z7145 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3495⟩,⟨⟨(R u15 Z767 15),(R Z4887 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2084,(R Z5843 u106 106),Z2084,Z2084⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7291 u82 82) u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3749,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,(R Z4955 u76 76),Z937,Z937⟩,⟨Z2142,(R (R Z6076 u40 40) u104 104),Z2142,Z2142⟩,⟨(R u113 Z2955 113),(R (R (R Z7378 u40 40) u83 83) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4004,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1341,(R Z5107 u26 26),Z1341,Z1341⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6506 u40 40) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7702 u116 116),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4302 u22 22) u86 86),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5395 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2505 u104 104),(R (R Z6985 u40 40) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3300 127),(R (R Z7829 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z714,(R Z4692 u126 126),Z714,Z714⟩,⟨(R (R Z1865 u104 104) u116 116),Z5615,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2719 49),(R (R Z7183 u82 82) u83 83),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1072 u86 86),(R Z4983 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2159,Z6154,Z2159,Z2159⟩,⟨(R (R Z3012 u106 106) u126 126),(R (R (R Z7471 u40 40) u104 104) u116 116),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4092 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1400,(R (R Z5323 u22 22) u86 86),Z1400,Z1400⟩,⟨Z2329,(R (R Z6575 u40 40) u104 104),Z2329,Z2329⟩,⟨Z3190,(R Z7730 u116 116),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z557 79),Z4357,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5413 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2531 113),(R Z7049 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3392⟩,⟨⟨(R u15 Z735 15),(R (R Z4752 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1956 102),(R Z5734 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7244 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3842,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u88 Z1217 88),(R Z5034 u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2237,(R Z6280 u83 83),Z2237,Z2237⟩,⟨(R u127 Z3050 127),(R (R Z7617 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u68 Z390 68),(R Z4164 u106 106),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1471,(R (R Z5340 u22 22) u86 86),Z1471,Z1471⟩,⟨Z2360,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2360,Z2360⟩,⟨(R u63 Z3244 63),(R Z7760 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4456,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1762 u106 106),(R Z5515 u26 26),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2548 49),(R Z7114 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3452⟩,⟨⟨(R u79 Z753 79),(R Z4815 u26 26),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1993,Z5784,Z1993,Z1993⟩,⟨(R u127 Z2834 127),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3876,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1277,(R (R Z5076 u22 22) u86 86),Z1277,Z1277⟩,⟨Z2254,Z6428,Z2254,Z2254⟩,⟨Z3087,(R (R (R Z7660 u40 40) u92 92) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4266 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1503,(R (R Z5363 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6688,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3264,(R (R Z7799 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z690,Z4630,Z690,Z690⟩,⟨Z1812,(R (R Z5565 u26 26) u126 126),Z1812,Z1812⟩,⟨(R u113 Z2634 113),(R (R Z7154 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3505⟩,⟨⟨(R u79 Z788 79),(R Z4910 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2107,(R (R Z5849 u106 106) u126 126),Z2107,Z2107⟩,⟨(R u88 Z2889 88),(R (R Z7332 u83 83) u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3724,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2128,(R Z5872 u126 126),Z2128,Z2128⟩,⟨(R u49 Z2920 49),(R Z7349 u83 83),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3882,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1286,(R (R Z5082 u22 22) u86 86),Z1286,Z1286⟩,⟨Z2259,(R Z6462 u92 92),Z2259,Z2259⟩,⟨Z3094,(R (R (R Z7671 u40 40) u92 92) u104 104),Z3094,Z3094⟩⟩,⟨⟨Z463,(R (R Z4276 u22 22) u86 86),Z463,Z463⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5371 u22 22) u86 86),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2475 u40 40),(R Z6884 u82 82),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3269 63),(R (R Z7818 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z703,(R Z4648 u126 126),Z703,Z703⟩,⟨Z1818,(R (R (R Z5571 u26 26) u106 106) u126 126),Z1818,Z1818⟩,⟨(R Z2670 u20 20),Z7159,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3761,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1037,(R (R Z4968 u26 26) u76 76),Z1037,Z1037⟩,⟨Z2147,Z6110,Z2147,Z2147⟩,⟨Z2971,(R Z7387 u83 83),Z2971,Z2971⟩⟩,⟨⟨(R u102 Z291 102),Z4032,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1355,(R (R Z5114 u26 26) u126 126),Z1355,Z1355⟩,⟨Z2295,Z6540,Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R (R (R Z7715 u40 40) u104 104) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4308 u22 22) u86 86),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2515 49),(R (R Z7016 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3321,Z7836,Z3321,Z3321⟩⟩,⟨⟨Z719,Z4716,Z719,Z719⟩,⟨(R Z1896 u38 38),Z5648,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2738 113),(R (R Z7227 u82 82) u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3811,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1153 u24 24),(R Z5002 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2214,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2214,Z2214⟩,⟨(R (R Z3017 u106 106) u126 126),(R (R (R Z7571 u40 40) u92 92) u104 104),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4116 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R (R Z5328 u22 22) u26 26) u86 86),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2343,(R (R Z6604 u40 40) u104 104),Z2343,Z2343⟩,⟨Z3197,(R (R Z7748 u40 40) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z581,(R Z4392 u26 26),Z581,Z581⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5432,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2536 113),(R Z7062 u83 83),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3399⟩,⟨⟨(R u79 Z742 79),(R (R Z4787 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1967 102),(R Z5752 u126 126),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2791 102),(R Z7252 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3637⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z3854,(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨Z1235,(R (R (R Z5041 u76 76) u106 106) u126 126),Z1235,Z1235⟩,⟨Z2243,(R (R Z6322 u40 40) u104 104),Z2243,Z2243⟩,⟨(R u127 Z3062 127),(R Z7637 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4176,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1482,(R (R Z5349 u22 22) u86 86),Z1482,Z1482⟩,⟨(R Z2370 u38 38),(R (R Z6648 u40 40) u104 104),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3250 127),(R Z7767 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4488 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1788,(R Z5532 u26 26),Z1788,Z1788⟩,⟨(R u113 Z2573 113),Z7131,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3464⟩,⟨⟨(R u15 Z760 15),Z4836,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2016,(R Z5821 u106 106),Z2016,Z2016⟩,⟨(R u127 Z2847 127),(R Z7282 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2134 u106 106),Z6050,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2932 49),(R Z7357 u83 83),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z247,(R Z3946 u106 106),Z247,Z247⟩,⟨Z1324,(R (R Z5086 u22 22) u86 86),Z1324,Z1324⟩,⟨Z2263,(R (R (R Z6467 u40 40) u92 92) u104 104),Z2263,Z2263⟩,⟨Z3100,(R Z7677 u92 92),Z3100,Z3100⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4292 u22 22) u86 86),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1532,(R (R Z5377 u22 22) u86 86),Z1532,Z1532⟩,⟨(R Z2479 u40 40),(R Z6907 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3273 63),(R (R Z7822 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z707,(R Z4664 u106 106),Z707,Z707⟩,⟨Z1832,(R (R Z5585 u26 26) u126 126),Z1832,Z1832⟩,⟨Z2700,(R Z7164 u116 116),Z2700,Z2700⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3765,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1046 u22 22),(R (R Z4973 u26 26) u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2151,Z6130,Z2151,Z2151⟩,⟨(R Z2987 u26 26),(R (R (R Z7427 u40 40) u92 92) u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4052 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1364,(R (R Z5315 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2315,(R (R Z6544 u40 40) u104 104),Z2315,Z2315⟩,⟨(R u127 Z3166 127),Z7719,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4320,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1629,(R (R Z5405 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u49 Z2524 49),(R (R Z7020 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,Z7845,Z3326,Z3326⟩⟩,⟨⟨Z723,(R (R (R Z4735 u22 22) u76 76) u86 86),Z723,Z723⟩,⟨(R u102 Z1901 102),Z5700,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2745 113),(R (R Z7234 u82 82) u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3604⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨(R u88 Z1165 88),(R Z5009 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2223,(R (R Z6248 u83 83) u92 92),Z2223,Z2223⟩,⟨(R u63 Z3024 63),(R (R Z7598 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),(R Z4136 u26 26),(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1452,(R (R (R (R Z5333 u22 22) u26 26) u86 86) u106 106),Z1452,Z1452⟩,⟨Z2348,(R (R Z6634 u40 40) u104 104),Z2348,Z2348⟩,⟨Z3201,(R (R Z7752 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R Z589 u4 4),(R (R Z4420 u26 26) u126 126),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R Z1733 u38 38),Z5462,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2541,Z7097,Z2541,Z2541⟩,Z3420⟩,⟨⟨(R u79 Z746 79),(R (R Z4793 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5770 u106 106),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u63 Z2811 63),(R Z7256 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3644⟩⟩,⟨⟨⟨Z194,Z3863,Z194,Z194⟩,⟨(R Z1260 u26 26),(R Z5047 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2247,Z6346,Z2247,Z2247⟩,⟨Z3073,(R Z7642 u92 92),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4254 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1493,(R (R Z5353 u22 22) u86 86),Z1493,Z1493⟩,⟨(R u102 Z2383 102),Z6656,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3254 127),(R (R Z7778 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z671,(R Z4525 u106 106),Z671,Z671⟩,⟨Z1797,(R Z5538 u26 26),Z1797,Z1797⟩,⟨(R u49 Z2595 49),Z7136,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3489⟩,⟨⟨(R u15 Z764 15),Z4878,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2028 u104 104),(R Z5839 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2859,(R (R Z7287 u82 82) u116 116),Z2859,Z2859⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3745,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R (R Z4950 u22 22) u76 76) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2139,Z6070,Z2139,Z2139⟩,⟨(R u113 Z2947 113),(R Z7369 u83 83),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3992,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5102 u26 26),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2276,(R Z6488 u92 92),Z2276,Z2276⟩,⟨(R Z3120 u92 92),Z7692,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4298 u22 22) u86 86),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R Z1550 u86 86) u126 126),(R (R (R Z5381 u22 22) u86 86) u126 126),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R Z2502 u104 104),(R (R Z6939 u40 40) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3297 127),(R (R Z7826 u40 40) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z711,(R (R Z4672 u106 106) u126 126),Z711,Z711⟩,⟨(R u68 Z1848 68),Z5604,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u49 Z2707 49),(R Z7171 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1065,(R (R Z4977 u26 26) u76 76),Z1065,Z1065⟩,⟨Z2155,(R (R Z6144 u40 40) u104 104),Z2155,Z2155⟩,⟨(R Z2991 u26 26),(R (R Z7468 u40 40) u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4072 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R (R Z5320 u22 22) u86 86) u106 106),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2326,(R Z6558 u116 116),Z2326,Z2326⟩,⟨Z3184,Z7726,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z551 79),Z4348,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u88 Z1647 88),(R (R Z5410 u22 22) u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2528 113),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3375⟩,⟨⟨(R u15 Z731 15),(R (R Z4744 u76 76) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1913,Z5730,Z1913,Z1913⟩,⟨Z2764,(R Z7239 u82 82),Z2764,Z2764⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5017 u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2231,(R (R (R Z6268 u40 40) u83 83) u104 104),Z2231,Z2231⟩,⟨(R u63 Z3037 63),(R (R Z7614 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u68 Z380 68),Z4146,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1464,(R (R (R Z5337 u22 22) u26 26) u86 86),Z1464,Z1464⟩,⟨Z2354,(R (R Z6640 u40 40) u104 104),Z2354,Z2354⟩,⟨(R u63 Z3237 63),(R Z7756 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4444 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1737 u38 38),(R Z5510 u26 26),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2545 49),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3437⟩,⟨⟨(R u79 Z750 79),(R (R Z4797 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5777,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u63 Z2823 63),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3873,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1267,(R (R Z5073 u22 22) u86 86),Z1267,Z1267⟩,⟨Z2251,(R (R Z6423 u40 40) u104 104),Z2251,Z2251⟩,⟨Z3084,(R Z7648 u92 92),Z3084,Z3084⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4260 u22 22) u26 26) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1497,(R (R Z5360 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6672,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),Z7786,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z685,Z4568,Z685,Z685⟩,⟨Z1801,(R (R Z5544 u26 26) u106 106),Z1801,Z1801⟩,⟨(R u49 Z2609 49),Z7147,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3496⟩,⟨⟨(R u15 Z768 15),(R Z4903 u126 126),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2089,(R Z5844 u106 106),Z2089,Z2089⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7292 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z939 u20 20),(R Z4963 u76 76),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2143,Z6078,Z2143,Z2143⟩,⟨(R u113 Z2956 113),(R (R (R Z7379 u40 40) u83 83) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z275,Z4006,Z275,Z275⟩,⟨Z1343,(R (R Z5108 u26 26) u106 106),Z1343,Z1343⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z6507 u40 40) u104 104),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3124,(R (R Z7705 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4303 u22 22) u86 86),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5396 u22 22) u86 86) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),Z6987,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3316 u126 126),(R (R (R Z7830 u40 40) u104 104) u116 116),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨Z715,Z4694,Z715,Z715⟩,⟨Z1871,Z5630,Z1871,Z1871⟩,⟨(R u113 Z2727 113),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3795,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1074 u86 86),(R (R Z4984 u76 76) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2189,(R Z6158 u116 116),Z2189,Z2189⟩,⟨(R Z3013 u126 126),(R (R Z7472 u40 40) u104 104),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4096 u76 76) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1401,(R (R Z5324 u22 22) u86 86),Z1401,Z1401⟩,⟨Z2331,(R (R Z6576 u40 40) u104 104),Z2331,Z2331⟩,⟨Z3192,(R Z7731 u116 116),Z3192,Z3192⟩⟩,⟨⟨(R Z562 u76 76),Z4359,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5414 u22 22) u86 86) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2532 113),(R (R Z7050 u82 82) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3393⟩,⟨⟨(R u15 Z736 15),Z4757,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u102 Z1957 102),(R Z5736 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7245 u82 82) u116 116),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3843,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5036 u76 76) u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2238,(R Z6288 u83 83),Z2238,Z2238⟩,⟨(R u127 Z3051 127),Z7622,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),Z4168,(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1478,(R (R Z5341 u22 22) u86 86),Z1478,Z1478⟩,⟨Z2361,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2361,Z2361⟩,⟨(R u63 Z3245 63),Z7762,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4460,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1765,(R Z5517 u26 26),Z1765,Z1765⟩,⟨(R u49 Z2549 49),(R Z7117 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3455⟩,⟨⟨(R u79 Z754 79),(R (R Z4819 u26 26) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1999 u40 40),(R Z5785 u126 126),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2837 127),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3878,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1280,(R (R Z5077 u22 22) u86 86),Z1280,Z1280⟩,⟨Z2255,Z6434,Z2255,Z2255⟩,⟨Z3088,(R (R (R Z7667 u40 40) u92 92) u104 104),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4268 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1504,(R (R Z5365 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6690 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z691,Z4632,Z691,Z691⟩,⟨Z1813,(R (R Z5566 u26 26) u106 106),Z1813,Z1813⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R (R Z7155 u40 40) u104 104) u116 116),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3506⟩,⟨⟨(R u79 Z792 79),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2108,(R (R Z5852 u106 106) u126 126),Z2108,Z2108⟩,⟨(R u88 Z2900 88),(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3726,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4942 u22 22) u76 76) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2130 u106 106),Z6030,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2921 49),(R (R Z7350 u83 83) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3883,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1287,(R (R Z5083 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2260,(R Z6464 u92 92),Z2260,Z2260⟩,⟨Z3095,(R (R (R Z7672 u40 40) u92 92) u104 104),Z3095,Z3095⟩⟩,⟨⟨Z470,(R (R Z4282 u22 22) u86 86),Z470,Z470⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R (R Z5372 u22 22) u86 86) u126 126),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2476 u40 40),Z6891,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3270 63),(R (R Z7819 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z704,(R Z4652 u106 106),Z704,Z704⟩,⟨Z1820,(R (R Z5576 u26 26) u126 126),Z1820,Z1820⟩,⟨(R Z2671 u20 20),(R Z7160 u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1038,(R (R Z4969 u26 26) u76 76),Z1038,Z1038⟩,⟨Z2148,Z6118,Z2148,Z2148⟩,⟨Z2976,(R (R Z7389 u83 83) u116 116),Z2976,Z2976⟩⟩,⟨⟨(R Z294 u86 86),Z4034,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1356,(R Z5176 u106 106),Z1356,Z1356⟩,⟨Z2300,(R (R Z6541 u40 40) u104 104),Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R (R Z7716 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z512,(R (R (R Z4310 u22 22) u86 86) u126 126),Z512,Z512⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2518 49),(R (R Z7017 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3323,(R Z7837 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z720,(R Z4720 u126 126),Z720,Z720⟩,⟨Z1897,Z5650,Z1897,Z1897⟩,⟨(R u113 Z2739 113),(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1154 u24 24),(R Z5004 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2217,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2217,Z2217⟩,⟨Z3018,Z7584,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4120 u76 76) u126 126),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R (R Z5329 u22 22) u26 26) u86 86),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2344,(R (R Z6630 u40 40) u104 104),Z2344,Z2344⟩,⟨Z3198,(R (R Z7749 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R Z586 u4 4),(R Z4400 u26 26),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5441,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),(R Z7063 u83 83),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3412⟩,⟨⟨(R u79 Z743 79),(R (R Z4788 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1968 102),(R Z5767 u126 126),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z7253 u82 82),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,Z3639⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3858,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨(R Z1256 u26 26),(R Z5043 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2244,(R (R Z6323 u40 40) u104 104),Z2244,Z2244⟩,⟨(R u127 Z3063 127),(R Z7638 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4186 u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1483,(R (R Z5350 u22 22) u86 86),Z1483,Z1483⟩,⟨(R Z2372 u38 38),(R (R Z6650 u40 40) u104 104),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3251 127),(R (R Z7769 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4500,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1789,(R (R Z5535 u26 26) u106 106),Z1789,Z1789⟩,⟨(R u113 Z2575 113),Z7132,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3465⟩,⟨⟨(R u15 Z761 15),(R Z4852 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2024 u104 104),Z5829,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z7284 u82 82) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2135,(R Z6054 u92 92),Z2135,Z2135⟩,⟨(R u113 Z2940 113),(R Z7361 u83 83),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z249,Z3980,Z249,Z249⟩,⟨Z1333,(R (R (R Z5087 u22 22) u86 86) u126 126),Z1333,Z1333⟩,⟨Z2264,(R Z6470 u92 92),Z2264,Z2264⟩,⟨Z3109,(R Z7681 u92 92),Z3109,Z3109⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4294 u22 22) u86 86),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1538,(R (R Z5378 u22 22) u86 86),Z1538,Z1538⟩,⟨Z2492,(R (R (R Z6910 u40 40) u82 82) u104 104),Z2492,Z2492⟩,⟨(R u63 Z3274 63),(R (R Z7823 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z708,(R Z4665 u106 106),Z708,Z708⟩,⟨(R (R Z1840 u4 4) u40 40),Z5598,(R (R Z1840 u4 4) u40 40),(R (R Z1840 u4 4) u40 40)⟩,⟨(R u49 Z2701 49),Z7166,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3767,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1048 u22 22),(R (R Z4974 u26 26) u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2152,Z6134,Z2152,Z2152⟩,⟨(R Z2988 u26 26),(R (R Z7446 u40 40) u104 104),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1366,(R (R Z5316 u22 22) u86 86),Z1366,Z1366⟩,⟨Z2316,Z6546,Z2316,Z2316⟩,⟨(R Z3175 u126 126),Z7722,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z519 15),Z4332,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1630 u24 24),(R (R Z5406 u22 22) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2525 113),(R (R Z7021 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,(R Z7847 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4737 u26 26) u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1905 102),(R Z5710 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2750,(R (R (R Z7235 u82 82) u92 92) u116 116),Z2750,Z2750⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3826,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1171,(R Z5010 u76 76),Z1171,Z1171⟩,⟨Z2224,(R Z6256 u83 83),Z2224,Z2224⟩,⟨(R u63 Z3025 63),(R (R Z7605 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4140,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1455,(R (R (R Z5334 u22 22) u26 26) u86 86),Z1455,Z1455⟩,⟨Z2349,(R (R Z6635 u40 40) u104 104),Z2349,Z2349⟩,⟨(R u63 Z3233 63),(R (R Z7753 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z590 u4 4),Z4428,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R Z1734 u38 38),(R Z5487 u126 126),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2542 49),Z7101,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3432⟩,⟨⟨(R u79 Z747 79),(R (R Z4794 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5772 u106 106),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u63 Z2814 63),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3864,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1262,(R Z5052 u76 76),Z1262,Z1262⟩,⟨Z2248,Z6410,Z2248,Z2248⟩,⟨Z3075,(R (R (R Z7645 u40 40) u92 92) u104 104),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4255 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1494,(R (R Z5355 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u102 Z2389 102),Z6658,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3256 127),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z676,(R Z4527 u106 106),Z676,Z676⟩,⟨Z1798,(R Z5539 u26 26),Z1798,Z1798⟩,⟨(R u49 Z2596 49),(R (R Z7138 u40 40) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3491⟩,⟨⟨(R u15 Z765 15),(R Z4884 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2029,(R Z5841 u106 106),Z2029,Z2029⟩,⟨Z2860,(R Z7288 u82 82),Z2860,Z2860⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3746,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R (R (R Z4951 u22 22) u76 76) u86 86) u126 126),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2140,(R (R Z6074 u40 40) u104 104),Z2140,Z2140⟩,⟨(R u113 Z2952 113),(R (R (R Z7370 u40 40) u83 83) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z3996 u26 26),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1339 u82 82),(R Z5103 u26 26),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2285,(R Z6490 u92 92),Z2285,Z2285⟩,⟨(R (R Z3121 u92 92) u116 116),Z7696,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z491,(R (R Z4299 u22 22) u86 86),Z491,Z491⟩,⟨(R (R Z1551 u86 86) u126 126),(R (R (R Z5390 u22 22) u86 86) u106 106),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨Z2503,(R (R Z6964 u40 40) u104 104),Z2503,Z2503⟩,⟨(R u127 Z3298 127),(R (R (R Z7827 u40 40) u104 104) u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z712,Z4676,Z712,Z712⟩,⟨(R u68 Z1853 68),Z5605,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u49 Z2713 49),(R (R Z7177 u82 82) u83 83),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1070 u86 86),(R (R (R Z4978 u26 26) u76 76) u126 126),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2156,Z6146,Z2156,Z2156⟩,⟨Z2995,(R (R Z7469 u40 40) u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z328 79),(R Z4080 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1390 u92 92),(R (R Z5321 u22 22) u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2327,Z6571,Z2327,Z2327⟩,⟨Z3186,(R Z7727 u116 116),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z555 79),Z4352,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1655 u92 92),(R (R (R Z5411 u22 22) u86 86) u126 126),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2529 113),(R Z7047 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3378⟩,⟨⟨(R u15 Z732 15),(R Z4747 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1923,(R Z5732 u106 106),Z1923,Z1923⟩,⟨(R Z2774 u38 38),(R (R (R Z7241 u40 40) u82 82) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3617⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3831,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5019 u76 76),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2235,(R Z6272 u83 83),Z2235,Z2235⟩,⟨(R u127 Z3045 127),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4152,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1465,(R (R (R Z5338 u22 22) u26 26) u86 86),Z1465,Z1465⟩,⟨Z2355,(R (R (R Z6641 u40 40) u104 104) u116 116),Z2355,Z2355⟩,⟨(R u63 Z3238 63),Z7758,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4448,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1750 102),(R Z5511 u26 26),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2546 49),(R Z7112 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3439⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4798 u22 22) u86 86) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1977,Z5779,Z1977,Z1977⟩,⟨(R u63 Z2824 63),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3874,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1268,(R (R (R Z5074 u22 22) u26 26) u86 86),Z1268,Z1268⟩,⟨Z2252,(R (R Z6424 u40 40) u104 104),Z2252,Z2252⟩,⟨Z3085,(R Z7651 u92 92),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4262 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1499,(R (R Z5361 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6674,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7788 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z688,(R Z4624 u106 106),Z688,Z688⟩,⟨Z1808,(R (R Z5559 u26 26) u106 106),Z1808,Z1808⟩,⟨(R u49 Z2610 49),(R (R Z7152 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3498⟩,⟨⟨(R u79 Z786 79),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2104,(R Z5845 u106 106),Z2104,Z2104⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7300 u40 40) u83 83) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z940 u20 20),(R Z4964 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2144,Z6082,Z2144,Z2144⟩,⟨(R u113 Z2958 113),(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4020,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1345,(R Z5109 u26 26),Z1345,Z1345⟩,⟨(R (R Z2292 u76 76) u106 106),Z6518,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3127 63),(R (R Z7712 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4304 u22 22) u86 86),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2510 49),(R (R Z6994 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3317,(R (R (R Z7831 u40 40) u104 104) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z716,Z4696,Z716,Z716⟩,⟨(R Z1892 u38 38),(R Z5636 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2731 113),(R Z7216 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3797,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1075,(R Z4987 u76 76),Z1075,Z1075⟩,⟨Z2191,Z6166,Z2191,Z2191⟩,⟨(R (R Z3014 u106 106) u126 126),(R (R Z7473 u40 40) u104 104),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4098 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1404,(R (R Z5325 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2338,Z6586,Z2338,Z2338⟩,⟨Z3194,(R (R Z7734 u40 40) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z568,Z4360,Z568,Z568⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5415 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2533 113),(R Z7052 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3394⟩,⟨⟨(R u15 Z737 15),(R (R Z4784 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1958 102),Z5748,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7246 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3847,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5037 u76 76) u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2240,(R Z6302 u92 92),Z2240,Z2240⟩,⟨(R u127 Z3056 127),Z7629,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4170,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1479,(R (R Z5342 u22 22) u86 86),Z1479,Z1479⟩,⟨Z2364,(R (R Z6645 u40 40) u104 104),Z2364,Z2364⟩,⟨(R u63 Z3247 63),(R Z7763 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4470,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1770,(R Z5518 u26 26),Z1770,Z1770⟩,⟨(R u49 Z2550 49),(R (R Z7121 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3456⟩,⟨⟨(R u79 Z757 79),(R (R Z4825 u26 26) u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2001 u40 40),Z5786,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2840 127),(R Z7278 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3879,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1282,(R (R Z5078 u22 22) u86 86),Z1282,Z1282⟩,⟨Z2256,Z6444,Z2256,Z2256⟩,⟨Z3091,(R (R (R Z7668 u40 40) u92 92) u104 104),Z3091,Z3091⟩⟩,⟨⟨Z455,(R (R Z4270 u22 22) u86 86),Z455,Z455⟩,⟨Z1510,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6698,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z7801 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z694,Z4636,Z694,Z694⟩,⟨Z1814,(R (R Z5567 u26 26) u106 106),Z1814,Z1814⟩,⟨Z2659,(R (R Z7156 u40 40) u104 104),Z2659,Z2659⟩,Z3517⟩,⟨⟨(R u79 Z793 79),(R (R (R (R Z4938 u22 22) u26 26) u76 76) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2109,Z5858,Z2109,Z2109⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7344 u83 83),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2131 u106 106),(R Z6040 u83 83),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2927 49),(R (R (R Z7355 u40 40) u83 83) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3884,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1320,(R (R Z5084 u22 22) u86 86),Z1320,Z1320⟩,⟨Z2261,(R (R (R Z6465 u40 40) u92 92) u104 104),Z2261,Z2261⟩,⟨Z3096,(R Z7673 u92 92),Z3096,Z3096⟩⟩,⟨⟨Z472,(R (R (R Z4286 u22 22) u86 86) u106 106),Z472,Z472⟩,⟨Z1527,(R (R (R Z5375 u22 22) u86 86) u106 106),Z1527,Z1527⟩,⟨Z2477,(R (R Z6894 u40 40) u104 104),Z2477,Z2477⟩,⟨(R u63 Z3271 63),(R (R (R Z7820 u40 40) u104 104) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z705,(R Z4656 u106 106),Z705,Z705⟩,⟨Z1821,(R Z5577 u26 26),Z1821,Z1821⟩,⟨(R Z2672 u20 20),Z7162,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1044 u22 22),(R (R Z4971 u26 26) u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2149,(R Z6122 u92 92),Z2149,Z2149⟩,⟨Z2977,(R Z7391 u83 83),Z2977,Z2977⟩⟩,⟨⟨Z300,(R Z4046 u126 126),Z300,Z300⟩,⟨Z1357,(R (R (R Z5313 u22 22) u26 26) u86 86),Z1357,Z1357⟩,⟨Z2312,(R (R Z6542 u40 40) u104 104),Z2312,Z2312⟩,⟨(R u127 Z3164 127),(R (R Z7717 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4312 u22 22) u86 86) u126 126),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R (R Z5402 u22 22) u86 86) u106 106) u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2519 49),(R (R Z7018 u40 40) u104 104),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3324,Z7839,Z3324,Z3324⟩⟩,⟨⟨Z721,(R Z4728 u126 126),Z721,Z721⟩,⟨(R u102 Z1899 102),(R Z5656 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2743 113),(R (R Z7232 u82 82) u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3814,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1158 88),(R (R Z5005 u76 76) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2218,(R (R Z6222 u82 82) u116 116),Z2218,Z2218⟩,⟨(R u63 Z3019 63),(R Z7585 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z349,(R (R Z4126 u22 22) u86 86),Z349,Z349⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R (R Z5330 u22 22) u26 26) u86 86),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2345,(R (R Z6631 u40 40) u104 104),Z2345,Z2345⟩,⟨Z3199,(R (R Z7750 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R Z587 u4 4),(R Z4404 u26 26),(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5451,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2538 113),(R Z7067 u83 83),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3417⟩,⟨⟨(R u79 Z744 79),(R (R Z4789 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1969 102),(R Z5768 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2806,(R (R Z7254 u82 82) u116 116),Z2806,Z2806⟩,Z3641⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z3860,(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨(R Z1257 u26 26),(R Z5045 u76 76),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2245,(R (R Z6324 u40 40) u104 104),Z2245,Z2245⟩,⟨Z3068,(R Z7639 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z424 1),(R Z4188 u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1491,(R (R (R Z5351 u22 22) u86 86) u126 126),Z1491,Z1491⟩,⟨(R u102 Z2376 102),(R (R Z6651 u40 40) u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3252 127),(R (R Z7776 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4510 u126 126),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1791,(R Z5536 u26 26),Z1791,Z1791⟩,⟨(R (R Z2593 u82 82) u116 116),Z7133,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3467⟩,⟨⟨(R u15 Z762 15),Z4855,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2025 u104 104),(R Z5837 u126 126),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2850 127),(R Z7285 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3741,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z4948 u22 22) u76 76) u86 86),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2137,Z6062,Z2137,Z2137⟩,⟨(R u113 Z2943 113),(R (R (R Z7363 u40 40) u83 83) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z258,(R (R Z3986 u22 22) u86 86),Z258,Z258⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5088 u26 26),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2273,(R Z6478 u92 92),Z2273,Z2273⟩,⟨(R Z3118 u116 116),(R Z7684 u92 92),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4296 u22 22) u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1548 u86 86) u126 126),(R (R Z5379 u22 22) u86 86),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨Z2493,(R (R Z6914 u82 82) u116 116),Z2493,Z2493⟩,⟨(R u127 Z3295 127),(R (R (R Z7824 u40 40) u104 104) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z709,(R Z4667 u106 106),Z709,Z709⟩,⟨(R (R Z1843 u4 4) u40 40),Z5600,(R (R Z1843 u4 4) u40 40),(R (R Z1843 u4 4) u40 40)⟩,⟨(R u49 Z2705 49),(R Z7167 u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3769,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1063,(R (R Z4975 u26 26) u76 76),Z1063,Z1063⟩,⟨Z2153,(R (R Z6142 u40 40) u104 104),Z2153,Z2153⟩,⟨(R Z2989 u26 26),(R (R Z7454 u40 40) u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4059 u22 22) u76 76) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1383,(R (R Z5317 u22 22) u86 86),Z1383,Z1383⟩,⟨Z2318,Z6550,Z2318,Z2318⟩,⟨Z3182,Z7723,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z531 15),Z4340,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1631 u24 24),(R (R Z5408 u22 22) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2526 113),(R Z7024 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3328,(R Z7852 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z728 15),(R Z4738 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1906 102),Z5715,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2753,(R (R Z7236 u82 82) u92 92),Z2753,Z2753⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3828,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1181 u83 83),(R (R Z5014 u76 76) u106 106),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2229,(R (R (R Z6265 u40 40) u83 83) u104 104),Z2229,Z2229⟩,⟨(R u63 Z3030 63),(R (R Z7612 u40 40) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z4142,(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1456,(R (R (R Z5335 u22 22) u26 26) u86 86),Z1456,Z1456⟩,⟨Z2351,(R (R Z6636 u40 40) u104 104),Z2351,Z2351⟩,⟨(R u63 Z3234 63),Z7754,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z591 u4 4),Z4432,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R Z1735 u38 38),(R Z5498 u126 126),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2543 49),Z7106,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3434⟩,⟨⟨(R u79 Z748 79),(R (R Z4795 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z5773 u106 106) u126 126),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u63 Z2815 63),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3866,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1264,(R (R Z5053 u76 76) u126 126),Z1264,Z1264⟩,⟨Z2249,Z6415,Z2249,Z2249⟩,⟨Z3079,(R Z7646 u92 92),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4256 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1495,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1495,Z1495⟩,⟨(R (R Z2397 u106 106) u126 126),Z6668,(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R u127 Z3257 127),(R (R Z7780 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z682,(R Z4550 u126 126),Z682,Z682⟩,⟨Z1799,(R Z5540 u26 26),Z1799,Z1799⟩,⟨(R u49 Z2597 49),Z7141,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3493⟩,⟨⟨(R u15 Z766 15),(R Z4885 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2083,(R (R Z5842 u106 106) u126 126),Z2083,Z2083⟩,⟨Z2870,(R (R Z7290 u82 82) u116 116),Z2870,Z2870⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3747,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4953 u76 76),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2141,(R (R Z6075 u40 40) u104 104),Z2141,Z2141⟩,⟨(R u113 Z2953 113),(R (R (R Z7377 u40 40) u83 83) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4000,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5104 u26 26),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R Z2289 u106 106),Z6499,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3122 u92 92) u116 116),(R (R Z7698 u40 40) u104 104),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨Z502,(R (R Z4300 u22 22) u86 86),Z502,Z502⟩,⟨(R (R Z1552 u86 86) u126 126),(R (R Z5394 u22 22) u86 86),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R Z2504 u104 104),(R (R (R Z6975 u40 40) u92 92) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3299 127),(R (R Z7828 u40 40) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z713,Z4680,Z713,Z713⟩,⟨(R u68 Z1859 68),(R Z5607 u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u49 Z2718 49),(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1071 u86 86),(R Z4981 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2158,Z6150,Z2158,Z2158⟩,⟨Z3006,(R (R Z7470 u40 40) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z331 79),(R Z4084 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z5322 u22 22) u86 86),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2328,(R (R Z6574 u40 40) u104 104),Z2328,Z2328⟩,⟨Z3188,Z7729,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z556 79),Z4356,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1659,(R (R Z5412 u22 22) u86 86),Z1659,Z1659⟩,⟨(R u113 Z2530 113),(R Z7048 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3380⟩,⟨⟨(R u15 Z733 15),(R Z4749 u76 76),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u102 Z1955 102),(R Z5733 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2775 u22 22),(R Z7243 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3618⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3832,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u88 Z1216 88),(R (R Z5029 u76 76) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2236,(R Z6276 u83 83),Z2236,Z2236⟩,⟨(R u127 Z3049 127),(R (R Z7616 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z4160,(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1470,(R (R (R (R Z5339 u22 22) u26 26) u86 86) u126 126),Z1470,Z1470⟩,⟨Z2358,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2358,Z2358⟩,⟨(R u63 Z3241 63),Z7759,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4452,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1751 102),(R (R Z5514 u26 26) u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2547 49),(R Z7113 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3451⟩,⟨⟨(R u79 Z752 79),(R Z4813 u26 26),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1989,(R Z5782 u126 126),Z1989,Z1989⟩,⟨(R u63 Z2826 63),(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3875,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1273,(R (R Z5075 u22 22) u86 86),Z1273,Z1273⟩,⟨Z2253,Z6426,Z2253,Z2253⟩,⟨Z3086,(R (R (R Z7653 u40 40) u92 92) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4264 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1500,(R (R (R Z5362 u22 22) u86 86) u126 126),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6684,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3263 127),(R (R Z7797 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z689,Z4628,Z689,Z689⟩,⟨Z1810,(R Z5560 u26 26),Z1810,Z1810⟩,⟨(R u113 Z2632 113),(R (R Z7153 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3500⟩,⟨⟨(R u79 Z787 79),(R (R Z4907 u26 26) u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2105,(R Z5848 u106 106),Z2105,Z2105⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z7325 u40 40) u83 83) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z941 u20 20),(R (R Z4965 u76 76) u126 126),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2145,Z6086,Z2145,Z2145⟩,⟨Z2965,(R (R (R Z7381 u40 40) u83 83) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z284,(R Z4022 u106 106),Z284,Z284⟩,⟨Z1350,(R Z5111 u26 26),Z1350,Z1350⟩,⟨(R Z2293 u76 76),Z6530,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u63 Z3128 63),(R (R Z7713 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4306 u22 22) u86 86),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),(R (R Z7002 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3318,(R (R Z7832 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z717,(R Z4708 u126 126),Z717,Z717⟩,⟨(R Z1893 u38 38),(R (R Z5637 u106 106) u126 126),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2732 113),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3800,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1129,(R Z4988 u76 76),Z1129,Z1129⟩,⟨Z2211,(R Z6194 u82 82),Z2211,Z2211⟩,⟨(R Z3015 u106 106),(R Z7476 u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4100 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1413,(R (R (R Z5326 u22 22) u86 86) u126 126),Z1413,Z1413⟩,⟨Z2339,Z6587,Z2339,Z2339⟩,⟨Z3195,Z7736,Z3195,Z3195⟩⟩,⟨⟨Z569,(R Z4368 u126 126),Z569,Z569⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5416 u22 22) u86 86) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2534 113),(R Z7058 u83 83),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3395⟩,⟨⟨(R u15 Z739 15),(R (R (R Z4785 u22 22) u26 26) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z1959 102),(R Z5749 u126 126),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R (R Z7250 u40 40) u82 82) u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3633⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z3848,(R u84 (R u68 Z173 68) 84),(R u84 (R u68 Z173 68) 84)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5038 u76 76) u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2241,Z6310,Z2241,Z2241⟩,⟨(R u127 Z3057 127),(R Z7633 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),Z4172,(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1480,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1480,Z1480⟩,⟨Z2367,(R (R Z6646 u40 40) u104 104),Z2367,Z2367⟩,⟨(R u127 Z3248 127),Z7765,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4482,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1786,(R Z5519 u26 26),Z1786,Z1786⟩,⟨(R u49 Z2551 49),Z7127,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3458⟩,⟨⟨Z758,Z4827,Z758,Z758⟩,⟨(R Z2002 u40 40),(R Z5818 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2841 127),(R Z7279 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3880,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1283,(R (R Z5080 u22 22) u86 86),Z1283,Z1283⟩,⟨Z2257,(R Z6450 u92 92),Z2257,Z2257⟩,⟨Z3092,(R (R (R Z7669 u40 40) u92 92) u104 104),Z3092,Z3092⟩⟩,⟨⟨Z459,(R (R Z4272 u22 22) u86 86),Z459,Z459⟩,⟨Z1516,(R (R Z5369 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6706 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),(R (R Z7802 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z695,Z4640,Z695,Z695⟩,⟨Z1815,(R (R Z5568 u26 26) u106 106),Z1815,Z1815⟩,⟨Z2664,(R (R Z7157 u40 40) u104 104),Z2664,Z2664⟩,Z3519⟩,⟨⟨(R u79 Z794 79),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2121,(R Z5859 u126 126),Z2121,Z2121⟩,⟨Z2912,(R (R (R Z7346 u40 40) u83 83) u104 104),Z2912,Z2912⟩,Z3721⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30634 ok30634)
