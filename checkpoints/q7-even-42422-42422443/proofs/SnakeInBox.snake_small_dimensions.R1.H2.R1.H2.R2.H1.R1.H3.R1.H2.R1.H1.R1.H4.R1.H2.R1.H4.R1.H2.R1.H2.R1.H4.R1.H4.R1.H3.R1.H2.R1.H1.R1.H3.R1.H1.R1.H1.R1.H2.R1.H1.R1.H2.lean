import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s33252 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539313) (lf 57349) (lf 57349)) (node (lf 31339370061861) (lf 9298239990318203011150) (lf 31339370061861) (lf 31339370061861)) (node (lf 120410953392339) (lf 7305757406889440149516) (lf 120410953392339) (lf 120410953392339)) (lf 13724918087124272316500)) (node (node (lf 7453250302387237781643) (lf 117658213859356) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328842871013457934) (lf 12818186276) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 16644833492) (lf 9003001981259928535060) (lf 16644833492) (lf 16644833492)) (lf 114852675792889672658419772)) (node (node (lf 1220629) (lf 113261241024556) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 860288695843356722) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876645) (lf 828753597881057318) (lf 876645) (lf 876645)) (lf 3187075)) (node (node (lf 121508719730837) (lf 123157785346106) (lf 121508719730837) (lf 121508719730837)) (node (lf 175925887434800) (lf 122609103339594) (lf 175925887434800) (lf 175925887434800)) (node (lf 13429734148749317144620) (lf 846777891995222072) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3522875))) (node (node (node (lf 2483200005) (lf 85771570872336) (lf 2483200005) (lf 2483200005)) (node (lf 102816082665643) (lf 860280996711710732) (lf 102816082665643) (lf 102816082665643)) (node (lf 51132995624981) (lf 891794094777729044) (lf 51132995624981) (lf 51132995624981)) (lf 8121147479)) (node (node (lf 6346382602072256233604) (lf 138548935098396) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941189333009) (lf 134155384815652) (lf 26941189333009) (lf 26941189333009)) (node (lf 9224371956933029609626) (lf 107756703318052) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139104664527069)) (node (node (lf 12282159251) (lf 131952938975276) (lf 12282159251) (lf 12282159251)) (node (lf 136351858475176) (lf 882810542673657912) (lf 136351858475176) (lf 136351858475176)) (node (lf 7047258181) (lf 8707709972986590625834) (lf 7047258181) (lf 7047258181)) (lf 3457297)) (node (node (lf 1826977) (lf 131955623329876) (lf 1826977) (lf 1826977)) (node (lf 12027736550504854511622) (lf 129757338239080) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1135039063399366828) (lf 9002893916859104002108) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3457353))) (node (node (node (lf 1171591) (lf 7895990169053459496976) (lf 1171591) (lf 1171591)) (node (lf 33538393350187) (lf 1098983321835044876) (lf 33538393350187) (lf 33538393350187)) (node (lf 117112149942421) (lf 945837291111579668) (lf 117112149942421) (lf 117112149942421)) (lf 13872528070710259515496)) (node (node (lf 13892722831) (lf 8855220874082240544808) (lf 13892722831) (lf 13892722831)) (node (lf 32439284424723) (lf 105014769352746) (lf 32439284424723) (lf 32439284424723)) (node (lf 123709890977949) (lf 882808885621522468) (lf 123709890977949) (lf 123709890977949)) (lf 2105583)) (node (node (lf 10537361547) (lf 116559910174766) (lf 10537361547) (lf 10537361547)) (node (lf 102816351084699) (lf 105015977771068) (lf 102816351084699) (lf 102816351084699)) (node (lf 6912794663) (lf 891816085010481200) (lf 6912794663) (lf 6912794663)) (lf 3408159)) (node (node (lf 1315106069726691365) (lf 136351656640566) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 1486246157188947978) (lf 828739301008506892) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 1974385) (lf 1098999263142936668) (lf 1974385) (lf 1974385)) (lf 3424599))) (node (node (node (lf 11275468932) (lf 138548129792016) (lf 11275468932) (lf 11275468932)) (node (lf 59927477723173) (lf 891817739512496148) (lf 59927477723173) (lf 59927477723173)) (node (lf 16577650887) (lf 8117414150532183326740) (lf 16577650887) (lf 16577650887)) (lf 16980599027)) (node (node (lf 1319057) (lf 123156577386536) (lf 1319057) (lf 1319057)) (node (lf 31339772796951) (lf 1099000916034355242) (lf 31339772796951) (lf 31339772796951)) (node (lf 778331) (lf 1098987168514752548) (lf 778331) (lf 778331)) (lf 8658067553)) (node (node (lf 10478164998020038606868) (lf 8855401021365870575662) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107741) (lf 1099000917779185732) (lf 8389107741) (lf 8389107741)) (node (lf 7315742763) (lf 1062958370958917680) (lf 7315742763) (lf 7315742763)) (lf 3195179)) (node (node (lf 100616656707719) (lf 131955623329876) (lf 100616656707719) (lf 100616656707719)) (node (lf 16040714383) (lf 846753699786522636) (lf 16040714383) (lf 16040714383)) (lf 8255332403) (lf 3309923)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 12416524455) (lf 9298167937122211463254) (lf 12416524455) (lf 12416524455)) (node (lf 120410819158163) (lf 9002857861673805905932) (lf 120410819158163) (lf 120410819158163)) (lf 136905641320661)) (node (node (lf 9887580933094851559428) (lf 100066027552796) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 131403384971431) (lf 107764957872164) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733439179) (lf 91262686642212) (lf 121510733439179) (lf 121510733439179)) (lf 139105067245805)) (node (node (lf 117108525670533) (lf 131952938975276) (lf 117108525670533) (lf 117108525670533)) (node (lf 466999) (lf 891817741525762098) (lf 466999) (lf 466999)) (node (lf 942187) (lf 891806189405732906) (lf 942187) (lf 942187)) (lf 3293443)) (node (node (lf 8117414157133615939732) (lf 1736788) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1613893) (lf 1004423677276291154) (lf 1613893) (lf 1613893)) (node (lf 139104396091627) (lf 882806689014251576) (lf 139104396091627) (lf 139104396091627)) (lf 3440961))) (node (node (node (lf 1220741) (lf 92368640737296) (lf 1220741) (lf 1220741)) (node (lf 129205167038635) (lf 860290892316508172) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672045637) (lf 1062930883167944724) (lf 64327672045637) (lf 64327672045637)) (lf 16712130803)) (node (node (lf 774704907278172292) (lf 94569274638376) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288703017) (lf 860288695038050342) (lf 3288703017) (lf 3288703017)) (node (lf 68725987057755) (lf 6979715108) (lf 68725987057755) (lf 68725987057755)) (lf 9445872513900345131228)) (node (node (lf 14429905047) (lf 8043735273822407524396) (lf 14429905047) (lf 14429905047)) (node (lf 32439015923739) (lf 909832140437930040) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693605) (lf 97863514603568) (lf 7315693605) (lf 7315693605)) (lf 3277077)) (node (node (lf 1826971) (lf 131956025983066) (lf 1826971) (lf 1826971)) (node (lf 126458200178887) (lf 666609713080860684) (lf 126458200178887) (lf 126458200178887)) (node (lf 7449927727) (lf 9003002003250161090620) (lf 7449927727) (lf 7449927727)) (lf 3244363))) (node (node (node (lf 11208351879) (lf 116557896908816) (lf 11208351879) (lf 11208351879)) (node (lf 24741897609229) (lf 1004393986301149204) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832803989) (lf 1098959680723877908) (lf 14832803989) (lf 14832803989)) (lf 16712130805)) (node (node (lf 13892706439) (lf 1376296) (lf 13892706439) (lf 13892706439)) (node (lf 1378164162030886930) (lf 882810541734133802) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 139103322218709) (lf 990895278289027108) (lf 139103322218709) (lf 139103322218709)) (lf 2056431)) (node (node (lf 14698111123) (lf 138550143057966) (lf 14698111123) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 1004411581708681284) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16577781927) (lf 103361072824368) (lf 16577781927) (lf 16577781927)) (lf 3522847)) (node (node (lf 1368103) (lf 9150666024534118629430) (lf 1368103) (lf 1368103)) (node (lf 119860593516682) (lf 945832893064970252) (lf 119860593516682) (lf 119860593516682)) (lf 13577380161132323242088) (lf 3244381))) (node (node (node (lf 2885804043) (lf 9150666003643397701648) (lf 2885804043) (lf 2885804043)) (node (lf 130304812884139) (lf 945860935041040404) (lf 130304812884139) (lf 130304812884139)) (node (lf 135804116164759) (lf 7748515297854340235284) (lf 135804116164759) (lf 135804116164759)) (lf 16846315739)) (node (node (lf 5570256915) (lf 95669054717996) (lf 5570256915) (lf 5570256915)) (node (lf 11437512781245968597014) (lf 107764957872176) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1827035) (lf 1062964968028782628) (lf 1827035) (lf 1827035)) (lf 1056889)) (node (node (lf 121506572230805) (lf 9150666020136072118318) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100905906333) (lf 1004418178912763974) (lf 139100905906333) (lf 139100905906333)) (node (lf 16846266603) (lf 115455700910128) (lf 16846266603) (lf 16846266603)) (lf 3408175)) (node (node (lf 819750800968704134) (lf 131955757547606) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 16174932113) (lf 945832893065068556) (lf 16174932113) (lf 16174932113)) (lf 16443662547) (lf 3228009)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 32438613270539) (lf 9150666047623862812768) (lf 32438613270539) (lf 32438613270539)) (node (lf 1089990970954121427) (lf 8707809035685718540300) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 136905641205973)) (node (node (lf 9887652997286160605188) (lf 8855274910680699322396) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1071961176664260750) (lf 111063492804644) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510733373595) (lf 93461709930532) (lf 121510733373595) (lf 121510733373595)) (lf 139105067180221)) (node (node (lf 116558232961156) (lf 8264961094718503436332) (lf 116558232961156) (lf 116558232961156)) (node (lf 8120639529) (lf 990896933328093234) (lf 8120639529) (lf 8120639529)) (node (lf 1990885) (lf 1062942977795948586) (lf 1990885) (lf 1990885)) (lf 3457287)) (node (node (lf 221207) (lf 1966192) (lf 221207) (lf 221207)) (node (lf 15302434948) (lf 1098993770618060882) (lf 15302434948) (lf 15302434948)) (node (lf 132507057823917) (lf 909828286778523704) (lf 132507057823917) (lf 132507057823917)) (lf 3547567))) (node (node (node (lf 13221666949) (lf 94567664025616) (lf 13221666949) (lf 13221666949)) (node (lf 129205167022219) (lf 1004411577950584844) (lf 129205167022219) (lf 129205167022219)) (node (lf 14832804051) (lf 765693303735009300) (lf 14832804051) (lf 14832804051)) (lf 16577880279)) (node (node (lf 3154255887) (lf 7895981175048344272936) (lf 3154255887) (lf 3154255887)) (node (lf 7583703085) (lf 1004411579695415334) (lf 7583703085) (lf 7583703085)) (node (lf 68725987057749) (lf 891810587452260388) (lf 68725987057749) (lf 68725987057749)) (lf 9335178535360133824700)) (node (node (lf 153935386165268) (lf 8265123224305089069100) (lf 153935386165268) (lf 153935386165268)) (node (lf 11585104750433446281242) (lf 882810542942093372) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16443613413) (lf 891813885987192880) (lf 16443613413) (lf 16443613413)) (lf 3424537)) (node (node (lf 1564815) (lf 102266795671606) (lf 1564815) (lf 1564815)) (node (lf 1035945575865442438) (lf 7231790286609372577804) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175194319) (lf 990899677141106756) (lf 16175194319) (lf 16175194319)) (lf 3440975))) (node (node (node (lf 13356032135) (lf 8855256889685120040976) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964941) (lf 122605479002132) (lf 59926403964941) (lf 59926403964941)) (node (lf 134704470204565) (lf 7748461254658811691028) (lf 134704470204565) (lf 134704470204565)) (lf 141303956283577)) (node (node (lf 1225005488064806924) (lf 131952670539816) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 133603213598867) (lf 909832139498405930) (lf 133603213598867) (lf 133603213598867)) (node (lf 1135030266232520916) (lf 891820483057057828) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 2023647)) (node (node (lf 8043618171440365453450) (lf 9297996778346138517550) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 1004418178778546244) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274537) (lf 909834881834975280) (lf 7047274537) (lf 7047274537)) (lf 3260709)) (node (node (lf 30239724199943) (lf 138550948364346) (lf 30239724199943) (lf 30239724199943)) (node (lf 1695823) (lf 1098955282677268492) (lf 1695823) (lf 1695823)) (lf 13577380161132188991536) (lf 3408225))) (node (node (node (lf 10403029131) (lf 8043555121041219354652) (lf 10403029131) (lf 10403029131)) (node (lf 129754989961386) (lf 105013293416468) (lf 129754989961386) (lf 129754989961386)) (node (lf 16711868629) (lf 9002902902068126203924) (lf 16711868629) (lf 16711868629)) (lf 16846119099)) (node (node (lf 12013707411) (lf 7822203208151649861676) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 111063492804656) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585337444088922204) (lf 1098999263142838308) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 17249050873)) (node (node (lf 88521223348365) (lf 117659958689846) (lf 88521223348365) (lf 88521223348365)) (node (lf 1135011022429847708) (lf 122608834904134) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16040943787) (lf 1062970465587003440) (lf 16040943787) (lf 16040943787)) (lf 3195187)) (node (node (lf 1035927981531652230) (lf 136354475212896) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16107815056) (lf 1098955282677366796) (lf 16107815056) (lf 16107815056)) (lf 16846315731) (lf 3244397)))) (node (node (node (node (lf 80273610948740) (lf 3416479) (lf 80273610948740) (lf 80273610948740)) (node (lf 10994520702001000833034) (lf 107764958093380) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1089990970954113170) (lf 81367081975828) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 1135043461982863572)) (node (node (lf 86321394720901) (lf 119857237147676) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719405) (lf 12818645028) (lf 3288719405) (lf 3288719405)) (node (lf 138003407790235) (lf 1062942977795899428) (lf 138003407790235) (lf 138003407790235)) (lf 141304224719037)) (node (node (lf 450583) (lf 116559775957036) (lf 450583) (lf 450583)) (node (lf 12416630952) (lf 1062954527366152242) (lf 12416630952) (lf 12416630952)) (node (lf 133056612319460) (lf 8707691958588081111082) (lf 133056612319460) (lf 133056612319460)) (lf 3293453)) (node (node (lf 1319067) (lf 123159127523406) (lf 1319067) (lf 1319067)) (node (lf 5839118407) (lf 1062972122370768988) (lf 5839118407) (lf 5839118407)) (node (lf 9298240007368016167084) (lf 990893080071340088) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3293509))) (node (node (node (lf 2617434119) (lf 8855211853688846254096) (lf 2617434119) (lf 2617434119)) (node (lf 1053944578930204810) (lf 1004423672578670604) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 121510330785989) (lf 846758097833033748) (lf 121510330785989) (lf 121510330785989)) (lf 16577650871)) (node (node (lf 5301985295) (lf 6715398561528040243240) (lf 5301985295) (lf 5301985295)) (node (lf 62125695639569) (lf 105014501376038) (lf 62125695639569) (lf 62125695639569)) (node (lf 12839366271999406669852) (lf 945857082320945188) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 974959)) (node (node (lf 3959660571) (lf 100067235512366) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393267) (lf 909832140706365500) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892455) (lf 101162049536048) (lf 1892455) (lf 1892455)) (lf 3375389)) (node (node (lf 15100813469) (lf 117659958689846) (lf 15100813469) (lf 15100813469)) (node (lf 22012559428) (lf 9002677717688710758412) (lf 22012559428) (lf 22012559428)) (node (lf 16040911055) (lf 8707854110164899299410) (lf 16040911055) (lf 16040911055)) (lf 3162451))) (node (node (node (lf 9664774276) (lf 119856431841296) (lf 9664774276) (lf 9664774276)) (node (lf 33538393350157) (lf 860290892853379092) (lf 33538393350157) (lf 33538393350157)) (node (lf 12618104422856248573974) (lf 7231970434992514236436) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2056315)) (node (node (lf 1187983) (lf 9150404808059149271080) (lf 1187983) (lf 1187983)) (node (lf 133053390676114) (lf 105014769811498) (lf 133053390676114) (lf 133053390676114)) (node (lf 1135028616763703452) (lf 1062957271447273508) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 1827007)) (node (node (lf 33537050976269) (lf 131953073193006) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107771) (lf 122608700686404) (lf 8389107771) (lf 8389107771)) (node (lf 8121032745) (lf 1062957271447273520) (lf 8121032745) (lf 8121032745)) (lf 3211559)) (node (node (lf 10847144912192706764806) (lf 131955220676686) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 16040714443) (lf 6936741460621285212172) (lf 16040714443) (lf 16040714443)) (lf 1990771) (lf 3514795))) (node (node (node (lf 13624270987) (lf 100066027552796) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 1098983322371915796) (lf 1433647) (lf 1433647)) (node (lf 15034138836) (lf 8707809040083765051412) (lf 15034138836) (lf 15034138836)) (lf 68727329366109)) (node (node (lf 12013756563) (lf 9297942734051098345516) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 12818645040) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101304993) (lf 828753594659766310) (lf 15101304993) (lf 15101304993)) (lf 17249018081)) (node (node (lf 121506840682637) (lf 136351656640566) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564855) (lf 1099000917913403462) (lf 1564855) (lf 1564855)) (node (lf 9224444023324234301610) (lf 1099008059235991600) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424567)) (node (node (lf 57727112241189) (lf 138555109113976) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 8117396131735627300876) (lf 1728595) (lf 1728595)) (lf 2007157) (lf 3441009))))) (node (node (node (node (node (lf 90117) (lf 3178869) (lf 90117) (lf 90117)) (node (lf 57727649128485) (lf 8855446078252865290324) (lf 57727649128485) (lf 57727649128485)) (node (lf 133605092925651) (lf 7748479264659274694668) (lf 133605092925651) (lf 133605092925651)) (lf 13724936101522781798484)) (node (node (lf 1155085) (lf 123155772080156) (lf 1155085) (lf 1155085)) (node (lf 11142328842871013425166) (lf 105015306240036) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1794139) (lf 1062930883168501780) (lf 1794139) (lf 1794139)) (lf 114852675792889672658288700)) (node (node (lf 5704491029) (lf 116559775957036) (lf 5704491029) (lf 5704491029)) (node (lf 9076653868811560468630) (lf 860290894866645042) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 828755793683021866) (lf 942181) (lf 942181)) (lf 3219847)) (node (node (lf 121508719730829) (lf 131953878499386) (lf 121508719730829) (lf 121508719730829)) (node (lf 175930450870328) (lf 1062960575552520266) (lf 175930450870328) (lf 175930450870328)) (node (lf 13429788193594314407980) (lf 8707709980683172020280) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 6346436645261274316816) (lf 4630683653) (lf 4630683653)) (node (lf 96218878664843) (lf 105012756086796) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327135158341) (lf 945837291111481364) (lf 64327135158341) (lf 64327135158341)) (lf 8121147447)) (node (node (lf 702640716170477700) (lf 8855392004271011168284) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719377) (lf 105014500917286) (lf 3288719377) (lf 3288719377)) (node (lf 9224371956382669815962) (lf 108856349163556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 139104664527037)) (node (node (lf 14429642899) (lf 136350985551916) (lf 14429642899) (lf 14429642899)) (node (lf 16644513960) (lf 1004410481391730744) (lf 16644513960) (lf 16644513960)) (node (lf 7047258149) (lf 828760191729549360) (lf 7047258149) (lf 7047258149)) (lf 3490065)) (node (node (lf 1269911) (lf 138552693194836) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 134153237332072) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 8117459208518689669180) (lf 1957999) (lf 1957999)) (lf 3490121))) (node (node (node (lf 1237127) (lf 8855220860888101011472) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 105013292859412) (lf 26941055131661) (lf 26941055131661)) (node (lf 134704470319253) (lf 990873288056373268) (lf 134704470319253) (lf 134704470319253)) (lf 113643749955258445950943288)) (node (node (lf 11745222795) (lf 9297942731852075089960) (lf 11745222795) (lf 11745222795)) (node (lf 63225878470707) (lf 860285396771553322) (lf 63225878470707) (lf 63225878470707)) (node (lf 139103053766869) (lf 891816085010481188) (lf 139103053766869) (lf 139103053766869)) (lf 2105567)) (node (node (lf 12550643867) (lf 119858445107246) (lf 12550643867) (lf 12550643867)) (node (lf 138001260109995) (lf 1062954528037240892) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040911047) (lf 909830483788398640) (lf 16040911047) (lf 16040911047)) (lf 3440927)) (node (node (lf 10773348923201055662084) (lf 138550679928886) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12175328519692063694858) (lf 846753699786424332) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 62129722695729) (lf 9003074078436385194076) (lf 62129722695729) (lf 62129722695729)) (lf 3539287))) (node (node (node (lf 1138699) (lf 8855364976076177129488) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 1004411578487455764) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430036119) (lf 846758100785922068) (lf 14430036119) (lf 14430036119)) (lf 16980599019)) (node (node (lf 1204243) (lf 131952670539816) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 105015306240048) (lf 30239992635415) (lf 30239992635415)) (node (lf 778327) (lf 1062960569982205988) (lf 778327) (lf 778327)) (lf 1056893)) (node (node (lf 10478164998020038606860) (lf 8855446057362144362542) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 103916399599773) (lf 909835989198389318) (lf 103916399599773) (lf 103916399599773)) (node (lf 7449960491) (lf 990902974870536240) (lf 7449960491) (lf 7449960491)) (lf 3244331)) (node (node (lf 127005875314855) (lf 136353669906516) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092016033906830) (lf 882782497342357516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7718199347) (lf 3342691)))) (node (node (node (node (lf 1161938600137375748) (lf 3375481) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 12349415590) (lf 9150666042126304673878) (lf 12349415590) (lf 12349415590)) (node (lf 133604958691475) (lf 882782499758440460) (lf 133604958691475) (lf 133604958691475)) (lf 139104664576213)) (node (node (lf 9887652990688889487364) (lf 8855256896282189807644) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384971407) (lf 122608700391460) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003542139091) (lf 828753594659684388) (lf 138003542139091) (lf 138003542139091)) (lf 139105067245789)) (node (node (lf 85771907383428) (lf 138550008840236) (lf 85771907383428) (lf 85771907383428)) (node (lf 8120639543) (lf 1004411580500721714) (lf 8120639543) (lf 8120639543)) (node (lf 1594336947366314084) (lf 945849385739485226) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3318163)) (node (node (lf 8117414157133615939724) (lf 1753174) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1459221260487139332) (lf 115461539561554) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 132507057873069) (lf 8707746009480191049784) (lf 132507057873069) (lf 132507057873069)) (lf 3473729))) (node (node (node (lf 1613957) (lf 8855193839290336739344) (lf 1613957) (lf 1613957)) (node (lf 102816082649227) (lf 882810539720867852) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995510293) (lf 1098959680723779604) (lf 51132995510293) (lf 51132995510293)) (lf 16712130791)) (node (node (lf 774704907479523460) (lf 6715389554328785485864) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941055115281) (lf 1004403883113906214) (lf 26941055115281) (lf 26941055115281)) (node (lf 53332555816989) (lf 129749620228132) (lf 53332555816989) (lf 53332555816989)) (lf 9445872513900345131196)) (node (node (lf 963870385950048390) (lf 8855392013067104190508) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 67623924949035) (lf 990896933730746424) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852564549) (lf 1062947375842476080) (lf 7852564549) (lf 7852564549)) (lf 3293461)) (node (node (lf 1237135) (lf 131956428636256) (lf 1237135) (lf 1237135)) (node (lf 117661570228358) (lf 666609713886167052) (lf 117661570228358) (lf 117661570228358)) (node (lf 7449731119) (lf 8117513256112264724548) (lf 7449731119) (lf 7449731119)) (lf 3293515))) (node (node (node (lf 13355835527) (lf 123154966773776) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964965) (lf 860280997248581652) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443416773) (lf 6936804515414115024916) (lf 16443416773) (lf 16443416773)) (lf 136905775554745)) (node (node (lf 13892968591) (lf 116559507521576) (lf 13892968591) (lf 13892968591)) (node (lf 102816619585683) (lf 1004410480452206634) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709890928797) (lf 103361072824356) (lf 123709890928797) (lf 123709890928797)) (lf 2056415)) (node (node (lf 12550627467) (lf 7822239238048180518958) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 909834889686761540) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15503777959) (lf 1062952873400696880) (lf 15503777959) (lf 15503777959)) (lf 3178789)) (node (node (lf 30239724216359) (lf 116560715481146) (lf 30239724216359) (lf 30239724216359)) (node (lf 128656686538890) (lf 990868890009763852) (lf 128656686538890) (lf 128656686538890)) (lf 13577312605488510992432) (lf 3277149))) (node (node (node (lf 2885902347) (lf 92369446043676) (lf 2885902347) (lf 2885902347)) (node (lf 130303739125901) (lf 1004418175557320724) (lf 130303739125901) (lf 130303739125901)) (node (lf 135804116066455) (lf 8117450179329202356244) (lf 135804116066455) (lf 135804116066455)) (lf 16846315707)) (node (node (lf 5570453523) (lf 6715398563727063498796) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957927) (lf 122608700391472) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 1098993765584617508) (lf 1827031) (lf 1827031)) (lf 8657969249)) (node (node (lf 103914386186381) (lf 102266795671606) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916332482716) (lf 990900782491205702) (lf 103916332482716) (lf 103916332482716)) (node (lf 15906726091) (lf 1062964968028782640) (lf 15906726091) (lf 15906726091)) (lf 3506479)) (node (node (lf 1035927981531660455) (lf 123159932829786) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 16175079569) (lf 990868890009862156) (lf 16175079569) (lf 16175079569)) (lf 16443662515) (lf 3260777)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 58827831877675) (lf 9298240000213807661152) (lf 58827831877675) (lf 58827831877675)) (node (lf 981902380739747986) (lf 8707854071681992327180) (lf 981902380739747986) (lf 981902380739747986)) (lf 139104664461525)) (node (node (lf 86321394720907) (lf 113260167282716) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664227982) (lf 115461539381284) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003542139035) (lf 828755793682972708) (lf 138003542139035) (lf 138003542139035)) (lf 139105067049149)) (node (node (lf 954848892909928580) (lf 9150404810258172526636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 991289) (lf 1004423675128807474) (lf 991289) (lf 991289)) (node (lf 1925351) (lf 1098971775351783466) (lf 1925351) (lf 1925351)) (lf 3178765)) (node (node (lf 221199) (lf 2031736) (lf 221199) (lf 221199)) (node (lf 125358554259588) (lf 120959097700444) (lf 125358554259588) (lf 125358554259588)) (node (lf 139104396091565) (lf 8117513249515194957880) (lf 139104396091565) (lf 139104396091565)) (lf 3178821))) (node (node (node (lf 1105927) (lf 7600833256674315042832) (lf 1105927) (lf 1105927)) (node (lf 837765199746654346) (lf 909832137485139980) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14295916741) (lf 6936741465019331723284) (lf 14295916741) (lf 14295916741)) (lf 16577880247)) (node (node (lf 5301739535) (lf 8855211866882985787432) (lf 5301739535) (lf 5301739535)) (node (lf 62125695672337) (lf 1004413778718703654) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332555767837) (lf 846777889042399268) (lf 53332555767837) (lf 53332555767837)) (lf 9445872510601273245884)) (node (node (lf 18790940694) (lf 9298140892434703007788) (lf 18790940694) (lf 18790940694)) (node (lf 11585104750433446215706) (lf 1004410481660166204) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 15906676933) (lf 909828284765110320) (lf 15906676933) (lf 15906676933)) (lf 3473689)) (node (node (lf 1826959) (lf 7822257256844736544822) (lf 1826959) (lf 1826959)) (node (lf 7047012421) (lf 7305577262904345001996) (lf 7047012421) (lf 7047012421)) (node (lf 16175194287) (lf 9003002007648207601732) (lf 16175194287) (lf 16175194287)) (lf 3457359))) (node (node (node (lf 11342585991) (lf 113259361976336) (lf 11342585991) (lf 11342585991)) (node (lf 33538393350181) (lf 860285395295158292) (lf 33538393350181) (lf 33538393350181)) (node (lf 9003002017000365523092) (lf 8117396136133673811988) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712114361)) (node (node (lf 149536802742286) (lf 138549740404776) (lf 149536802742286) (lf 149536802742286)) (node (lf 102266796662930) (lf 945860936517435434) (lf 102266796662930) (lf 102266796662930)) (node (lf 1008927827197329564) (lf 945863679390810148) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 2023615)) (node (node (lf 1286173) (lf 113261375242286) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 990899682979577924) (lf 1548349) (lf 1548349)) (node (lf 8121098345) (lf 945863679390810160) (lf 8121098345) (lf 8121098345)) (lf 3309861)) (node (node (lf 56628540203047) (lf 8265069188806141919290) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920488879339945998) (lf 8707610877302113878028) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16175194349) (lf 3440993))) (node (node (node (lf 11476770955) (lf 8264916049926136627228) (lf 11476770955) (lf 11476770955)) (node (lf 129753983303820) (lf 122605479460884) (lf 129753983303820) (lf 129753983303820)) (node (lf 16711950551) (lf 8707773011286746021908) (lf 16711950551) (lf 16711950551)) (lf 9298289549712696230074)) (node (node (lf 14161191059) (lf 8264925065921484406828) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 115461539381296) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585337444088922204) (lf 129749620686884) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 17249050865)) (node (node (lf 103914654638229) (lf 119858981978166) (lf 103914654638229) (lf 103914654638229)) (node (lf 1135011022429847708) (lf 1062958376529264710) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16846250187) (lf 1098999263142838320) (lf 16846250187) (lf 16846250187)) (lf 3227955)) (node (node (lf 1384489) (lf 138553498501216) (lf 1384489) (lf 1384489)) (node (lf 131956429406352) (lf 6936804511016068513804) (lf 131956429406352) (lf 131956429406352)) (lf 16846315699) (lf 3309933)))) (node (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 10994736881380318609451) (lf 860268902083624972) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1744981) (lf 828743699055018004) (lf 1744981) (lf 1744981)) (lf 1117027414004498644)) (node (node (lf 95117487743109) (lf 123155772080156) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941189365777) (lf 14966128676) (lf 26941189365777) (lf 26941189365777)) (node (lf 9224371956933029675210) (lf 97859890708516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 141304224653533)) (node (node (lf 712727) (lf 117659287601196) (lf 712727) (lf 712727)) (node (lf 136351858475176) (lf 1098983324385181746) (lf 136351858475176) (lf 136351858475176)) (node (lf 1876069) (lf 7231970447087142141994) (lf 1876069) (lf 1876069)) (lf 3326221)) (node (node (lf 1319063) (lf 131955220676686) (lf 1319063) (lf 1319063)) (node (lf 6912925767) (lf 1098999268176199772) (lf 6912925767) (lf 6912925767)) (node (lf 1080994218402152620) (lf 8707854095871248138296) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3342661))) (node (node (node (lf 4764917767) (lf 9150359758868735950864) (lf 4764917767) (lf 4764917767)) (node (lf 1053944579064422538) (lf 105012756545548) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 134705007206611) (lf 882786895388868628) (lf 134705007206611) (lf 134705007206611)) (lf 9150697582724241866934)) (node (node (lf 9731956875) (lf 6862972514117985091624) (lf 9731956875) (lf 9731956875)) (node (lf 7583703057) (lf 1062954526560845862) (lf 7583703057) (lf 7583703057)) (node (lf 12839492374438441811996) (lf 990893079265738788) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 14093889000144529899614)) (node (node (lf 6107144219) (lf 102266258800686) (lf 6107144219) (lf 6107144219)) (node (lf 103916399583387) (lf 945860937725395004) (lf 103916399583387) (lf 103916399583387)) (node (lf 7047274567) (lf 1062950674377408560) (lf 7047274567) (lf 7047274567)) (lf 3391773)) (node (node (lf 15100813457) (lf 119858981978166) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 747674506507878412) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 9003002015344788996178) (lf 16040911023) (lf 16040911023)) (lf 3277139))) (node (node (node (lf 92368641507460) (lf 123154966773776) (lf 92368641507460) (lf 92368641507460)) (node (lf 59927477755949) (lf 1004406080929234964) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430134471) (lf 7305757411287486660628) (lf 14430134471) (lf 14430134471)) (lf 8389615707)) (node (node (lf 10805715085) (lf 9297996775047603634216) (lf 10805715085) (lf 10805715085)) (node (lf 1089973376620322962) (lf 122606955855914) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1135030266232471708) (lf 1098986069003108388) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 9445859000902036996286)) (node (node (lf 51129237020685) (lf 138550143057966) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860061) (lf 1062957277017636932) (lf 68723570860061) (lf 68723570860061)) (node (lf 108807751488355205487820840) (lf 1098986069003108400) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309863)) (node (node (lf 100617059377319) (lf 117661971955796) (lf 100617059377319) (lf 100617059377319)) (node (lf 13893197967) (lf 8707628891700623392780) (lf 13893197967) (lf 13893197967)) (lf 7852679251) (lf 3162467))) (node (node (node (lf 11476885643) (lf 102265050841116) (lf 11476885643) (lf 11476885643)) (node (lf 26941189349415) (lf 105014500835364) (lf 26941189349415) (lf 26941189349415)) (node (lf 136354475983060) (lf 9002956945263654748180) (lf 136354475983060) (lf 136354475983060)) (lf 68727329366077)) (node (node (lf 14161240211) (lf 100067101294636) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 14966128688) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2105569) (lf 846767993437683750) (lf 2105569) (lf 2105569)) (lf 17248952545)) (node (node (lf 121508719763613) (lf 138550679928886) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564847) (lf 1004418179181199434) (lf 1564847) (lf 1564847)) (node (lf 1941613) (lf 7231970454783723536440) (lf 1941613) (lf 1941613)) (lf 3506487)) (node (node (lf 31339370061863) (lf 8265123242996786741326) (lf 31339370061863) (lf 31339370061863)) (node (lf 12470512453668972429395) (lf 828739304229896204) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 68727597867093) (lf 3457393))))) (node (node (node (node (node (lf 90119) (lf 3277173) (lf 90119) (lf 90119)) (node (lf 57728185999397) (lf 9298239993616737894484) (lf 57728185999397) (lf 57728185999397)) (node (lf 118211795902611) (lf 846753702739410956) (lf 118211795902611) (lf 118211795902611)) (lf 13724936103172250566740)) (node (node (lf 24740957921293) (lf 131951865233436) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142328842320922066958) (lf 105015708942372) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 51133398278219) (lf 1098959680724336660) (lf 51133398278219) (lf 51133398278219)) (lf 114852675792889672121417788)) (node (node (lf 10182981046450943836164) (lf 117659287601196) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515577) (lf 882810542271004722) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 846770192460939306) (lf 876647) (lf 876647)) (lf 3260675)) (node (node (lf 6936696433977169445004) (lf 138550948364346) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 175930450870320) (lf 1098989372571549770) (lf 175930450870320) (lf 175930450870320)) (node (lf 13429788191944845590572) (lf 7748515317645549535288) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3375425))) (node (node (node (lf 4630814725) (lf 6420223621556246741008) (lf 4630814725) (lf 4630814725)) (node (lf 129204361732267) (lf 860285394758287372) (lf 129204361732267) (lf 129204361732267)) (node (lf 46734814781461) (lf 990873288056274964) (lf 46734814781461) (lf 46734814781461)) (lf 7986798647)) (node (node (lf 774698310208405636) (lf 8855446047466539712540) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7583703087) (lf 860285396503117862) (lf 7583703087) (lf 7583703087)) (node (lf 1810525) (lf 115454224236580) (lf 1810525) (lf 1810525)) (lf 139104664395965)) (node (node (lf 12282159239) (lf 138550008840236) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 891817741928415288) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 846774590507466800) (lf 7852630117) (lf 7852630117)) (lf 3522833)) (node (node (lf 1269903) (lf 131955757547606) (lf 1269903) (lf 1269903)) (node (lf 118211393151111) (lf 134155384815720) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211023) (lf 990895279094595644) (lf 7584211023) (lf 7584211023)) (lf 3539273))) (node (node (node (lf 1368199) (lf 9150368766067990708240) (lf 1368199) (lf 1368199)) (node (lf 59926672416811) (lf 122605478903828) (lf 59926672416811) (lf 59926672416811)) (node (lf 14832804037) (lf 81370840170516) (lf 14832804037) (lf 14832804037)) (lf 13872528070710259515448)) (node (node (lf 13892706443) (lf 100066832859176) (lf 13892706443) (lf 13892706443)) (node (lf 1378133375436873746) (lf 860288695306485802) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 121510733455517) (lf 909830483788398628) (lf 121510733455517) (lf 121510733455517)) (lf 2105535)) (node (node (lf 14698127515) (lf 123156980039726) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109979) (lf 1098983325056270396) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911015) (lf 945859281344233520) (lf 16040911015) (lf 16040911015)) (lf 3473695)) (node (node (lf 1315106069458231300) (lf 8855401025763917086774) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 120410416439435) (lf 882782497342259212) (lf 120410416439435) (lf 120410416439435)) (lf 70926084186161) (lf 3440987))) (node (node (node (lf 2885787659) (lf 8855391997673941401616) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723149) (lf 909832138022010900) (lf 59927477723149) (lf 59927477723149)) (node (lf 16577650839) (lf 8707709960891962720276) (lf 16577650839) (lf 16577650839)) (lf 16980599003)) (node (node (lf 3422724115) (lf 136350717116456) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258023) (lf 105015708942384) (lf 65424633258023) (lf 65424633258023)) (node (lf 778319) (lf 990907372917112868) (lf 778319) (lf 778319)) (lf 8658034801)) (node (node (lf 86322065875085) (lf 9150593962542034059310) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021037) (lf 1004413780866187334) (lf 139100906021037) (lf 139100906021037)) (node (lf 7181262891) (lf 111057654333488) (lf 7181262891) (lf 7181262891)) (lf 3326251)) (node (node (lf 100617059360903) (lf 138552693194836) (lf 100617059360903) (lf 100617059360903)) (node (lf 16175079631) (lf 891789696731316236) (lf 16175079631) (lf 16175079631)) (lf 16577896691) (lf 3178857)))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 9298239994716249522262) (lf 1400875) (lf 1400875)) (node (lf 133605361377491) (lf 9002893890470824935436) (lf 133605361377491) (lf 133605361377491)) (lf 139104933028069)) (node (node (lf 9887652997286160605194) (lf 9150404801462079504412) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 855780147877691534) (lf 108864469516324) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510733439131) (lf 91266444738596) (lf 121510733439131) (lf 121510733439131)) (lf 139105067245757)) (node (node (lf 954848892909928580) (lf 100067101294636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639543) (lf 909832140035276850) (lf 8120639543) (lf 8120639543)) (node (lf 1892581) (lf 990885382684278826) (lf 1892581) (lf 1892581)) (lf 3326211)) (node (node (lf 8117414155484147122316) (lf 1785946) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15302557893) (lf 122609640210514) (lf 15302557893) (lf 15302557893)) (node (lf 139104127639725) (lf 9002893914660080746552) (lf 139104127639725) (lf 139104127639725)) (lf 3506497))) (node (node (node (lf 10000375941) (lf 6420241635954756255760) (lf 10000375941) (lf 10000375941)) (node (lf 129205167055019) (lf 1004410478438940684) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045589) (lf 6936723450620822208532) (lf 64327672045589) (lf 64327672045589)) (lf 16712130775)) (node (node (lf 1171471) (lf 94569274638376) (lf 1171471) (lf 1171471)) (node (lf 62125695672361) (lf 882810541465698342) (lf 62125695672361) (lf 62125695672361)) (node (lf 51133398294557) (lf 134148203610148) (lf 51133398294557) (lf 51133398294557)) (lf 9445872513900345000124)) (node (node (lf 3825393685) (lf 8265105209906579554348) (lf 3825393685) (lf 3825393685)) (node (lf 11584825526706189451290) (lf 105015709335608) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 7852564517) (lf 846777889042399280) (lf 7852564517) (lf 7852564517)) (lf 3326229)) (node (node (lf 1564823) (lf 138553498501216) (lf 1564823) (lf 1564823)) (node (lf 126457663250566) (lf 6789068428839538032652) (lf 126457663250566) (lf 126457663250566)) (node (lf 16175194347) (lf 945863680867319876) (lf 16175194347) (lf 16175194347)) (lf 3342667))) (node (node (node (lf 11208417415) (lf 131951059927056) (lf 11208417415) (lf 11208417415)) (node (lf 33538124898317) (lf 1004396185324437524) (lf 33538124898317) (lf 33538124898317)) (node (lf 14295802005) (lf 7231952420594004721684) (lf 14295802005) (lf 14295802005)) (lf 16712130745)) (node (node (lf 7600842263877932630150) (lf 117659019165736) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133603213631667) (lf 891817740988891178) (lf 133603213631667) (lf 133603213631667)) (node (lf 139103322218653) (lf 1062952873400696868) (lf 139103322218653) (lf 139103322218653)) (lf 2056383)) (node (node (lf 14698111115) (lf 102266258800686) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 1004413780731969604) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1108016365720617126) (lf 1098981670956531760) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3195173)) (node (node (lf 30239321546759) (lf 131953878499386) (lf 30239321546759) (lf 30239321546759)) (node (lf 128657491845258) (lf 76972793561100) (lf 128657491845258) (lf 128657491845258)) (lf 13577380161132323242032) (lf 3318163))) (node (node (node (lf 5033517067) (lf 94568469331996) (lf 5033517067) (lf 5033517067)) (node (lf 130304812884109) (lf 990896931314827284) (lf 130304812884109) (lf 130304812884109)) (node (lf 9076798001593970114710) (lf 882786897804951572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846250203)) (node (node (lf 10134659219) (lf 95669054717996) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 108864469516336) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827023) (lf 120953259130916) (lf 1827023) (lf 1827023)) (lf 1056881)) (node (node (lf 121506572230797) (lf 1490998) (lf 121506572230797) (lf 121506572230797)) (node (lf 138551150198956) (lf 1004423676470984774) (lf 138551150198956) (lf 138551150198956)) (node (lf 15906726059) (lf 1098993765584617520) (lf 15906726059) (lf 15906726059)) (lf 3244337)) (node (node (lf 1035923583082487942) (lf 138553095848026) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16107962574) (lf 76972793659404) (lf 16107962574) (lf 16107962574)) (lf 16577880275) (lf 3342697)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 32438747488267) (lf 12818571300) (lf 32438747488267) (lf 32438747488267)) (node (lf 1089988771796639890) (lf 1062926485121990668) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 9298276040563618513108)) (node (node (lf 95117487743115) (lf 116558702215196) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 120959097602084) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003407855819) (lf 846770192460890148) (lf 138003407855819) (lf 138003407855819)) (lf 141304224719085)) (node (node (lf 116558702747780) (lf 7822257251347178405932) (lf 116558702747780) (lf 116558702747780)) (node (lf 8120639529) (lf 105015306682418) (lf 8120639529) (lf 8120639529)) (node (lf 1990887) (lf 6936804527508742930474) (lf 1990887) (lf 1990887)) (lf 3244301)) (node (node (lf 188431) (lf 2064508) (lf 188431) (lf 188431)) (node (lf 125358554259588) (lf 122610311299164) (lf 125358554259588) (lf 125358554259588)) (node (lf 139104127590573) (lf 945857083797553208) (lf 139104127590573) (lf 139104127590573)) (lf 3227973))) (node (node (node (lf 2617368583) (lf 7822194185559232315408) (lf 2617368583) (lf 2617368583)) (node (lf 1053944579064430763) (lf 945860934504169484) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16443416787) (lf 9002776801278559600660) (lf 16443416787) (lf 16443416787)) (lf 16577781975)) (node (node (lf 5301723147) (lf 9150359772062875484200) (lf 5301723147) (lf 5301723147)) (node (lf 3288670225) (lf 945860936248999974) (lf 3288670225) (lf 3288670225)) (node (lf 68725987057693) (lf 882806686598234148) (lf 68725987057693) (lf 68725987057693)) (lf 1056887)) (node (node (lf 18790940692) (lf 9150593961442522431532) (lf 18790940692) (lf 18790940692)) (node (lf 103916399648939) (lf 891817742196850748) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443547845) (lf 945857082320945200) (lf 16443547845) (lf 16443547845)) (lf 3490073)) (node (node (lf 8191210140627507527822) (lf 8855274924974350483510) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 180326886850628) (lf 666609717644263436) (lf 180326886850628) (lf 180326886850628)) (node (lf 16040943823) (lf 1062957271447568452) (lf 16040943823) (lf 16040943823)) (lf 3490127))) (node (node (node (lf 11342585989) (lf 116557896908816) (lf 11342585989) (lf 11342585989)) (node (lf 26941055082509) (lf 1004400583371014164) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 828743702276407316) (lf 1761367) (lf 1761367)) (lf 17249018041)) (node (node (lf 9731956877) (lf 100066832859176) (lf 9731956877) (lf 9731956877)) (node (lf 133053390700723) (lf 990896932791222314) (lf 133053390700723) (lf 133053390700723)) (node (lf 9298167940976811344028) (lf 990899676335603748) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 1958111)) (node (node (lf 15944730714125) (lf 116559910174766) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124077) (lf 1004423676336767044) (lf 4094124077) (lf 4094124077)) (node (lf 66528037642281) (lf 990899676335603760) (lf 66528037642281) (lf 66528037642281)) (lf 3326245)) (node (node (lf 10847144912193109426215) (lf 8043735281518988918842) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12322920488879339913230) (lf 765688905688498188) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 17248952557) (lf 3473761))) (node (node (node (lf 13624254603) (lf 95667980976156) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763674252) (lf 1062954525352886292) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16711950549) (lf 9002920916466635718676) (lf 16711950549) (lf 16711950549)) (lf 2072701)) (node (node (lf 12013723795) (lf 8855220876281263800364) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 120959097602096) (lf 100617327796375) (lf 100617327796375)) (node (lf 193522637217886) (lf 134148204068900) (lf 193522637217886) (lf 193522637217886)) (lf 17249050849)) (node (node (lf 121506840682645) (lf 123157516910646) (lf 121506840682645) (lf 121506840682645)) (node (lf 138551150084252) (lf 1062972120894373958) (lf 138551150084252) (lf 138551150084252)) (node (lf 16846250155) (lf 129749620686896) (lf 16846250155) (lf 16846250155)) (lf 3326259)) (node (node (lf 26940786663461) (lf 136355548954736) (lf 26940786663461) (lf 26940786663461)) (node (lf 131956429406352) (lf 7231952416195958210572) (lf 131956429406352) (lf 131956429406352)) (lf 16309182643) (lf 3342701)))) (node (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 10994736874783114616842) (lf 105012755988492) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 51132995625029) (lf 846758097832935444) (lf 51132995625029) (lf 51132995625029)) (lf 1135041812513980628)) (node (node (lf 95118293082253) (lf 131951865233436) (lf 95118293082253) (lf 95118293082253)) (node (lf 62125695688749) (lf 129755190755364) (lf 62125695688749) (lf 62125695688749)) (node (lf 8191345281055680184474) (lf 101158828245028) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 141304224653501)) (node (node (lf 5838659603) (lf 119858310889516) (lf 5838659603) (lf 5838659603)) (node (lf 16644513974) (lf 1099000916571226162) (lf 16644513974) (lf 16644513974)) (node (lf 7315726437) (lf 7305757423382114566186) (lf 7315726437) (lf 7315726437)) (lf 3375377)) (node (node (lf 1319055) (lf 138552290541646) (lf 1319055) (lf 1319055)) (node (lf 5839052807) (lf 1099000919389798492) (lf 5839052807) (lf 5839052807)) (node (lf 1135039063399415980) (lf 1062950674377801784) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3162439))) (node (node (node (lf 4765048839) (lf 95667175669776) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 122604942589964) (lf 1417261) (lf 1417261)) (node (lf 121510330785941) (lf 891794094777827348) (lf 121510330785941) (lf 121510330785941)) (lf 2039929)) (node (node (lf 9731956871) (lf 95668786282536) (lf 9731956871) (lf 9731956871)) (node (lf 91882494582086001678942224) (lf 1098983323579875366) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709890978005) (lf 101162049536036) (lf 123709890978005) (lf 123709890978005)) (lf 2105595)) (node (node (lf 6107389979) (lf 1425454) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393259) (lf 990896933999181884) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047274535) (lf 1098979471933243440) (lf 7047274535) (lf 7047274535)) (lf 3490077)) (node (node (lf 123156108116112) (lf 123157516910646) (lf 123156108116112) (lf 123156108116112)) (node (lf 1486237360290619402) (lf 765688905285795852) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16040714415) (lf 1098993765584797778) (lf 16040714415) (lf 16040714415)) (lf 3342675))) (node (node (node (lf 11275387012) (lf 131951059927056) (lf 11275387012) (lf 11275387012)) (node (lf 59926672416781) (lf 882810540257738772) (lf 59926672416781) (lf 59926672416781)) (node (lf 16577650899) (lf 7453331363877431509012) (lf 16577650899) (lf 16577650899)) (lf 8389615675)) (node (node (lf 1187981) (lf 113260972589096) (lf 1187981) (lf 1187981)) (node (lf 1499191) (lf 1062954526829281322) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 108858631045156) (lf 1826911) (lf 1826911)) (lf 2105473)) (node (node (lf 51131384569877) (lf 8043735274921919152174) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094009373) (lf 1062972120760156228) (lf 4094009373) (lf 4094009373)) (node (lf 1925227) (lf 990900775847247920) (lf 1925227) (lf 1925227)) (lf 3326247)) (node (node (lf 96218610196615) (lf 119860995244116) (lf 96218610196615) (lf 96218610196615)) (node (lf 16040714439) (lf 801717702841729036) (lf 16040714439) (lf 16040714439)) (lf 7852679219) (lf 3228003))) (node (node (node (lf 13624369291) (lf 1277980) (lf 13624369291) (lf 13624369291)) (node (lf 25841409253391) (lf 122606686879780) (lf 25841409253391) (lf 25841409253391)) (node (lf 16644751572) (lf 990873288862040084) (lf 16644751572) (lf 16644751572)) (lf 68726792364093)) (node (node (lf 14161436819) (lf 102266124582956) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 129755190755376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843361) (lf 91266444820518) (lf 1843361) (lf 1843361)) (lf 1157563659344281824)) (node (node (lf 103914386137229) (lf 1523770) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094107697) (lf 1004423676739420234) (lf 4094107697) (lf 4094107697)) (node (lf 68727060930605) (lf 7305757431078695960632) (lf 68727060930605) (lf 68727060930605)) (lf 3359035)) (node (node (lf 57727649128487) (lf 9298167932724164952142) (lf 57727649128487) (lf 57727649128487)) (node (lf 12470512451469814947858) (lf 8707691942095406694412) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 112434676557187077582389332) (lf 3482023))))) (node (node (node (node (node (lf 155655) (lf 3309941) (lf 155655) (lf 155655)) (node (lf 57728186064937) (lf 8265123247394833252438) (lf 57728186064937) (lf 57728186064937)) (node (lf 133605361361107) (lf 8707709956493916209164) (lf 133605361361107) (lf 133605361361107)) (lf 139104933028083)) (node (node (lf 80999653353768227677749252) (lf 138548935098396) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96218744414351) (lf 105015977410596) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357961242) (lf 9003074038853966594068) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 114852675792886373586534460)) (node (node (lf 117108525670547) (lf 123156845821996) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825655849) (lf 1004410480989077554) (lf 3825655849) (lf 3825655849)) (node (lf 942183) (lf 882798990016774186) (lf 942183) (lf 942183)) (lf 3285391)) (node (node (lf 8117288054694580748428) (lf 1687630) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 175930450837552) (lf 1099000918181838922) (lf 175930450837552) (lf 175930450837552)) (node (lf 13429788193594314358828) (lf 8117450199120411656248) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3408193))) (node (node (node (lf 1155205) (lf 92368640737296) (lf 1155205) (lf 1155205)) (node (lf 102815948431499) (lf 860288693293219852) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327135158293) (lf 81370840072212) (lf 64327135158293) (lf 64327135158293)) (lf 7986667575)) (node (node (lf 774704907479523466) (lf 6420241649148895789096) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 62125695688721) (lf 1004400584578973734) (lf 62125695688721) (lf 62125695688721)) (node (lf 53332555817045) (lf 120952453464100) (lf 53332555817045) (lf 53332555817045)) (lf 139104127525053)) (node (node (lf 14429642887) (lf 9150512896649229615148) (lf 14429642887) (lf 14429642887)) (node (lf 33539064487979) (lf 1004411580903374904) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 882803388063301680) (lf 7315693637) (lf 7315693637)) (lf 3178773)) (node (node (lf 1564827) (lf 123159932829786) (lf 1564827) (lf 1564827)) (node (lf 127007486173319) (lf 1099008064269221996) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584210991) (lf 8707854098070271393852) (lf 7584210991) (lf 7584210991)) (lf 3162443))) (node (node (node (lf 1630343) (lf 1179664) (lf 1630343) (lf 1630343)) (node (lf 33538124898341) (lf 860278798225293332) (lf 33538124898341) (lf 33538124898341)) (node (lf 16443482325) (lf 1062930883168043028) (lf 16443482325) (lf 16443482325)) (lf 13872528070710259417144)) (node (node (lf 11745222791) (lf 102265856147496) (lf 11745222791) (lf 11745222791)) (node (lf 1378164161762451474) (lf 860290894329774122) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 139103053766813) (lf 945859281344233508) (lf 139103053766813) (lf 139103053766813)) (lf 2056439)) (node (node (lf 12550627475) (lf 131953073193006) (lf 12550627475) (lf 12550627475)) (node (lf 138001260044443) (lf 891820491177246788) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577781959) (lf 990895278289027120) (lf 16577781959) (lf 16577781959)) (lf 3490079)) (node (node (lf 1315106069726666756) (lf 8855446061760190873654) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 128657491869899) (lf 891789696731217932) (lf 128657491869899) (lf 128657491869899)) (lf 70926084153393) (lf 3539291))) (node (node (node (lf 5033271307) (lf 8855401004873196158992) (lf 5033271307) (lf 5033271307)) (node (lf 103915460059277) (lf 1004413777510744084) (lf 103915460059277) (lf 103915460059277)) (node (lf 118211661586583) (lf 9002857866071852417044) (lf 118211661586583) (lf 118211661586583)) (lf 16980598971)) (node (node (lf 5570207763) (lf 138549740404776) (lf 5570207763) (lf 5570207763)) (node (lf 11437233557518980268054) (lf 105015977410608) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1843423) (lf 115455700910116) (lf 1843423) (lf 1843423)) (lf 8658034785)) (node (node (lf 103914386186389) (lf 9298167915131978907694) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021021) (lf 945864786217418822) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040960235) (lf 990907372917112880) (lf 16040960235) (lf 16040960235)) (lf 3359023)) (node (node (lf 127005875364007) (lf 119861129461846) (lf 127005875364007) (lf 127005875364007)) (node (lf 15101190289) (lf 909804095509233676) (lf 15101190289) (lf 15101190289)) (lf 16846332147) (lf 3211625)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 32438747504683) (lf 8855446081551400173658) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605092909203) (lf 8707754992490189996044) (lf 133605092909203) (lf 133605092909203)) (lf 139104933028053)) (node (node (lf 9887652997285959254020) (lf 102265050841116) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664260774) (lf 122608834625572) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003542139083) (lf 1062940778772611108) (lf 138003542139083) (lf 138003542139083)) (lf 139105067180253)) (node (node (lf 116558702747794) (lf 7822239236948668891180) (lf 116558702747794) (lf 116558702747794)) (node (lf 466985) (lf 945860937054306354) (lf 466985) (lf 466985)) (node (lf 1925349) (lf 93465468076074) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 8117414157133615890572) (lf 1835104) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14228693124) (lf 1062964973599031378) (lf 14228693124) (lf 14228693124)) (node (lf 139104396091621) (lf 8707755016679445807160) (lf 139104396091621) (lf 139104396091621)) (lf 3522881))) (node (node (node (lf 13221601413) (lf 94567664025616) (lf 13221601413) (lf 13221601413)) (node (lf 129204361715851) (lf 891817738975625228) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327135043605) (lf 9002758786880050085908) (lf 64327135043605) (lf 64327135043605)) (lf 16712130743)) (node (node (lf 1140973575) (lf 7600833269868454576168) (lf 1140973575) (lf 1140973575)) (node (lf 3288702993) (lf 1004410480183771174) (lf 3288702993) (lf 3288702993)) (node (lf 68725718605853) (lf 882803388063301668) (lf 68725718605853) (lf 68725718605853)) (lf 9445872513899808129212)) (node (node (lf 18790662164) (lf 9150548925446248644652) (lf 18790662164) (lf 18790662164)) (node (lf 11585104750433446281258) (lf 1062954527768805432) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 6778560549) (lf 882806686598234160) (lf 6778560549) (lf 6778560549)) (lf 3375385)) (node (node (lf 1826967) (lf 138554572243056) (lf 1826967) (lf 1826967)) (node (lf 126458200121478) (lf 6936642381429482881036) (lf 126458200121478) (lf 126458200121478)) (node (lf 16175194343) (lf 9002956971651933814852) (lf 16175194343) (lf 16175194343)) (lf 3359055))) (node (node (node (lf 13355901063) (lf 138548129792016) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723179) (lf 105013292957716) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443416725) (lf 7305739396888977145876) (lf 16443416725) (lf 16443416725)) (lf 17249018101)) (node (node (lf 1187857) (lf 123156577386536) (lf 1187857) (lf 1187857)) (node (lf 133602945163411) (lf 1004411579963850794) (lf 133602945163411) (lf 133602945163411)) (node (lf 139103053717661) (lf 1098981670956531748) (lf 139103053717661) (lf 139103053717661)) (lf 2023663)) (node (node (lf 14698373275) (lf 7822257252446690033710) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 945863686705791044) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8121032807) (lf 891820483057057840) (lf 8121032807) (lf 8121032807)) (lf 3227941)) (node (node (lf 56628540153895) (lf 136351925076026) (lf 56628540153895) (lf 56628540153895)) (node (lf 1053962173398212746) (lf 1062926485121433612) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 13577380161132323209264) (lf 3375457))) (node (node (node (lf 9597722763) (lf 94568469331996) (lf 9597722763) (lf 9597722763)) (node (lf 103365704237196) (lf 1004423673115541524) (lf 103365704237196) (lf 103365704237196)) (node (lf 15101255893) (lf 9002893894868871446548) (lf 15101255893) (lf 15101255893)) (lf 16846250171)) (node (node (lf 10403094675) (lf 7600842279266732589100) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669491) (lf 122608834625584) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843297) (lf 1062970465587003428) (lf 1843297) (lf 1843297)) (lf 1056865)) (node (node (lf 121508719730843) (lf 116560447045686) (lf 121508719730843) (lf 121508719730843)) (node (lf 138551150198940) (lf 108864469794886) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040943819) (lf 120953259130928) (lf 16040943819) (lf 16040943819)) (lf 3162419)) (node (node (lf 1035927981128999046) (lf 131956428636256) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15034073232) (lf 1062926485121531916) (lf 15034073232) (lf 15034073232)) (lf 16577880243) (lf 3178861)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 58827831894059) (lf 105015977697340) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089990970819895442) (lf 9003074034455920082956) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 1135043461982863588)) (node (node (lf 95118293049483) (lf 117658213859356) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941189365801) (lf 122610311200804) (lf 26941189365801) (lf 26941189365801)) (node (lf 138003407855771) (lf 93465468026916) (lf 138003407855771) (lf 138003407855771)) (lf 141304224719069)) (node (node (lf 1237015) (lf 113261241024556) (lf 1237015) (lf 1237015)) (node (lf 136901614297257) (lf 122607492726834) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990891) (lf 828755796904312874) (lf 1990891) (lf 1990891)) (lf 3260685)) (node (node (lf 1288081172219478030) (lf 119860592590926) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 1630279) (lf 1062970471157170268) (lf 1630279) (lf 1630279)) (node (lf 1135039063399416036) (lf 9002956965054864048184) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3260741))) (node (node (node (lf 4764852231) (lf 8264916043329066860560) (lf 4764852231) (lf 4764852231)) (node (lf 1053937981860438154) (lf 990896930777956364) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14295916693) (lf 828743699055116308) (lf 14295916693) (lf 14295916693)) (lf 16577781943)) (node (node (lf 5301723143) (lf 95668786282536) (lf 5301723143) (lf 5301723143)) (node (lf 7583703081) (lf 1004418176765280294) (lf 7583703081) (lf 7583703081)) (node (lf 68725718556701) (lf 891813885987192868) (lf 68725718556701) (lf 68725718556701)) (lf 1056879)) (node (node (lf 1269787) (lf 9150666019036560490540) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 1004411581171810364) (lf 103916399648923) (lf 103916399648923)) (node (lf 134156258156740) (lf 990893079265738800) (lf 134156258156740) (lf 134156258156740)) (lf 3522841)) (node (node (lf 10805813393) (lf 116560447045686) (lf 10805813393) (lf 10805813393)) (node (lf 22012559430) (lf 8707529812508821061644) (lf 22012559430) (lf 22012559430)) (node (lf 16040943791) (lf 1098986069003403332) (lf 16040943791) (lf 16040943791)) (lf 3539279))) (node (node (node (lf 92368641507460) (lf 117657408552976) (lf 92368641507460) (lf 92368641507460)) (node (lf 59926672416805) (lf 860288693830090772) (lf 59926672416805) (lf 59926672416805)) (node (lf 12618104422856248672278) (lf 9002839851673342902292) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1153058410315284664)) (node (node (lf 9731956877) (lf 7822239234749645635624) (lf 9731956877) (lf 9731956877)) (node (lf 133053122240658) (lf 1004423674591936554) (lf 133053122240658) (lf 133053122240658)) (node (lf 1135030266232520860) (lf 107759119400996) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1958079)) (node (node (lf 51129237069845) (lf 123156980039726) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094124061) (lf 107764958167108) (lf 4094124061) (lf 4094124061)) (node (lf 7584161833) (lf 107759119401008) (lf 7584161833) (lf 7584161833)) (lf 3162407)) (node (node (lf 10847144907794660253702) (lf 116562057658446) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13893198023) (lf 6789167508031340363788) (lf 13893198023) (lf 13893198023)) (lf 140753663541484) (lf 3490145))) (node (node (node (lf 11476787339) (lf 95667980976156) (lf 11476787339) (lf 11476787339)) (node (lf 129754989961356) (lf 1062972117538930708) (lf 129754989961356) (lf 129754989961356)) (node (lf 136354475983060) (lf 8117513229723985657876) (lf 136354475983060) (lf 136354475983060)) (lf 70926889558109)) (node (node (lf 14161207443) (lf 9150368781461153497132) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 122610311200816) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843421) (lf 1099008059235991588) (lf 1843421) (lf 1843421)) (lf 17249018097)) (node (node (lf 103914654638221) (lf 131953610063926) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564859) (lf 1098987173548294214) (lf 1564859) (lf 1564859)) (node (lf 15772246187) (lf 134148204068912) (lf 15772246187) (lf 15772246187)) (lf 3359031)) (node (node (lf 31338833174565) (lf 138554572243056) (lf 31338833174565) (lf 31338833174565)) (node (lf 16107962512) (lf 7305739392490930634764) (lf 16107962512) (lf 16107962512)) (lf 9224480056519836713138) (lf 3285391)))) (node (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 10994736881380184383498) (lf 1004393985764278284) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 64327672045651) (lf 882786895388770324) (lf 64327672045651) (lf 64327672045651)) (lf 1135043461982748884)) (node (node (lf 95118293049477) (lf 136349911810076) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719401) (lf 134153237332004) (lf 3288719401) (lf 3288719401)) (node (lf 9224371956933029675162) (lf 103358119936036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224522429)) (node (node (lf 5838921751) (lf 123156845821996) (lf 5838921751) (lf 5838921751)) (node (lf 136351858475176) (lf 860290895269298232) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852597349) (lf 846770195413827626) (lf 7852597349) (lf 7852597349)) (lf 3440913)) (node (node (lf 1564833) (lf 119860995244116) (lf 1564833) (lf 1564833)) (node (lf 47834057990151) (lf 129755190755432) (lf 47834057990151) (lf 47834057990151)) (node (lf 1135037413930598572) (lf 8117450201319434911804) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3424585))) (node (node (node (lf 9666409167489918418951) (lf 7822203192758487072784) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 26941055131685) (lf 1062954524816015372) (lf 26941055131685) (lf 26941055131685)) (node (lf 134704470319301) (lf 909808493555744788) (lf 134704470319301) (lf 134704470319301)) (lf 66528306077753)) (node (node (lf 11745239183) (lf 7600842277067709333544) (lf 11745239183) (lf 11745239183)) (node (lf 1466419) (lf 1099000915765919782) (lf 1466419) (lf 1466419)) (node (lf 139103322218715) (lf 1062950674377408548) (lf 139103322218715) (lf 139103322218715)) (lf 2105591)) (node (node (lf 10537361555) (lf 113261375242286) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393243) (lf 1004423675799896124) (lf 138001394393243) (lf 138001394393243)) (node (lf 7449927719) (lf 882808885621522480) (lf 7449927719) (lf 7449927719)) (lf 3359007)) (node (node (lf 1315075283132653572) (lf 131953610063926) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1486246156383641610) (lf 76969035464716) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 8855513644349823500462) (lf 9003074072938827055186) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359063))) (node (node (node (lf 11275468934) (lf 136349106503696) (lf 11275468934) (lf 11275468934)) (node (lf 33538124849165) (lf 1004410478975811604) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134423) (lf 7748479269057321205780) (lf 14430134423) (lf 14430134423)) (lf 8255135803)) (node (node (lf 10805715085) (lf 116559507521576) (lf 10805715085) (lf 10805715085)) (node (lf 31339772796967) (lf 1098983323848310826) (lf 31339772796967) (lf 31339772796967)) (node (lf 794719) (lf 1062958370958917668) (lf 794719) (lf 794719)) (lf 8658067577)) (node (node (lf 51131384569869) (lf 8855392014166615818286) (lf 51131384569869) (lf 51131384569869)) (node (lf 8389107757) (lf 1098986074036666436) (lf 8389107757) (lf 8389107757)) (node (lf 7315742795) (lf 108858631045168) (lf 7315742795) (lf 7315742795)) (lf 3162411)) (node (node (lf 127005338443943) (lf 123159530176596) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893165199) (lf 828739301008605196) (lf 13893165199) (lf 13893165199)) (lf 7986896947) (lf 3260771))) (node (node (node (lf 13624500363) (lf 113260167282716) (lf 13624500363) (lf 13624500363)) (node (lf 61026049810471) (lf 105014769303588) (lf 61026049810471) (lf 61026049810471)) (node (lf 16644833494) (lf 8707854076080038838292) (lf 16644833494) (lf 16644833494)) (lf 114852675792889672658419804)) (node (node (lf 7748434236364146507923) (lf 1409068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 134153237332016) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843877) (lf 1062940778772693030) (lf 843877) (lf 843877)) (lf 3162371)) (node (node (lf 121506572181645) (lf 116560715481146) (lf 121506572181645) (lf 121506572181645)) (node (lf 8657543217) (lf 111063493050442) (lf 8657543217) (lf 8657543217)) (node (lf 110016824881924623630630956) (lf 8117414170323392626744) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3391803)) (node (node (lf 57728185999399) (lf 9150666037728258162766) (lf 57728185999399) (lf 57728185999399)) (node (lf 12470512453668838203410) (lf 7231970430594467725324) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 13724936103172250681444) (lf 3506545))))))
set_option maxRecDepth 524288 in
private def p33252 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13823dcc8130f711aee40f86ba8fb7206c35d450b8fbe142a3a4c7dd0a151d1e3ed850a8e8b1f8c28547438fc2142a0cbc747032d1cfe3a281968e231d240cb470d8e86065a384c73f032d00fe388803e80171c3400547058e12002a37fc7050015138637f800a890f1384243445789c6115a22cc4e308b10f5627283d489e3137c2784ed986ee3b62087c4e9021d3ac61bb8eb09ce3152c7384efb8dde0e1a74cc5651d3139ce2fa8e729c6714a47194e39808e38e2705c37b1c153be601783909c070ddc7014ded898e37b240ac03110290a3e1bd828e852b0dec14a43e389da0f8a24dc4e909350bf61bc82fc86030de4180430386f20c0a1a8c37706a10d2e1bb834a86930ddc1a44de180ee3782236c4eb08d90bee1bc82fa85ff0de417f44a389d2128a24fc4e9093d1276274849c894313a42504e2b86f238aa77bc7d30e63203c398429183d207bc2a2829080af0a3406380bf00ad1d063a081969deb145430b4779901e1de2779c04903693bc62d985d69ddf050c0c24eed88920182775c5490cad0e5629983949dd316242c78518876301442a583b09dcf031c061801889e7137c37784f29dcb310c6a3815917d53b8e33284c70d593b861bd80bf1c153b7e1ab813902c136ae2138daa9b5b10bc2138dac9dbb053476dc0bb03693b66333834a984b30946698c1f0842335227ac4df09e93b5e01583929dab16bc2d68518901b203c4064ed389be12cc2794dbb813a06326d9cc811b6610946dd4ed18d7e1b1c3544ecf8282025c0c24ecd8de6164c3554ecb9ab631242128d6c9d93300c5d7842517fd3b1e26f86ef09e6397c1c24ec58aee14621a6c37706991d963c1876491b30c3c18488d89d8703cc20b4ec19d6e3aea75fc4eb09ce11ea75ec2db003208ac0a5834e9d7701140f74eb989d213ac2084eb78a92151436d4eb584b609945df4eb381e61052758c667069930967588c23083a3092758c42b084a339272dc6f31cb53abe014805c850702c4141434f86ee0d3a756c3770cce0d3a755c14303153aa62bb807f04713a9e26683f685270dec1494e9d80ca15840438e9d1d3d3a967528bdb17b209146034bdb9b8e09045ed4ea597aa2f841278bee8433019410c4ea3851e3a862dd85b70a313a7e032821e8ebf09443af4e9d8fce1c4a4bcc309062625e274dc01f1d2d3a66036821e9d2f149c1c5475f8a4e1584032801f043e1d7c1c547998f9a1e62395c7cd0e553a5632983229d2714c435186169d231a94747c4470c313a360ad8e1f1ca21e6c396c7830e593a2e28985150ce53a2628785110ce537a62a58de89d0f169c15380b105013a1637183829d07149433d85849d0339ac37886da9cff13b427583b09cfb0a5403c80cb079539ee036821c9cf3088c11283cc8edf204c3b74e77923e15f44f94e758a32181c2cb4e7381fa1062738c2eb1bd10b3e00c8def059e0bfa737c075079139b627585a1003204fc0da4767903a1d9a39dc8190e7539ae3318e698cc21462055c86f09562472053c0a7001e02aa733c0750795399633284c70d5d398e03a83cc9cc3131c1b486b09cbf1e343ebc7d90fad39761bb866f1cb716b436d4e5989d20ddc33886da9caf00c41c84e558c1e1ab2729c5f501fa0b5a0c7c5e50a3218ac30d418d831a06640c74e378a1638dc2c24e51885e03940824e4f8a460712726c07b0a2608ec725c1470031392606e80a29c8f199c36d4e458de61aa2721c7f10e9d39063df881d0e5d38fe33c85849c7b1a9c2ce4e3b840608fc0e14e398a1a0eb271bc7ef10261f6a71ac679085a180a719c01d04c6071a718c55f0b0138be050816502e206d2716c33b03691fc640487f09c5305dc06d80a08ebf38a43af4e2b8c7204a417f47a78f4e38a640987929c4f17041f84e258f4e204c3a54e238026003c710c0dd00b1387e2958023085e0e2a70ec5f30ce20b6270dc42701ce041270cc52d038d385e0828e158ea21ca63fb87289c27056c0484e1182361884408c1330c8e1cd43ec88109c1f113c0304e0d833a066c14986cf0601382e2d98292822b046431182e90c8e1ddc40e880a821f199424f4061822a0044087405f80c2003402f458785e201340f745838b0e14042c14e099c02042a703c55f0b0938162bb807f0795380e337834a9c0303bc07681b49bff14cc6794dfd86f60a42359c4ed0b7a0f8a358c6b10d7a1aca3aec0030ee11c3e387875c9bef37dc3af479d90261e9a380c7010f3900060008dfb8a7a075a3f3c8130ebd1eee2b0821c8e0f1c1c3dd47038e061f9a40ac44d071d1dc62af83be8eb31d6440a87709bf31e9c6fbc8130fdd1eae40a8758851b0dec146470b8e161eaa6fac759102a1d823abc8130ead1d8e40487629be703cc21b81129be31f54390c7fd0e4116860918127003116762d0850f0b3937be0928121003137b63328145093d37ae05882a301a537a602881ee8c3f014c02a80188c33187c28886189bcf37945ea82631a21379612b8255047e2f6a6f1cbbf195609446484de1850e08ca6efccf7195a09745e84ddd84c6095c5f84ddb81e237662f582d69baf066c0d1818a9bab05040a283cc9ba706740d2818a9ba30bac18e4dcf8a2a0b340f84dcd8d8a1af40a1834c9b97012402681b4908b0a9415d88449b9300b40894dc784ca096c1278bd49b8b093c12d82611921) (ReplayFast.packedGroup 6 0x103e207846ca05f1bdc2eb4f718be63dc2816c65d0d0940ae27b83ee9f5f00647738faea05300840df50278a6a3be2812c60b0c263a82811cdfd052608940ef85188c8318843204f7581723dd2810c6bf0d9e175a80fc6210236116280ec14f0ce2127a341c6e10d05406e05d80bd00313c6678c8386866304e432e8330a03318dc18142e98c4e047c17444578236188422b50178eaa1d1280ac43508d9400e1869002a0270c3408c862305d14046808826304ba32a2808cbed04ae2f32807d00f17be095c5e0500f84c6097464e4bfd97fa095465f500d99e635d412a8c149cef39dc4f7500b895212d443850098cba16943ed5007825211b232dc65b1d6940163108644a00704647f75001827e061207dc0fb01ee06d27ffc40108fd3ff6015805c9ff709746774ff9836a3fde08b81329feb062c755814104713fce08c811b13713fc6007801300b93fbe3738f4e9f0b0ddc0a181b49b9f373c7c24fed84922a027f5cc9f17c209246824fe982e638021c2c333070a1dfc3c34fe780e63f962b682369f070d9c7c14fe382863ac27f0c5eb0c353f7e26681b91d553f7632f87689cf316f477f80cb052639e40ee81df1fb70ebc1f14fd9988605f45f54fd7818e07941494fc59f8a05241694fd58a62185a7e9c2690b393f461f88e878b7a3a1a7e7ceff07e13f360d583029f8b394c7e282d49f9715d411c4fc983220cca7e3c9f1096a227a7e2c5f3093d3f0e01480589f83048417d4fbf851a08ac6f74fbd9cf601627ddc2cb1dcd1ece3d987d49f7304fc08381869f6f03c4169468389e23a8c3414fb58832114a7c4c7af0f7e3e241ea4eb58dc23ad27d9cee7052502b62d180ac9d0f032c1494769841e3a1c3b483328f63005408545d18ba21ec23dbc7110f6d3ec60a481b48ed31dfc3b44faf844637f27d6c1db051e0a3436781ab06013bfe0658efe9f571c6c3cd4fa98d9a1aba7d3c07f046d3e9601783949f4738040884f7386ee3dca7d0c0291cf600627cfcea309e13e76015838e9f371cc43c483869da7013c2318547075d04d608181351da53e6607881109f27089c7c94f978e7a1e327cac1e51f270b2c00c4f91827e050430f4f8f813239b27aec1391eb93e3609f814100313d761ad8f5c9f1704640994f898d7211627c3c0f51f0b0bd416b4efd8aae3bf27c1c1431d5904d677b81349edb169c05887cf0faa1d9c39087e11d0e3db40684f818d7e1b1c3574f7f8b0a3df638d87f49ef71bd433386ae9ef303cc21b81109eef18c436d4f758b560f4a7b9c66b069a3dc62f786da9edf16ac1404f6d84a217327b5c7030e993d8e0a18f628e171c2c3a14f69803e023a7b3c04700b13d96337834e9c7f199425f86ae89bf38fc1ad84de9ec7088479b8f618d920d3a7afc1391ebb19741994f5b8ada08d27acc53507253d5e37784f49eab1a147a9c7df0f0d1e863d087d49ea3076c18081ab1c1517463e08458815b02b40c985d09e9f13d47a6cef702653d2e017838e9e930a3414985b704713d1e3aa879a9e8b1d9c38e4f4387063d0639a81329e7f37bc1804f3d81720f52709c67109451cee2c885188c4b026c04a80188b53047c22c44df8cba04e425a86e109be1f3c3e8877d0e761f7c199833102c2058c34286831c2601942b085dd01ca16043f787e70ede1d1c10e82c70c4a16a43ed4f3b854602c41c28f1901a13cd62d382a51e693ce605f8f37844237f279acf1b1e161732799c13d0cbe0cca798c11703693cbe11d82729e5b08341394f2b808a07b2794c53307193c9e08d81329e4b05142504f238a960eba790ce430b093c1678285cc9e3f053c33884a08d6f040c0b045d1866608346fe45cb8ba21adc2e54f159e2a3c763c687d709e93c6e37683849e331c8c3c64f17817e37f278ac6ef07093c4e0ad8c449e2302fc7804f0f8fc2173a786c66509413c2e3c788009e0b3c1427a47358e6a1e32784c399076d3c1e73d805a9e0b1f5c3ff47258e4a034a781c0bf04423c062d98dfc9dff16f46fe4efd81a61c942e74edd8e0e1e5a75ac4f10d0a3a8e3ef87d09d3b1e343eb84f29d1b1d943a2475f9a76340c697875f17bd39ee0208043036939d638287429cb7065c35d47258e4a200272ac0b301a53946650852b195938fe3708e3b896a13c271ac423187538be2d9828e9c5303f42fa82d89c33003400a81129c271a0c29286849c1b00b471742cf86f20b3a5edc5311ce923661bd8ea2903f094474e481d84b22f6a40dc01b1c2520662928e34902f149471f4115861a0452409c4e91db9203e3318e5a9013098475a4805862623623fec0231d191fee2b28e7a8fef067c70647e3804238623ecc0271c511f360118e508f6b1bc472a47918a4638ea1e9c4e507a51c463c887108f1f1e443c747818f221e0239bc7910e6d1c963c88724832f1f640cb473d8fb21cf23d1c7d90f691c8e3ec87228f071f643d147358fb21cd2005c78300151d563c187548e371e0c38d47758f061dd2382c7cd0e091c663e68718807f1ff401f47e18ffa1fea3d9c7fd0f651e863fe87a08f83203c3e0479f901e1e7a3efc819102d1dfe40c877e8fb720743ed4709903a1c223dfc81d0f7d1ebe40e87ae8efb20743be4777903a1dda3eec7f710091f2e3fb87ca8f9320243e447a990121ea23b6c8090ed91c5640487148e8f204c3a344e19026)) (q (ReplayFast.packedGroup 6 0xfc2873cac921cb09ec57450e386ee0dec2b690b8a1c3098c0e150df890a0f0286ec1c121b7390c2c050d9811e12bc70350d784ae092c56050d5a0d6070a869c0451f8543462f48414a19f0ddc1bd90bca19b05f405450cb89ee0622864c63d0c01431e0328067159242945a550c5838a430e3a990c18f320e2a85ec27704de15b411d50bb886a1052746c5651d1a3a62859c82f054623a2858c37912f142be31e8978a1532e9c2148b96a143144c2cf41b1a14206c4523ca470a4614845444a4796ae14bc54c41b1a14206c452350a78546229a84ac5130b2d4246381855a9ed714c430a85170b2d2dde06e8fc296df1e5c2ee8b2d8fba18020d8c1b1165a2a225b3c30911892cb654c9091215106c684886c50da606c45968b6f16ee2d9c8488379132618fc18e8b24965b3dac1d9909506f225e418e8b2ca12b1b143698b6796ce195a824c37906393dae36286d316ae2d7c5b38b21166b195c576c63f132506c60d8909106f20dec7b5802115da2d1c5ab853b207201145b381f315d207c459081c50a2614543a68703166a1a8c1be8b30966b14c484a4aed9ed606c4848904916de0084298909106f20dec8599039008a2d9c0f98aed03e22c940e285130a2a1d343818b35212b165c30b85c10c7a156a824c0210a620de41bd83b3207201145b381f315f207c459681c50a2a1d4c3cc90950c3a106c1c54f6b836214c484890a7209229845b38f6b15da2c9459ac6a306fa2cd2853c53114e22d9c7b58af9165a4256351837d168141261d98a5d20921a8c5988b6715d20df459050498a623dae1bc837b008a07c428a844f0c392e7e28b861696e7003400a811096cf082481c4b6386f241220d8d0a703622d5c5448b5b21222d1c29d9039041207cc5748b2104ae170c31f81c1159b3dac2ad41b1a14e42445b385dd03622e7c546909116e642bc8588b630ac242945664b9f876606c25b3d0a716ce2a645cf8b15004a41c484a90bb17152d9e84883b3151a2c245b9802520e242545b390bb83e6108c0e287530f323a5a84ac37706f20dec0f481eb002a4252853d0a7217a42ea85fc37706f242fa85ec37706f242f485fcb5f157a2c1285ed09106ee0de41d98b09157a2dda85dc37706f22e8c55e8b14a14f429c5ab81b183622a6285cc073047506c60128b9f0dae1b1481c81f30bae2be412b81c30ea61c643cc8e9708360de41bd804503e2145484886cd034e06c427b8b93085610745388b8b00523b0c079810d0942006402c815300ea033c0488a3a83631b5c0d883ed07ee0f8c06780dd214a28ec56c90b580ca022a856c0dd215713dc1fb50a786f20dec85590b3214e2d7c5ad9039041201140f98ae9164207c412b85c30a1a14540e0874b0e9a1dbc381855b0c7a186c21a8b4f0bc603ac18682c6a14f424485383b316e5429e84890af16c64294853856107662b32853d0b10bb2178c8534b63a1220ecc5b150a7a14e07cc81c50a7804a42cc848837906f601140f8850d0a2642b40e1874f0e9a1fc438190a7216942de1d98aeca16b156c2bf83b30c7a19d45bb8b67086a1852858c02521661d143aa903903e6393a857c3bb216242ba859c37906f614e484f50b18d9a0ddc36b837906f608f485685130af207c40098232a15f157c0129091038e1d3c3f88581214f0ecc85350ad86ee0dec11e8257049608d456050aba1222a24854c3b31519429e2e18aeca14b0ddc1bd90a38aee01fc11d50a1948e411c1bd83790a1a427e02281f0a13b15941df509b80220e4a84cc4e10e96071242ec83d054a217284bc51307952dae5178a6102b62daa84ac51505b5424e27280b9032d389e1e880cf1c4d42461bc837b211f152c02881f0a11b15ac731508b88360e4a844c059210f004c051508580ce1d4c38c808ea1070f5c70250818912398a83fc45b20fb011c1d7507b80da15941e050798b8615fa83bc4f708f141d60a9867506e141ce2f48614a0e30ddc1bc80fd0bea0b6a837c56b0b2d41b627b8480a0d71c54045505b86ee0dec82d50698612244a53dc37706f63d6a523ca4714f5419e0be836aa0a70a8c4a3504d8a3a40ee2e18580957b17ac16a498586ae261255ccf7d011d2ad6032808e955b13dc26d4aa9802e0442552c6750c391c5638a874e954741340e24a47a0a62aa4552903b03e60de455c852315462ab40128e4f0ea21f7418e863d0ca62af42ee8601085e106c2118a47156a41960149054a0c70de4830c6530639417e3508618910f17a4350861c90f721ec1ac8886a0b701cc1194aa39f3a106c0158aa307212aee3a687030e9e1fc429182570b86416a551d03b20a62a8c55c852315522a940f983790a6a14cc55e8abb0bba095c0e087510fba180482ec63d0639416e2c085050ab5416629a8ed6a0af116c759505581e60442829c20b2075414629a844b1dad410e36286d30cad2aa681d81f306ee0de416a8e531f6e17ac55a8a47157a109c010852d038a1d443ee90430c7a0c744bc8aa8a09f071c826c60120831f743a8503b86f24104462837b2075412e33a815306dd412681e831aa07740ec49c504780560e42822c6a306d9410e1bb837905aa17642f58601157941061bc831906122aa281fc5e91d8540f636283790da60c6432b503b853e2a8a81cc37906f640de02281e8a06b19743ed50339e8e070a818c515075a) (ReplayFast.packedGroup 6 0x416c5604a4384f6293a50ac52f004a416c4a6c23d0fe7430c0e3437193120de41b88a53085e2c6c3f9906116011fce529842f163610942158b110a5e00940d881f7038a1d3c3a687f10e061fcc123894d0cea1a8458c895d8ac216124a6c1b10c3218f458a853d0ab6170485647f396362c3c2f48ac31486416c8798b190eeb08f42ae850f142a18721b8c1b106f20dc43ba8425085e10ac3f982df12d91fce521852f004a25744a68261038e1d3c3f887f29487438c56f8ad315aa221e2988886929b2e9c5978b8f15ba17a4329894d21e51fce2af87f292bb257485290f3170a2ca42878517143b194c30d495d95be2b4c5628ad515a217a48408653129b143c30d47f38b0a19d43f98adf158a201e32986188fe7161433a90f30a1e145c30e8aff20762e8a3bac52f004a292c82d90e321e608f453a855d0a1e145c0e3874f0fe23a0c2c28aa514f10dc6193837712f901a63a1837915062a2450e895d150a01a43ba8a4306e210bc8308a9e86e32a1c54481b106ee0dec1b88a7f064e1fca1b8ca8701ca0dc23bac37700d22a1c3a18a83151228744ae8a850eea29fc19381b106f61fce880893a8eeb00b482d90e321e608f42ae850f0a2e1dd436285dd0bc62a7c549844301e63b0c30e8e6502251dd654e8527150e42fc0d886cd0d8a0de41bd85f90cf61aac4a48e3703a625ea1b8d05b047a0dc236cc78f070d10f6374838686e3438c8798a9d0aba149c4a640698e862a0c544895d150a01a45498a1d17160ddc36c837106da0dac0be81831bda290c54a843d153a1a8c846845315221ce6242899e887b008c5c586cd0d8a15ec29386a907161e643f943718eea2872034ca1d0d9a0ddc3628069148600b40be80f306d60dbc089826d088610f43544069943a2e2c0728739100e1fcc54f85dd00d20dc23f9c7f306ee1dd482d836d14fe19d43518a9d0a4e15842c282451501285633a85848eeb06c41338a7f150209ec1bd893c8e73008c50e83770e561e6439c8a9f142a0db41368774942b1a8c3bace9715391ce61bb87cd00d2054c1b543718a56008c1bb86030cea0dc40a98729820a1ca43cb838a80d31774295802306a6287450a81b1047a09b41338a9d14fe2a042b0827b0e722064034879b071501a607281b10e5a1d943ba800b020a086c1638139023201a239cc0232182201a034c7090e72058a005c069006a002a5c5d0ff1526106c1bb8b8b152a060c1b786a5153e10bc52180f31b9143fe21190bfa0c62a7a4aeca1d06ee257485f90ff22062a4c2128a4302fa0dba881d0ff217e0ddc5c5836f03062a5285fd0bf21ff2a1c1be8a80a17f2a0c85f8a9303620b7c1bb837906f62e2c54a818306d6099c49c910114fd2e2e2158a43005a2e2a85fc423083a2a7c3528a948c2b145c30a4df386ee0de44b5835710f12e2e0be8df292bb2a0c0d882df143a2574293852b153a2a7c8718a7f06ee2e2c1938a87215f1a8c136836c97170ddc1bc896a92bb2a0c0d882df06f225bc541895d1486113c54f8b8b086e2a4a5c5c5dd03620b7c1bc80eb058e1dbc40190af0c0125765418a1d01ba28740d882df004e039402c802703622a040fd80230066004c0238a8d0a8207643ad872b12b927560ea8507058d1d0e5c590bf0e8628724aec10502a639224a6c02307161e6c3ca872d0fe204141b0858492530ddc1bd835912991d0e8388a8906ee0de41bd82d31f6e0b5400b8a430bb2145c2f5823b153e29fc87f89290e860db2494ca9f15262a2452184250d9a0ddc36c86c506f61d0c1b581831bda2a5422986a9211a2a4424289d512ba083c494474384da2a742b0910303621d0c29e8a98a2071e6470f50ff86ee145c1bd823b14fe2a4c5448a43084a06c454390ff220309ec54050ff86ee0dec4a0893b08a60d641ab8949099e21d287ec75703ad42fe5c590bf0a562a2285fcb8b06ee0de455e8a9e97170afc5c5852f0a5a42fa87cc1f51445431601290c5038943d600980a4a1df009c84450eb8022005c05150c5a1ea06c2858cedd07f92e2e87e802521ee41c40d88b8b03ee4314534910114f2108c2ed81c50ea21f7485850c583622e2c0fb90fd004a41c41bb8379038a1d443ee90eb218a109487750c5836200940fb90c4a1d710bc87585d92163180431e90b0a1d70ddc1bc82d4971743f487b90eb21fe29c4012907122022e2c5d190f9038944061bb8379157943fe0d881f503e60de418c8ae4a1fb43ac5ab50fb83ea2ba287cc5db084e039c3a587510f721f741fe86010c061b7c70850f786ee0de47db421783a6085c3a350f583ea07dc57250f386ee0dec85c50eb86ee0de47db90eaa1db18fc30050eba1d6286c1bb837905a60054710c0271c4143ae8758025036207e472787530f32387c87650f1804e03747b350ed86ee0de48768abd148143b601281b103f2393c3a9872b21da43c41bb837906f601cc11d851705a943c6838837706f22b4c56f80e7084a17ac08282db02a6004400b8e48a1db00940d881f91c9e41c41bb837921da43be55e8b90a1db06c429e837706f2039c21282d50bb217ac3a587b90e8e0ffc2b0856509062e9c8468b84a1d741c45a78a2b036214f40fc82bf06ee0de41bd82d31f6e0b5485f80e3002e29742ec85170042109c11d8e4f15921d2c3dc874707fe15842b2848316b642345a550e987ae))) (q (q (ReplayFast.packedGroup 6 0x86e07281b104da07545af85dd21f607420eac3772089074e1bb852d0a522d7c8578b5a83972c140d88a5d039a0b7c59080e500422cc40e98a830a02140c2948b5b21c62b24123832720520b240e587730ec6086a0e9cb31160a2974072802108360de43a987510e561f74082815d16a6111c5af831d0a5a177486441cd836243ec072802105862d7c0e68b3103a609f40df41d381ca106c3a587530ede1cac16381050bc605745a7843b16a5073601080e5036209fc0ea406b80d21d0c0d8806b039a2c145158a5d042200840728ac903a60b0487281d4858b005c05242c38a5a17740e282c70ede1d2a160d0fb03610756160874b038a140c27f82c70eb20752160c7570ede27520e9c06903a628ac1088ac90e862c140108a1903620ddc1bc837b05be0b9459082c1058a2d7c329893b0c320c6c4c9832b05861a8c0f986e916b619142948561101607143ed874b0a7e1d1a162c1b104222b24213842d169e2d4c0c182c5047a09b43f18b5b15d21d2c2b081f50fce1d5c3fd821d16960014840848903ae145c208854108b62d1a162c37706d50b060d88a2b04ff084487341d39456074c1bd894083a7084456490e503610746010852d058207120e6c06b00d21d0c0d880250a5e07345128a1b01ca074451081d3144e0b7c0fb81c50e961d5c3b782c70a0e17642f181d9146a00cc01e8a2f06ee0dec22d83af082a144c109c0170475074e0e9842b085e28dc52086a5100d074e3a18a2503a22884072852f004a06c41bb837906f625bc4bf89410586072c0e2874b0eaa074a0e8c0e50426074210bc7090f0907460d8837706f20dec4b7897f03a22502109c0e50a5e0094212842b085e28d451b8a410bd2084c51382158ca63a42109c1b105be07dc0e2874b0eae1dbc3ce82c7058a142428381d503b20854019803d145e116c1d5841107a2120c24483c3146507360e6821314a610ac2178b11077e2c6a109c1cd0426085c13f842b14e109fe0e68213042e09fc5c9842f077e2e8a13fc1b114da0efc53c827f03ea293a13fc42314d214bc01281b1038a0ca43a585050a7215043ce8a6108b60ea41d783d1002a104c241848914ca01b41e14217836207e429e821704fe29b419483bf14f10ca629780250bba108c0e28a690e961d1c2ae85652102299213fc1b10a7a07e42978025085229e48318a5705be07143a587571486075210bc1b103f214bc0128379085610bc0e2874b0eae085c0c18b9b20c206c429e8b2b05be09fc0ea4217836207e42978025038a1d3c3f8874b0eae1f9c3aa837706d606c429e823d04da085c5d38aff0ac209ec3a2821b0586075210bc377077e0dbc5cb8af50cea158483c42138422292c215842f15aa0efc56f41cd839a0844109821685830ddc3a987510e561f7408290750c05085e1bd894112060a6456042138a5e00944a6421184ce416a0e6c1cd03620dec571827b1281073e1d990f11611073616081cd042e14bc01281cf0ee9058e16382c905be0ca40b18f971d09073e11f8afe839b0394297802503620ddc1bd85dd21861f8c0e2823d121e07340e781cb129e08441098e74858314bc0128a950582221e11f8a4e8583243c0d8837706f6245447882c103a308540e842178a5e00941bb8217110e0e2c3cd8755142e08f4125836d0d4629d2443c06d03620dec4438a9301ca2b0c487894103a314bc01281cb03a24262487c37706f20dec4d9894b041e243a549c377215e2c6210bc2170a5e00945868a931706092c3ba4a9386ee42ba10bc88715262c642978025042e071c563c23f15f92b0e2978025152b08f43ba4a938d4609b4549412d81d604b250bc52f004a071a443c24b0d751dd60e38217842e1d2a35dc52f0bbf00943f943bf86ee060c352836e84ff09ec57a412d8bc60ffa035c0690e8601ac5988a29004a14bc2bf87530f32221c5a18e97110e2d0c012852f14b215fc3a787f1084a10bc59d8b450bd204b4563905b0eea43ca096ca59110e2d0c012852f160615fc3a787f1049615842c286750ac2092c2178b45084a2cec2f480250a5e15fc3a787f10e961e743f38755142e06c430e86190a1e194c54a8b41163e2ce429e806d0ff63a64703874504fe0ca419583bf0dc6177c09690930d75221e012852f160629642bf874b21c62b1c10b8425085610bc59d8b3d110e2d12552c6a1153f14c430e421783620ddc1bc837b12de25fc4a082c3042d2a56212842b1676420459e457f836207140fa8ae680d701a43a1819f034e01ac5158a2514360614012852f05c6071c3a587530e5615fa0e9c1b106ee0dec0e9457f81ca06c46f982df144e15fc54a835703620ddc1bd893b03a2138403190ce83a7074c0e8874509c21574031823a952b0de43e69061148115fe1bb837191fa0d5c43642e3847a091c1308a2114f628fa035c0690e860dc40358a5c84fb08f4123905b159101ae3a18b0503620ddc1bd806b15920c9c872893a80d7039401090e321e62d6c2ae850f0a2e14a4541874b0eaa1dbc13e867500d509f60d8837b0c3a2d7c2ee867b0e8a0b1c0e9894880d7008450c852904c22a0c3a5874f0fce1dbc3f8806b159243cc2ae8ae90afe087e2e18b5680d703940d883270ac2086c10f82c9058a15fc13f827d00d6177c2f086ed05c6396a549c5310ad6167a541c1b1038a071c0fa823d048e) (ReplayFast.packedGroup 6 0x265c535843f14be007c1c587930f361e543ce871b0fe20f044fd8710932f157c00587770f3a1fbc4cb89fb84c629124cbc55f0a3a40ec52847cd8bd61cb607882d88e23019c86c470d8d461f8a005c72d147a292c05b800b13f6265c3888b59153614bc3968a3d003e02dc20d87cd0e1a0e2a3e6c0b7088e002a386c72d140e2e54539871116b228f400f879b0e361f340478adb00ce1c32503c0b7089e002a4fdc44f14e5265e3968a3d016e002c0ad844717291f363968a3d0e222d6400f815b156a092454d47c784a22ad47d58e968e5b02dc00584e909da10d42238b8d172a3884549872d09d213b40238b710f8b0e644cb478189d213b4737472d89d213b4541800b016e111c5ca8435171a13ac274848513cd1c4605b844b00151c3656e8b80842f085c1c146ff81ba0fba005c00b16b2178636a86c309ce13b451b83ec890f0f1c287904682af1c1c37f413b883602de27384eb08f1002e5d2800b083602da005c00b004a2a6a05ac65708fd002e5d2852b07161e5c3ee800b0bb618045d2800b016a04041fc83890c7a3afc22984e70bb614ac1c587970fba1e6c39684e91c36180c0a98ac6816b2e9400585db016a14ac1c587970fba29cc0ab863d0c0604ec59c8b9482af2e9400585db016a14ac1c587970fba17f409d8a730cea2e5427384e90892134209dc4850cf22b445c0400b816a2e94295838b0f2e1f743c9876f0f3613ac26e84e9171a39cc58b800b165629ca005c5dd0e5a14ac3e680e50c06180409d85e105920b1c257848706b604643e287c70ef21e04388901300163d7a05acba50a560e2c3cb87dd0f361cb43c9876f09d613a45978b8d1ce62c5c2ee8b43172a2cac53987cd01ca18040ab82c7016a12d430140b589ce13ac26e84e909da281c4fd811f08ae02d43e0870c96872e943cb87dd0f361cb42958b430cea10c427584e91ce62c5c2738a1b09aa29cc0a987cc96872e9427584e91ce62c5c59dc5dd0c052ce62248ebe965f2cbc5d24315862a3842597c52b142b0e2c2ed87970fba139c2758a150c012cae21b8a1a9653011c73f40b7885e108c05b8a729643195c75f4b1b886613a427584131d72144484d4b198ca63afa58ac4eb09da2532587c50d21412c362998ef89607263c43e84ab13192b7e2238ade960314cc222838c9497292c54d4afb88663b5a56fc4e709d2134256ec4e909da01fc2bb83ce95a717ac16c4ad193662e82563c67509ad02de50d8b8c816b02d405b84e0958720343234a959ea61a02549c485150739bc5c04a6989d613a47394a65866a0daa530c02520660e2a52cc3030639295e018844d0221294e27384eb08fd292e12a8afa948702e47b74a378bae28ce299904694630da43574a2f8dda16941c38f0f0f1528961d583a9001a14341c84a2184f6075a3f5c7dd0fd5286e27584e91435287e2f48eb8943703cc2094a1789ce13ac50ac63d08fd275651883b1143d26ce27484ed129f15ac1e3494d808e0eaa343c6e10d0d252e08d86e906263d041c345e18bc21974164491580a23c8a487c6f31c8d221e27e80e107e9206607d90ba90170c9411c47f3807a075a3bbc06721bd1d9628483fe8e7f097c3bb403f807e1cfa150c56500ca09241e087ad0eca1c6c3aa821d01160a840e147e38ada09a42cf47db8ada166a3bbc1591c2e071a3bac56b07951dce28981ec8ee315dc1e6476386d209da3acc4f707d90cae2af831b06561d16033808a8e73195436d470f8902140c37b86da8b0313440a284da8aff134426d853f828a128a281c4810c5a11e21e1c6f109010efe16e82d68657389c2c043298ab2180218dc0670ee10b963bb878507050b8e17581ee85831c3c3a2427d87ce0eb210dc639200d074e287850d07ae0eb400983ca83a30d9c7ef41cf844e052c1a441cd9dba0e2a0e5c1f50385058e20e873880d701a43a1806b0836058c012852f039607340e78a25143628a417180e5038e1d2c3a9876f0e5604140ae8357146e0b2421d85e31469073e29780250836073c861857e839f14bc012841b03a1073629780250836073c0e681d1160507362978025083607345a281d1a1862a0a0e6c1b106ee0dec0e68a59142a292c1938a43127507362ee852f004a06c41bc80e5039a15fc3a587510ede1f74163860105be18f418e8b1e839b03942ee852f004a073454141cf8a5e00945128a1b14520b8c52080e5038e17740e6c74b0ea61d443b7872b0fba0b243e6835b0c05072e0b1806b00d2072c29780250836430c29790c4839701a40b1852f004a01ac20d8743039e289450d80e503a229040e58e15039907462ee80e50a5e00944a681b121f207420e7c06902c601ac20d874303a6086c13e81cf162909f613681d5042206c41bd827d15be2bfc11f827f84f623a213ec0e504da06c42ee81d103ea07e457c421b842214bc0128a4b2186221c0e341d3883614bc01281d30fe608445638adc83a7084429780252186435c0e341cd86ee0de40e381c5047a07cc1b6860f0635072e20d837706f204140a9827c82c701ac20d80690e8606c41bb8379160a28ac52e802101ca073416f8b210396084456481d304362d6c12581c70ea61cac082815302c62d7c13ec36f0c1e0c720b1c0210e862c140728a2b04222b2412581c70ea61cac08287510fba1d2c3b7835303621774301881902c5)) (q (ReplayFast.packedGroup 6 0x134a133c073066a099c16a823303b622a21e7c25715d5055e01f82e102ae2a2a01fc3b3007d0ec627384eb0653293407542e3807e17841d98aae836712143b28776835f0d9c356403f962a06cc59b8a8f035e00fc28682e3019e03744ea8aef000e095400d86770ea61c643d386a30fc642d456742e389ce13b41f741b3962a2a3c27384ed03661bfc4ea41b3962a06bc01f85150a46001c0d980210e7e106c50f8a55084a2d24170c54f149506ce27584e901c6039c20c8a54835f24c40d98b15035d06ce27584e90bb6177452a8e73076106be5478ab1008a24c428f803f0a2606840d781b3000e03ac38989d500520f3c5b287470aca2b3c039801901c603c4577880b076106ce49886c30da206cc59a8a4883672a3c49880211562147c5778203038a1d443ee899714a62d2431e842f0c0106be558851f0e96200c0d78021038a08145248997169210bc19441af90061d2c558851f007e14340758713005207140128b49132e292431f908b0c0100fe5948a8f007e0ec41718a4916521b0c36881af1692292c52841af807e0ec41718a49040a148c5348a55004a07143a98799035e27540578006835f0094291803f076229a452a8b29156201141c580dd084a3f0c3e240af884a0e2a01fcb29156201140d086d5036606bc26e86d1057e114452482ff03de07c40f98a8f15de37f42918add16ca141c4988a1b01ca00840e2874b0ea61dbc38c89e714aa178c16382c910160b844ea825500ce1384047808b027202bc01f480b857e01cc51282670ede1d1c164855d1015286e547852315de07cc15f81a1000e03ac4ea8a1b14aa178c512817d1c1d28960398add16ca1b2c0d48b37069a094c0e0874b0e8e15742af823904d62dd2283ca490d861b442fc8b3488a32ca45588a45151e11445588209008a13ac274852300422bbc10181c50e961dbc28385d90bc6295420c801100b91c4e1018aee88a32ac44fd80ea85c72ca417143bd88a204421d8c4eb09da0ec20d0c53b0a7a14e40d083bd0e262ca455889978056265a2a7c44b16310ef629d853d0a9e0ef420d842f084a24c450f8a54877b068429d853d077a24c42a8c65314a5141e16e82eb1616039416343bd8a9e008c28383bc8a9f14ec29e81a101d60ef45958a25004a295449884230a0f13fc283854f0aa22a8a531d04103890b8e5588209008a0b8a52dc60f06e90ec658583b1154d295627584ed156e0ec45b44a51966a24c2525c44b0d861b4482c8b208343292c0d08a5100420ef2528c3bd0a7a14ec524820509fe07143a9879909fe1b0c27384eb0da211fc23c86570836112c1c587129497139c2758a4b149b113c23c4a4b8d86139c27586d10169292627584ed164e0ec455549d589d613b44ea4a4584123aea51ec5170a22167a1dec4eb09da0ef251bc073046d289632984e709d6113c23b4a1b8886286a1e7c4e909da01d41e747eb8c021fac2ad4a1583020182503c2d706a1279e21a8a1e936710ec50f47c5962a0ecc53147b78e3642d2003c00713661e9e36a86c309ce13b42eb83ec8e2303c40854677803a148c12a82030385001e00380eb016f112405b45fd8a46070a25cc56d04710ef629e853b14fa0ec454742a18dde3a741c340eb877a178452f83b30015001e005800714de299c07582a1077b2c5453142a18766297a0d0c4eb09da14f429d8a490762298a075c4eb09d213b458d8a6b090a03ac53187c513cd03ae27584ed1449001e003844d016d001e38882a100162cac0758521003e001c0d08b7b170e10742ed838b0f261d1c27584ed0a7a14ec55983b116c9068600585210342007c20e87770f4e0e2a0d0c00b16560682003c711054203ac0058b2b000e068658a83b316d103a63db83d2800f0a84003871101d6002c58a83b316c9001e38882a101d6007c0058521083a0e2c3c987b90eae142428280830d86139c27581a103521b442b28485025a0ffc00380e301d22b8458e8aa1005211fc32b89fb02162afc0c581f903b20cd416e82d2823b1efc22c40e98a120a8438880eb083a007c005852107161e4c3dc848507fe03a41fd811d01c61e7403383bd0f2e1f2c3ee879b0e3613740148a170bfa19dc0858153011212e405984f50e121f3a075c0eb16991c4e27584ed0a7a14ec55783b11691055e1018aea81d72d845958b51083e176c005851f00ce1b0c3688a530cae2c545a4853b13f62abc01e8157160e281c075415793f62abc0148067010606840d480f10216054c0c5815705a61c4c503c01d15151c4e16e831700be033c545808903f21c4c3ab81d882af0c9419a8acb1516092474640eb825a03ac0ab49fb8052265e1048933808a0172498c4eb09da2afc1d88b788e231c44438cb2b17111c4615080b700162e74388844d16aa147c20d8a148e23007c2268b54887f00c41ca437384aa2bda150c0b70106002c0d081a90836113c5378a67030e019c3888a77132e0a8421f8a5f0a42007c1c587930f361c6c3aa808f02be296c1b98269149a29443c88a44854329bc04181a10352061c2748a6b090a21c452285230542296c0af8898854300741348a4d05422942438c4e709d221c4498815f2016296c3518932932f113c522825514a104b6242812c86e71a8c3dc879d08360dcc21a8a6b090a1ddc096856514aa0cd4526471180ce106c005851d0abe) (q (ReplayFast.packedGroup 6 0x14f410481f3060a0d4c28d86d70daa09e414d8dfb036a1d5c08b87e50ab6323e3748f42977711141c7499781ba22c614b8b2100ae2b84104850f01420acc0158b3900b222c411b8dc919d922c636b86d50b7a0a6c4438e7a8fb301d405240a19672009c0508b390dae1b5401387d91f791e3e021846c85670ab455b83b3116209745e24297852e0c8a156cbc704ba337a14bc057052e03640708b211cfa194c29b802b132e1e3a14bc0571bfe0a5a14ecc8f04ba2eea14bc29705660a74156882499bb0ac466e4e7d856239f24b1c5bf07ce2e3c4b14e7f829e0d425bdce6f16f6015a73ec2a90532230273ac05103d939be15880569cb7015c723ce471bfe33b2723c2b3053a37fc41e4dc9956e170c5c6cc9904862f3a4e2c25d048a2ef2172c6e905c9210e36486c117190aae08d811913890a6e0d28dc905190a5e14d882b052e210a14dc29b0556230271bc04f08c60eba713c33705b1385670a81ab1f7d385636b86d50d9e06d47dd83029c0f0abc42649638532258a6fac299128d33de5c789aa99db0abc14c884299bb0abc154882a98db31b43bb8c84992f16f41f6405780ae24825d0c475071d207e022804306051b9e37384f480af2c8402b881e916333cc66f83b319b1207e5af88b1174202445a780dd0b862f34067820b0d821b3c32b860d0a6a0db41ba8cd7064a054c6f9801f103e0a2464b4ba195c21b043678cf319be0ecc66c85350cae33da050c16b01411f0608c8f4e83af37d40eb478f80ba1b5c36a80131cf6381c5ac475b8ca614da2e2c4f70d51015e5908b87060a0d4c02b81f304121f046798c8d0b8a1d6c1c483b90f1e1e923adccf315c233742a0803d170e03745e680cf0a6e335c6f982790ca63a440eb8ced0eb61c643cc800310363a6c0a98c27083601823e0cb21170e015c1a985c70aa61f02457c46f1f39015e5d085bd00ae170c57080e119ba22bc70a899716b2265c36b86d50d9e0c647fe8129043639ec181833b1c51015e28786d70daa33cc57080e119be0ecc66c802b132e015a70bc4451e95385674a85369c0f0cec7a44b87970e37fe2de83f09673003c59c4df3854a23b2172c2e52025373e152830911ee076c4894cf78a6e22c41058dcf03b637fc67b863f1bdb0a9447b4dcf9bfe33dc31f9068916332fc2e18cbc915f0adc45888ae8f431e8427a478f8f1e0e0a6e4c33b00f63d2202bc05d00ae004c73d8ac3867608e2458c399116124161c18ac30f11240607a81b48f830c144c98317054a23ec47481190b7a0e0c5c789010f12241c3e08473120a31f63138ba5873211625d0c2a5056e229a5cac4f31cbe2a3a5c7c6ef16e92e3626486a890770aec41d4b8b8aa6264a5c3c2a5057620b25a9c0fb08312c865908b531996096c47f4b85888e1202048c2bb10610236329848080070244001808c97030ac45bdc2a911c52dd678e8a8e96e30aec15b882296cb24845afc2b711592d762e486470ff320343fc4b59817e0a325a9cb2119e51f563ea87e10b912d3e1898992966b0a242df4b21966a2c8412d824515d62ccc64a4b3591fe2cd46664b4580e602925a1c0dd165e2ce60098058966f03d416b48fd92160d6447e4b3595d6090464c8b3380e62cbe06e8b2b804e0292594c1b703092c9e47182a912412c862e18920963b0ecc6004b1b87b2399a58cc11b1e9d2c5e02383ac9617177407282c895df106c30c4aeb95d6096c12c8bce95d72f0c12e8ccc95c30f7471c415781ca055a56fc2890469279e29490dc9033279c40c4adb9d42408a568c2b31ed92b3e2b783cc958f147c87640af804602ba39fc01d0e7d2aee1018aba8cb712a432d4abf809a373a55bd01120192ace3768f34956340e47604aaf86f639f23a3c0f90e8d2aae00e90e0954f00840e2490f86ee243a551c01f07152a862938e0695370d8c7b147bb84a21eea3d3c1250f4d141e31c8506881f18c4207433186b60cc2549c43720ad2a3e3778382950709ac7f34443888640fa53ec4e91bd929de129823f1a3d29ce1b68a6b86ea050c1a845df8a5e10ac2ef47bb80ca1eea533c489079929567a48232822738040894a53894e13ca528c0290221292e2628a4a949b01cc0378dfc8f6713c43d983d494971004524c145093d2896015805894371b3c36485f71da9275602783aa9263068c0cd81869153005409190309017150c1d647c5809606d23d3c1e106011e0608881868eef10a42178c7c8ecb03941d847478352069c389cf7105b11bfe27680c10369153e2a58e6a8a0f10d480344918b6a1462228c07d09220f32194c07304710b8e36086c90d5106862748fb082af1774163403f89ce13ac19482e1007e06845ae8a8b0a46279c5a881570276039c0108267145a1cfc59986a305c60ec21e7c5eb0c2d0ec60108e1703890b8e27384e902a6056c5aa844709a9099e27384ed0dfd068601f82e11516148c4f38b5102ae0b8c0d083b10276039c01083cf03861d2c1338acb08a228b43c08b4d00da13840198e2088a300fc17081571516148c1d8813b0042279c5a883cf03861d4c39580e709ce13ac082815b08f2111c5aa42678042279c5a883cf03861d3c3f887530e561d2c3dc879d01ce2b745a6855f0e8e17642f18b0704ce28b40d9858516aa19d456f42678042279c5a880e709ce13a41338b33020a054c0ae8b55088e) (ReplayFast.packedGroup 6 0x3bdc0974dcf8252373c10d4de59b1e11f2421d0251085373e2fa83029b3b16cc64b492f8aa624ba6c7c1db02522c5c1818d8f043536462de85b307e9363e2fa85189b17009c02e4d17881a134a67bc0570b35337e06681b498fb0d9c3554bd780ee08da5d2c1a308d9047e0818874823b02e408f811c96bb0d7c5c74b278392082a197c65d065d015e47f8057053216cc49e4a8f86262e3a08ec3990c4e0472505c47f080212024ffc6e11e9d2766219846c93930a7c47644018802086a14ecde50539271e02280589203131c7924891866a08d2445c6232069218e2d883ee9047005c00a80cc8f7f1efc41182a9053e20b2411c7bf10460a6441247bf856a0abc853479f82520c0a35ac4a30862136a343cf9f0d0d1746442810313410dfe436810312050aae0ed820a812302445e0823f17ad024612a82431925015e02b8091164d04762e883d480af2d7404880570a621b0436782af023a195c18b830504120dfc23982ab02661cbc3df8e7d0b7a1ad4431885118fa219a35ac5bd055604cc39787bf0d921b0405f81bb0b3a13dc3568d170d6a27645d289e886ff14c436786c10cae0c5c4bb8119060a04cc39887890f3e0dfc7a789aa8f3f0c1454789ee823b2d740488e0716ba024402b85310d921b0467b80bf111606ec2ce879f169e047466f86ac9027051c480834c823b16f41a9881313fe282c08d839902663d0c39786b50239204e1a986e9191e345c0ed82aa8f3f14342de8b170a621b3c3cf846f138e06ec28685bd162e02fc02a80531026045c0d181231122323c4fa49c786260c244e448918a221b24360835306aa0d743568ebd099a0d3444848138a221b5c36a86cf08da03ec30f8813082d222e67b8b5d0122222c02b49b582362692445c50d0b7a2c5c05f85310d9e120423f879f111628444e4830911d70464457488b91160c4c36486c1138e0464647835306be0d7450988eb1149222e36a8313171e22bc8018355022e222c4da81b71f0933de5ae80911be92d7e0db86fe96bb0244490445982361cdc22c490d896a0d845ca48eb899e1ab2048c2b116be024447580570a62143c28686c90d821b3c0dd83e70b7e02fc2ce86ed121a195c18282091b1524361588cf70af6363c2d189230aa62d74311890c9b1f1b040dd86ed017e14c436481db1b17265c68bc6d70daa0d4c14d8f311e851f0e18e820a8e6f1f0c39b813299bf132423e48eb856223aa3c0c01702821e023cfc1db0f3e082a475c2a511d6325c47948eb80ae14c436786c119be195c1828317054a1bb464b87c111d5337e02b857b0b46325c66f479f8f3e2d6267bc3051b9e082a66fce250faa37b222cc11b08b130560d18302981f128424d814908292f4e39a813088b30e6431084589117271c445835d171d2d763728b5c96f712fc250499789ee1ab208ac55302290ab61568838925b0d4c5c749279be624223eac5530fa922c614d81b4877300941c540578a1a22c42de8057132e2dec1dc825304ae095468b892d162e08244938bd3182a301c66f8c0e924f08245ac8055060a143c06d80730652187c0a38e15063a249c67b492d96f6015c1dc8997116224b410548b191620ee268bc2b107712e86700812a97171b5c36a86cf06062b861a081b4925f188c1868646925b0a2406e8de48fab1bac3ea84f4915f1bbc7a743b9877224823d2c0f903690ee64cb88af16f601541dc87a5124f2e843ad47a596f6265c457892d063a14342de8b1704122d6418286cf0f3e2e2c2de8ae1124e24bc08d8f090f4a04ca570c6ed1c22246a496cb7b132e22bc73783b9860a0ee418b8911920e2b8408c88fa877314343678df30b7a2c5c1048df316b21bb418283b9126a154c708892d0f3e2444408c623023220423cfc209043604a418180fd1c5208ac30f43b98dda0c1457084f5022e1f4c3cf8b8b07720e24240847f202a14da570c6eb1e9d22be4cb88af0d9e1b0432b853500ae082c5bd80cf03e6364406e8ae11b160a9468b4d8b8b86363c1d98d8a9b23265c1058df303b60c2447d48af932e015c1058b7b019e07cc287850d169e03745708d9107ce16fc13c8d170b86154c6c7892707660e646c588af125d364610581f3054a1bb468b855311ee24d40ed8f4f0232244a68bc50f0a3636745fd8aab003a1d2c3a987e70e321eec3a28d171b220a247d34e7d96f639be287850d07ce16fa72dcfff0901391e491830b1219373e1898dce9c4b0a9447947a58e6e1e9247ac14f028e105a41cc09110720a8c47a4dc982520c0250ac44914290456372811481230ac40484ced804a071266ed0fd0e951ffe00a80588f071e0c3ff4b878d921b041b386ae96f7391c5bd47f38a821fca5bdcb8712112dc60c182e296cb03e47134b2186c23a1256fc01d00061c540e1499796ca0aa44cb8b64832338941e0416183220582459c42f0d750ace66e8b7111660ad441c4297875a031c14640a19cea01442de880a80af015c0508b21052e2dec72d8053053a143c28686c10d9e082c1448adf0b7e07c419a8e2b075e0acc1f3853501693236240847f086211b25c6c2b11c0d028606e80a1164127160a3861e932f0ac44684963840e07ec64648b1856237d2156c2b119d90a764e28b8c852f015c59082970412265c14e8ab711620c141a9850f0a1a2b841568e6f12c6337e01e80d901c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2412433c02700b1211615d90529083219c422884090cf0a8c15d8960908b0a9443348139026211415189689027211443447d5801a421a3d0d0eb05b11cce36486c11c4917260c584490309073e0e783eb0b910a1605c82848b9303840e785d301b2404422c85c90e66405436b86d5036a0cec76d473384ee025406d80d51025172606e85d304e50b3e1d98c4c839f22bc2b38459059e06ec0e7809d07ce3db47c88597099a0da40c541cf859e06ec45790110f420c1410485c907ce27d40e783531d3603648118a10839f014c02a88af059e404422c87a1060a08242e483e71d3606ec39989f50ace16fc367826f1f7e406482081cf022e260c64747a18ace0f9c3d045c9915e0b3c808820907ce3a6c4c981bb0af6168c3ea80d90b92284636b86d50d9e0c0c0da89651c4d1f56457856708b20b3c808820907ce06ec39985bf1d36264c2bd805500a6168c1378fbf2032172608b85c88e67015404a80d51bde41d22e4c6e502661ccc3f085530b910b3e45785670faa3f9c5a790111ebe28443748f49036e015402986d70daa1b3c17f87a101821bfc7c2896502820b3c16c4a11836e1b5c5088f910dde3fe481f4f5fa0221f5422c8fe7169e22bc7af86e920523d267fc8f48a053082404e856700aa014c36b902904de0da482b8f6d0b2d415e0db90789ebf082404e805500a628443778ff9205209bc1a98f5ea023014c18e90109fcf264c3ea88af08b21ba45a78fe71e92415c849908b0ace1b5c36a86cf06ca03747fc82ff0f4209bc060834101c206d2849c0532021415e18e82090dd2415c845c983171d42062298480a0eb1b5c36a86cf060640340da505780aa014c367836501ba09bc7fc8f9306053f9e3ea8b4f1fce3d2281fc6ff0f4140a60db86cf06063e4c76d4ff9822e3d3a3eac8af0b46264c2bd87d51e913cd6298859692cb1b5c36a80f50f4922be79a845901ba3fe45a78055115e3e444fa9075036e045c81481ab0dae1b546eb818509963e8a457c45901ba3fe40db88af2102415a457cb4f022e22bc7f78f48915f22bc4b24f35969e03747fc8f35207e264c08b86e521160d4c7a1508b89ee375a81fc45901ba41d479a4a318d921b042668a309e6b0fb47fc9081022e40fc7f78f34a10306dc36b90799f221bfa81fc4591ff203040db80dd0dae1b544b286eb1e9e045c37f8f85207d41d61f381bb20af0154139827720ae3b6a834c227010140a61a98c8e9ff3037481483e708b241d47fc4edb8dae1b547ef903b1db53fe681483e71d363db4834907906a6264c80587890e6211641b280dd0376116436b86d504e63f7c81d80bb1ff127160a589c4a0eb0c1483a50798d921b0435586af0992186a83ac2730ae21e82834c0dd20520f9c02a845904ee0dbc82bc6cf04e615c411383350f424106104831d1bde0c0a819c6ed070540a65a7899301ba1164814903306a60d94820504585fe082418150418dae1b5406c80e1204606d481fc273207701ec7ef50338d921b043559031970a1aba814c99301ba116406c80e10dae1b54139827706a60dbc19d81b52047045c6475015825211fa3d0c5bf0a8a082a1dbc7a1076d40466c7820a94b3082452c500d81f2187a409c8130c3d402e374838290271b5c36486d504e2204c7ef500790f624344c24fc79f8e27e27f3cfe7171d0b9e08c82e6a00b186c3544fbf9f263efc7ef49058dd22412801c04d1b1d3ffe36b86d51c113f9e4428361135d3f7e2b8823a9f7f005c16c4fbd8a860ea27b6c50d1ed93eee229847c9f63089c1b74fa78f4e0b3a7cfc27304ee0d8c11d4f6f84ea0d3411d4f6d8a1e16fa7b1c61305c5102e36486cf0bee102c00c4983910a0d5c4c14d8f8dae1b2436a86c11b1d3d7e5c78a109ea715bc1e5496594220a944b24f4993563cd615289449e6301c403781b491631b5c36a8289051622c2716c6d70daa17ec5eb8e2c9d2b003400780cc8097012c1d64e078ae208da6f2c5e90935367603d81b49b1f3adc0f8488b91161e125a1c165015128362b78e6688b323fc14c84589403111c2188a1a88b3116449e49e986263a52322c4a9131917ee2b8823488b316cc02b84591b3a37cc42185b31e6227d42d98f3100ae381c6f988ff062617ec322831d00aa2d0c5fe46458b6e16ec2de86cf1bc917ee15485b311c5116679884590b6627d222cc8ff1e6216cc6ce85bd062617ec3228a0108de1164506464588de0c4c1af86e90b6627a408d8f428bf7015c2d988ff1e620aa447189f70b660c4c37485b70b7616f4367835f1d0a1e244068f350bf619148028623137e363c4f44f358b662782703c5b31e62381c47f4d9d9e6236742d989aa9e630ac447f4f2380ae37ca787c043025515f62be89949e1321ac08188ca9def139481a4ec18c1612026cec4ef1b393afe1228c9497fb403c5fe4ebd8d4618722e2c6c90d82174c2e24eb98d42167a74ec40d0bed3a6e28a85170b7d3a5608d86e906c23d0a0b0c161070523c647882a3106939060818361096e3a140b0c7890f1a1cc439e816088af390422b4e9185fe0bf409281ec90db242c486886c9d1b052c11b4e838d921b3c1668e6f9cde0c0a73ec1a3021d39be0d183509c4b182c3544e158ace166251bc571146d05860b081309c230eb410d4df5854a23c26f9c5670b3512462dc84908c8b1b7c2fd86449bdb) (ReplayFast.packedGroup 6 0x14b453190d6a19b28e4039802d21992e665cc825715ed456e59f825315ed455607380e522a94566005820315ed455e2ee85db22ab2c4c5348b888d0f1b84343515381ce109c280c5db07fd13fe03281d7a2a6140427f81d70439454e0e18cdd0e9614143f3821c99bb33740e151519cea032c893514f828a06e426081889f3313940a18eab031200b47cc514d8c22182428c514b86f616ec36d5149836e02740c55147897e043a89fc14d227d44d60139134a28b179c2f48a48a287053c8a0c671069944e62989138a27f052400c4f559eaa0e0a7cbcf970705384e0a78e128cd319a43368518a27b01f41e6513b808e219a7b3c02b1ecd028e0178075014544e62b58518a26f144c2cd4205840a07120bfc17f1dd944d603a8018a2670814553443f889a10fa1e0c55f0781072e29781caa263181c3068490a25f0de431786da8e77162c39d477180fe1dc2896c3e9017e382c893c051224d44ae3168656858b00441624dcb9b9607c2894cb0d102a061a893c54b07593f2e19e8fcaa24b16cc7059117a22e0a3a891cf7105a9413e296904ea24317c42f686daa23f18c436d85f108d9334e20f8cd299cb108c672511d8a660e4288dc0c31bf9446621c8f28a22f030c11c51158bce179436d51138412017a888c66706a1443e3768f1c9e8318ac3148518870f0e1c0ca8f409f370c247cd8f8aa21b16cc885c593205d3bce2c68ef2a2131bdc77486290c0e195a78ccf1901a51cd639a90ba878b0f141f14efb8de21aa22e7c6b90b9d33f61898efa99f306dc59486a7030d32260c3895f810601aa460c467009e0eba415c82511820a8c415483f92be20fa0ffccf919fa08140ff8c88a00b0ea47de8dbd8a8e1b6a6d6c50f0a2e36b242ec84510b9209615d82a5104936b633190049a0300647738045052531de6de8dad18d91fe60fa82011a0119062a985a70ff2190249bc6e518ed034678c80d08c2b14c430a8598906b20d415d82af125521a643482af126d2196481835512fd20d643282b11069441e2a986468f931f2425d4dbd9b7a36da025c5150095441686f8d551ae610bc62151038856354a67ccd3919f232723fcc7f90b9d440657490b7a16e2be287fcd551ace109462150fd8ae60f1a87dc60f1eeb133c35843858d921af42eb419385320d5410786ed0b4e3dd4140819307093dd63b387851e35290e5218f750f471e8c3b5403f807e002a826c55f04ae413287cc5811652136a879c15b02be30e2789cf1317d9284e2998596941f0a2472848a5941e284c25788a4a1db35bc6ae83b31aa943ae1d98d408b97155c2e54fe397da09246874abf81ea2afa6f1c29d1bc52cd62b88b3499e714bc6794b7b8cca2dea6e7c6391b9d3cf62d58f3c915318c44544aab8a522aaa480c6651201372631c8dc89ceb152c73a4b1b8ade2c6a207c123081d13961b38fe281d313940744bf797f62fdc1d98bf49a6334e469783b31a611e3e023878e99fb33f40fb8ca88143151405050b18bb6039c85850e787ba202a67cc1f919f1437615b90c1854a22f2628c30f18a1379e008801500b9371e6e390c09bc7378c86e8de704922fba872c02b1775427606e82769b8f371c84e50e38ade0f1a84ed09d1786092c5ec509d84c64272870c04710154366238907c92b30a7c4ac4ecb82661cd41c04e51808a39423e4c7c90f2936f66de84251909308e211842f184502260ad81050012022271ad0d91c6a3b2a86fd0df189210a461d50df885a10ac6ad48018a8a07aa2e6c5cd21751b6637686d910012cd62a28b3482c3040c0b048b5916a0c2c45550dd9bc6092c6f3509d84a2099464a45bf8a860f742df4f0b9e36173678585cc80db01b484e46d58dae1b5407d84149a532efc60c815b194d33d65f68d771aae311469487fd1add315e2958cf498a30c4c4724c4d989a315c2118c5099e7149c2908cf29b6b148c294852f1b6939462a281ec9b2f3944296852f1ab536366c6842f084a365a6c6cd8d084e361286cd0d91d9530fe61f8c431876058c62050d9884e10bc6a950d78bb6180a864c5590aae27d2861c2891c0d3c861318f2092c317d44b047158e2a06fa7bfc56104a201947bf808a937f0c244df4d179a2e11e2688cd112185371614e88fe9a2337146888247195543161268dc71a21430e6828d4b0496327a4eec4ab13b9276624089d908fd2236189888ca183301c6908249199942fe07d841298ef154c2e74c6b98ee108c63550bb8dda0e1a857c46d08fd173637685cc9c6b38d46204f1d9e3a3bea782c6eb1e093c563778f149d1b3b647468eb0a14f088c04a8272880b1204202847ea14308840a18363069d426e28882d8a1331b240a3896506a12236184888ca127102430f4407880e136a845c3691cc9421e2b783d9078d41e636b86d50ae208ec81d8077036941d626186a8a0af164c13b44bd897a1282829c2a312914106714821aa07f00f40ec4e3b8892120235bc4b70d6d1b7e36f8e3aa05313243565023a17209c2808c4c11e493fe615189449fcf009c05141cf839e3efe151893c8e671ccc76a41cf839e211a7afc46d08f9257e15d82a312bd20fe43282a5107d3d262b385969de7165428c467f8fbe19fa76dc9650031389e36b86d520063bcc0f84e258416260e01389c692d342e41b7827092c303f420b4905897e1aa2457c6230616)) (q (ReplayFast.packedGroup 6 0x41f23fcc7f912c628e23d9c0471ff904d602390e707d20fac06e80d901c21bdc2eb894d08e23fc44a68b15072e22b42c98135117a237446f88e711c202e42d586e309621eca09ac29f1392118c4ad89570dc612c41878135172a21dc1a98f852179272614f8954915b22b415489c8892b12542294b478b624382468d0c111a12cfe2b385690db522b645e8299115922de7988cde904f209c15188b69663143484a42b596620ad2426c5310bd2187215ac2b510992cc615b82bb104d2c4e1b7826e960b3a8428c856d1bf92b8617a8ae095ef1af42fb4ae98a96165428c854f0bed1cde2b3856d1e2d189e2878b9e845f08bc2db8f168b53189c08d87370b512b5e3f88582959317a420b4aa39b6a33cc66c851d19ad21a6303860d0a310ad615a88d0907721a4158883a952f3a1c7024a89846e08cc2ba834c843b091413d85611bf6001410e49d38ada274a537c2691fc9089628b822494bb0ad414f883c94731fe464581fd19791fe610187f8945729340544a1f8bd244e250cc5b3039d279e13b807304e1274e25c823500ee0a4a4e8c11b0e6e407a4acc0bf052524ee2b6826b065124a6898860d1d01230e3798ef0903b0d4c752881d218920261a9880904a62baa404c8091956097c5f7479f8c721e7a422c66f06a1089611288d888a303ec2448431217e20ac22f851708a110ee21d8844917f0f5c4ea48bb81c2017a3b9c3cd11161dca228c451036922e62b9848f0799229e1eb912691171dc477f83c890e301e41ed83c883a7074c1eb8391001a003c84b83ac908b17a4415c489082d20960ed82928f7736a42178d9e8f57188488347a586120a942e64791a08238aa3bfc50f0a2e18723bdc00f004e3cba3b6c3091f151d8613d87ba8e83056443d473f88522a8a386c37704da419a384c03f22291c162758f7685b73dc416d46478836018488245cf8a22165a204c5310b3505260a484090939171e37287890f1620343f085cf0c8d158e15b910e89bb143428a861c890f08cc03b8d9c87773634626439f8a26145c16c8e9086e7258410d435f86460c02161c56b07990af65d081b484bb1b1c236421fa1ba2564471421991fa0d7c1aa89d0842f148462b42118a1a0eba0e0c37902421e940dfc62f05fd00e67c68184806b3b542eb400195d200d4161800116b61b5c362837b16ae175c2e18946806b2a245748039145606fc1bd837721462d2c0008b5b0abe00d411e821f01d106fe57481b103ea2a22074c52921b62aaa01cc00116b60dec1bb90a31696157c544803915d206c40fa8035047a00045ad82a513cd00e657481b1006a2a240fa8211166208f40008b5b0a5207043a787f106f60ddc8518b4b0abe24a42c2403586ee2ba40008b5b006a416c5158039053e0a941bd823504ba15744f38a8880732ba40008b5b006a416c515825d066100d60008b5b15d22b24161824506610006574837b000200d453d8ac905860904474403580022ba41bb837b006a0b0c2b6826b047628ac544801d036207d411e81bf0ea61c6401c80e902a6075e00b800f021503a6544801d06f60ddc16190a31696019c074808680730dec1bb82c321462d2c033823d14ba05641518086806b2a2411e800106ee0dec01a8ac9214615b41358b4b047628ac0338a2b15d20ddc1bd893b036207d400e81bf007203a60678b3880731d4c38c8357010d00d61a9837706f6083413780830e862c14193893a80032ba459882c905862b240d881c914322d5c0fe800101d208f41368a2b1512082c863801d0cee0c140eb874b0ea61d3c01e8039006a1f9c38c876d168e1fec10c8b4b073e0dcc2c983bb057a021c2e38139042d0eee06790e886e72ba416482c306e60f5c59c8774873f09b45158a89003a431c11e837706f616542c8836f02a621140434373819e0af42e0906e81d32cc40748ae916620b24161837b1592090c474433186f623a2074c3771456419c035400195d206c45ab81fd16620b241618ac906f60004515826d151208fc453400195d206c45ab81fd16620b241618ac901d22d2c12187fb0ec21f9c3d5874b151200043c842c984d229ea074d0c715d206c45ab81fd0a7a28641bb837906f60eec8528ac90586090c45388bb11722a24523801d0f2213fc3a587530e9a00f401c80350fce1c643818b47043a158c16480cf010e0f5c09c80e9117d0b2641588250b26156c461830b0dd2222c80541d7959206c416181f503ad0b0e0d8827b159107167008a5082ab0d143a3411d8b56047209dd0f3175605745f0403b912a279425a89de806f2a5c133915909d213b41648b55006e121c5be403785922d5401b852d20a22e7201bca3905922d5458a8b6d000e04ec8288b9d22ae071400e81c30ea21f743a9872b0e961ee43f3806709ce137427691550e0a1cfc0828603209e00f401d8037167e05543848741032e1f3c3bf877b0dbe404c1618b13066229a474c8b8915ae0ff419a839f13a50b2651c801d038a14bc0e187530f322a8c20d82c9173a287c5c48425000d0b26217842310e229ba0e2cb99059207142988af704a61c3459f41c5838a0b2656b823f15ed07160e28373147107165ce90cd22aa456c8ab823d00e6457458981c50ede0b2419290d6838b0084296874b22b207128aec073047a0cd486bc4b9173143368ad823d14de2bdc12a90cc94c7) (ReplayFast.packedGroup 6 0x139c275847f08f218f420d84490862297c5a880e70016147c300880304ce1ee451683fd0aa2006c1ce84e0800f0b8400382671459001e1708551000e006c01f455180ce0194368403f89d200dc4d982e116a2039c58a8b49007e00f42a88b23001613843a58fdd151502de27480b7006d2d3628a861a96770c5c23f4b2d8a4202ba56ec01704712b2e223861c8f6300343d84883889229420d9c79d0f7206ca25ac883096a458a295ce1f0f261dbc2ee81570a56387c3cb830d1659285e125895c8a0300a408543c18782002428048598a5a2cea368cb4d15ba2b2a365c52100460e2a361cc570a5e3d1c1dc44e989ce263c8af86cb169e1b2c18286c30da213a4307865689d313a48b346cb942e129436584e922be459c4c9892d0f6912a643084a910b1459e4c684a71311459687a9161a2c222848b1c4a91131458625584b513d9457e27384e90c8b19144ca40ab8156247a4eed15f096627728afc899094e22528aec5170a22166a8adc5330b3543d644189ac960f003487a4a698bb617745a88a69160d456631586290d9e1cec8175157882e17a433086aca2ab0ddc27386f50cce150a24ac48f0929454608c8c8e9e0f009c78348118dd2204289cc20b00bd269e073842507f91916322898e9107220c25789a69e771b8c79d51338f3e0c7288dc1191d9541ee329820a9bf325746fc907aa21f0a9478a4c89834e067c6444ebd8a623af23e2c04f0f89441e7d08186a1d33e340c350e380fe15dc11b50dda11a0f342b986aea1b7032400c43ff81ce0ffa19fc33f06dd435e334834702a12d0e33286aa850b16ac142407180e22d0a866c791224e3722863c6cf0d82195a5e9cbd307011c9639289369b7b0da40c64441806203cc22081108a87150c6de4ddfa18e377a6e2ce051116438c88d48178be2122c20c4603851209cc6e24509903619e438b871b0fba1fd43018509102d431e12a8257182d413e01085dd209d41d6087836e8353069c0d441cd883a07320c1c02703051c260d887088f571b943d54e2d8cca41d2102c5230409072e01281ca916322c47164e118806384278ec1471e392e860128ba0904b16cc412473f8a561cfa10bc52f042d3f7629191328113006c0444e2d8ae238b27d3c6331f4d24be374892e9c2314547084c8f8626323a40cc5e91031389e2a28e269f170c347c542e586120b9209ec13d1fb943165ea8247177d38fe37a8e3ea1831e7c23f47b78f6e1eb255ac01f1569425637084f4a0d344441b5506781663c62820c79f08f93e6e3768f9aa07f11d41914ebf9d7e3332816cbc3048632525ecc23f04aa2f6280fc6650d59405e2db8294a0271ba478c4f898372132c0c34f7787323e227a2c10310f936a66d48f569e5f2a5c5ac4f1d85960d42711c45b12293836324864f0db52dde5bb80dd1c46010c0208e0c9e0b174c2ea91149b2710ac2128d929dfb14bc2908ca89ddf18ac2a64ee5833a06940c38189013e0db2766c02b00b504ee09d8ee49d4b128c24e866509b53a66094863919193a560db85c89ce31bdc7784b198dde2c62724c6ef1e3937ee37b86569be344ac23c42839bd63d141414db58d921ab26d4cdf11bd5367631783009b2b199c1b28ecc9b1b1b1c35641618dd20c4c0b04cf39432175a676c4cf08a519063728640989f0ecc61d40918122339a167c2cf189d339e6818c9d04922f7a66fc0bf10490cbe10682bf065d0ae615c8efc99b30c4c590467f8cfe1f4265cc3ed07ee322e06083e298ef1b8c78c41a983521b6a0e6c0250a5e07340964c578a5e33b217ec62f05f93136012842314c5060e0c18e4894c314a42af9017038d27262978a609147272445144ff803a13fa5d0c52f038515062a0903e973f195c36386aa83ff1fe40ff455588f2140c23643158dca155418a4b9d8cba255a2d2c5a51e092e661ad902c9713068c0cd81888d67032c3594b7d95a638a407c810e8b8b1bc42e285d695d3143428a8034940b17c42084a03a2a237f24e4c36110f52616103837d199524a64948ce7040e32e2494c20304023652451c98510f50ede25b889a826b04d445183b691772454743894c914744b402f43b7876e2322405ce8710160a4a39cc69b0d1e1b6a26ac53116090ede15b8b15026a2df48a891270a9602846f489c9122a04a402f804700ba00a4015845b076e11c426a83e71fe23bfc1bd88bb036a228c73886530caa1b6c2ba82390e7216045cc89e091472df4893805f008e362c8a888bb122a37a4094813506f62c540da854b0142272402e80290056116c1db847109aa0f9c6f38e2b114616045698929173206345018353061e2e3a494c30f0776281450148a38de224a489547399d022ba43ad44d59dfe0dec79c822d09aa06d457083470e7206fa26ac3e7036e2e240df83050ca6195436d8e590cce13544d588a3173330941018c7697130b341a185190db61bc4327859d0a6d28161dd88a3940a243445143b793ea2df4893805f07ce27bc3748397076d2df609a80471d0e202c14980bf00bd2db61eb8774826b04d402f4b5ba242105a5abc3631ddd2d2e5a5818496ab0f7c74a4b4b828642f251cc45b08a527262a3863920f9258e3488b0e826b232409a8e7506461fe22acc14b20d10ede2ac83b692af12d475a48e188e6253209ac135043d237637886570c1e11e2456c5470c5a))) (q (q (ReplayFast.packedGroup 6 0x94c12a8c0504820acc05f8cf703be148c12a8253047a0154104911d17e62ffc012859d0cea457426a8c090c7e08141d9875118021f742ff86050bb610bc6018a93175d33de1298255026a30041d98a3317fd333667b8292856709041598fd094533d0427342b3847a28a412d893b04820acc0ed859d014e0b142728bd9a2ba0b5a514c25b0ada0954129823d1452094c12a8c0504822f64743825b0ada08f41fa83b31672300425c8e39162e45542cc4bd984aa094c602825b0ada0954129823d145209045ec81df07120954129823d0766300448a90d320fe3b2464cc83508de0fda5ecc25504a60ecc09a8c0094ef1a545164a29a2b62ffa12dc23f04a6090477f8bd904b638bc8938d1d14ee2c341d98d1a84b7090411e825b1f9e090212dc73719ee3c5a122c2ef0e91090e407859e848328a41218aeb048a090412d8073193132562a88058848b28a41218aeb01ba28a41218aeb047a3334122911519290df6120825b1931090e1be80dd04850df61218a2920d628a4816825906fa08f45de8fe514f601dc03d80e102ca003c88e8bc50ada08d400991070baa174c1f485e122462c3c1d683b3178d448e2b682351fca005c0098e8d101e3ba417786350255441e514902d04b208f45de8fe5001e44745e28a7b00ee01ec07081650ada0ecc8838bc6a05b08f45148bbd1fca01ec03b8013001e29ec070911d02ca330481683e90766330c88fc463075540b6514823d177a3f94007911d198229ec03b807b01c205942b683b3220e330a5ded02d048209645de4243847a090c68fcb39165d090e514823d1a3e28a411e8bc3048642fc64a506b999609645e64d1f8482096485f8bbc950f14340f84a29945203745148257047e094c5438d2100e701cc11e8b2e950f08fc1298a83161a347c68d83b31a3a011c8354a29950e094c12a8c0504a62f6411e825704aa301c7f2807b223e0fa4007911d17fe01dc51480e102ca0ecc60084631299447e129825504ae301c11e8bd91fca003c88e8bff00f601dc2b68a29076630040708165220f38dc286859a950f094c12a8257180e08f485f8bd88f7f07b42a4880f161d0df688380dd0f7e08f488f8aeb1fca01ec03b800f06fa2a1c8838ccb2246082c070911d02ca3304890c3b32242330a891c7bf047a447c5758fe5001e0df409a8cc307664474660511fa20e037412b837d04aa301c1be9107047a1efc7f2800f00ee301488f820b00f628a4070911d02ca2ffc1d98c012243152c71b511f826a30041d9911d17fd441e11e87bf222a08f488387bf217e2baa883c23d0f7e441c88ac0271689441e11e837d0f7e095c12a8c07217f2ce47f247bf8f7e42fc1be8c95048603745e147bfa17e0df464a82431786009c3df89c7938e082a85fc37d17b21efc105804501ba41ae4338bd88f7f0df48358c9506fa090c3df8bc2a0d70df45ec87bf81ba1efa807c4eb03e13fa653480a486fb0df47f45005847a16727fdc4eb0a311efe11e87be9fd33fa4129824104b609646498cbf15062f027f4ccb3047e095c12a8d151b062a0c5f948219092040c4104fdd836e050c0c34fa39cd61aa26eeccad1bba35e25e5cbcb1ff6329a7d0c07d02c93e5e89f849e9f0b069c0cf81869ee701ec8064f7181ea04aa7a3c36f21793cc636684a09e0b2ff47824f078a5a2a9a782d00f1a753b7e80e90a292e30c244b84eb781ea0592740c263007d3426131855f01d106462af81908f53328c684824917c91d2640182d6892f125c0d44727868e08ea383c66502a10416073815b003606cc3938104807f019c01f450ba13a09cc1b7833d19750f06292855f090a176c3a4850b0f521c1c1e04cbb836a1aa41bb836e98372f0465d815b1835392e0a58e4a9cf7048407f4e5f8b4e0a9c49b4e5d802e053470e84a294d729ac1a54cfd8dce397c67e4e438a662c12719c3351c510ee629783b89c1b3b9c14a404d809a01240b24e098bb6269a700c34102c9280e80c8121083102860508a031ce931ae014839c98d331ac7008c7b085231a2700c41d083e31ba635cc6b1901372e8b082a098af01ec0b243c987960f242b9849e96f305947c6839c96ef35d46ac83b321c235823e2cbed17c60ecc8708be4800f001c3e24b69800e3c1a2a1c0070a852d86003910696b7001c5bb4b53800e3c125a8c0071c192d260039122916f001c45b4b3f800e2cfa591c00716b51ce6003873895c3001c57042bd800e0af258ac0071f45121e003848685b7001c16d4451800e1142563c0072295071600381c48383001c0e04ab1800e42fa545c007223d1c4e003871294d3001c7984a5f800e4482516c0072229274600390049367001c6e5490f800e44ba089c0070225203e003890e8e1f001c3874803800e3dc23cbc0071fd11b6e0038f8481f7001c07d46d1800e3e822f0c0071ee515460038e7a89db001c40744eb800e3ada274c0071561139e0038e8089c3001c72e439d800e3822170c0071c0106d600386da82cb001c0da40eb86ae3e5c76f40b7800e44845a94037800e0594704400b8a2a17b418190451e55001e27584e708f2001c00584ed09d625341d98521016e03ac27480370836111c21886cb16f22da43c987970bb61ee43ee8ac7134e274430040078bc2001a133ce431c6100fe719801d20d5001e58a8b49000e2d8453484e9006e) (ReplayFast.packedGroup 6 0xcd40a988251dc2077c52283eb0b8207cc2cf8eb70a3614c4387847f0836114c31e8183107625c41cd825507622ed45d883b317650e6e2958cd119b632bc66b839b0fd514ae2958399130d14ae6588ce10a5630826f8cdf109013f3e281845308ba11fa7b9c4fd08fd3b6e19e836c9d9b16cc1bd858f14513ade29987e29d3b17dc07d8403025537b627e84f708de3afa666ca5f08a532de8b08b9497ef21a4863466f8cde14625e4c6691d392f0e52f8b8d81f61052526c69f0369260e2a183ac8c6718dc31985188ae7130c24d44f9a27e128222cc5730369015e02b8b8c856711c415e40a99bda13d202bc0dd0152015c10581db17862ff212ccf731d6d015e05482b31306014c05f837b015e08f410483170536256436786c900ae16ec2db8ea108b206dc0b28259002e08ac095836d05a621a422f85f684b308f4104895900ae3a8436486cf017e014c02a837b0c3e3b6c07d825888b308f4104895900ae3a842db85bb0d923a1c4c180af06ea0dac434822b05c63b3427c8458930702bc11e8b591e2e077c0ed8a450d92015c75090c70bd6181c539445986f602fc30f80fb00a60154057823d041225641ba86cf00ae16ec2db8ea11db621a42fb42b3815208f422c895903be076c522825b81ba25e45fe42598ca617da121c64b0ca206d20d9c1b30f2502a651980a904b60acc10581dd03b6077c12188671f9d090e11e82590ada0a1c4c18243047a01645e18029107622ec22d8471199902a611e82b304b202bc802820b03be076c02a837b04b61cdc5e48533017e090c34e912b122a02a45e1883a81533c5c06d8a4d12760264054483b856209545fb42b1996a32f41d98cb684b70acc10581db0392096c11e82b11075096e11e825b047a02bc15982591e2e387c10581df017e1cdc12181dd03b60dec80286910d3a1a9c0da80e102ca3f4402a80bf06f608ac7348ebe85670acc5c64fd188ca3b227e7cbc301213e564e9828e9e47082418e828f0c6e18cc76ec56d0a310ace11e820905653b36029805504560cd430f840b115211e2764c37b050e387c25c816510a3005c09542b1815e0d4c15782b110a13afe0b2847d057a04ac07d84529d73119423f4e6986f608e42d08e089c731e5c0b981671525387e19d807b0971382619d81649a431a4434e81b49a3b193432a81b499ef3fc411b42458de609144074ccf9c5611fa666c3bb1069332603b80cc998f372423f4cc5834627142434cc387562c5c2318e4d02c91fae2ee87ea9983187c80d808099331b1436b85d6947305e40dc847f14721202626c9c5069d308e734859e880b10148574c099e82195a602c6ad0d8e300e2a68e6a98032cfc39c859e848b091475842598b7609625ffd0c7205d2f26514859897870ac44df4bbd839206c440182f7167e14625a2cea509a52cce0e481b102ca37bc4d942418de21aaa11fc4fd0aa102be11e80af04822ccc11f4b2d802a3402120c0af048208f401380dd165e2d140378a4d1e023c8a58ec1a5033a0622575c46103692a9e36389a78d7a195a1bec17902da059211fc23f06fa3afa2ecc80f1cb21342159c0bf0e6e333212dc73722b5026605f837b0132050c27286db1f2a01342d08f7084b31b3c360805708b2159c70a88690cad095e2ba8b50815f08fc575825720d609040578259225a2f1c51983b31789096611f8aeb146608fc12b906b048202bc896825919860ecc6604257847e08f45758bbd0ada456c12d8bc5048202bc05f906b06f603841d98bc7026a22ec231825702c9096e11e823f15d6090405780bf0566096c83542b39e460a4a12dc23f04b22bac5198cc1015e038412080bf177a0dec11e83b32242330c0b2813504af01ec4e284b884a7011c893880a84870dec12940af847e02bc12c8bcd15d62ef42b6824106f608f45198bc507662f1c02388bb21ce3f0c22d846117522f2421282571d0e274c71c824307e1095e5e691131782326430285d517a244ac57642538a62135453b8598815f08fc6658aeb146633041d98cc3008e09041298e870756115411f8bbd15d6420c6628ccb178615b411e85211f86116c60e8cc701ce109405787930f7206cc7048cc90566333a129c23f15d6332c12b8cc30766094a12bc23f199601442a5891508aa08fc5758253047e2bac5de856d04ae14642ec8fc320fe30746638b2d1dba269a12bc23f15d614c42998ccf19823f0c83f8c1d198e308c8588e1e84a728cc660423f84a6096c12b823f1a4209540398c06952704ac0b2485185ca2142159c5311d71096e11e825b16660aca302c5311a36167a2ffc1b921950ace12982550bfe09041598e0b034a3a1c12d856d047a449477085b3180a17542f083ef1526163c774904722aa1812549ccf70b3e2ffc71c8b1c8bff0acc12d856d04aa094c120823d180a2a4c8968c010bfe163c1d9904717fd17fe67b85fe9527094c12a8c050406090415985b304b615b41bd8aa70cea1bcc2c78d1b18122a4c0ef8ee914be300c8238c4d17fd346e2c786f316a61a247fd4aa784a60954602824104a6095411e825b0ada33dc5ff8a9303ba077c2918203076630047e1907f122a2ebc6018455154e167c3a585310f7238246044cf78a66167a549c25504a6011409a8ecd0c0b30042ffc3b317fd0ace2ff80dd056517fe12082b3017e096c2b6823d199a)) (q (ReplayFast.packedGroup 6 0x331602b90c485330be41f580dd01c203644a385d30baa0a641048cd1198a11fc3cf812902ca27143a34cd1847a29ec7f64cc5863a0a624b8c0571fd50a6617c80dd04160a640ed89790803015c6968bdf04be327214cc2f901ba251c10581c903620fa489385d50ba60fac029823d12e2078c6278bc7167e06d42cf8cc509020a6423f84011d11331610581c903620364070823d198a32c2627c5890b1e39ac3874971839206c402b823d03e2403c58786671eb625e4673494780ae202464f8be104c6352a29fc6910ad2167a17cc0dd00a60be47f68f110a7e251c02b823d07d625c41828e49131d25c637b820b2056192459f860485f314fc2e9823d1c3e29ec4a386f700a6038406c816505f20c5c1048ee119a23f940da8017073718b409542f9847a14fc70f80d914f603840b28a33128e0fa4857805307d615b437b863d0b8207cc02b820b05f218146f881df03b644ac20d8ecd1ee20af409580e306ea054c6cb8d3112e20e6c1d88c3d988a313c61e453f928e40bc6f183eb0ae208f437b8ef10bf62244703800f1a2e0fa400980171c0a0e1407088b120d60c5c1ba812b08e2044481684d108be14fa835d02f0b5e1bdc7788bff213e41aa68bc5af070a1bdc4348e4506ce431c5dd875b006a286c5008d16928f03744a3500593e227fc4fc4947847a44bc2ea83e900a640147f68b2d22be082406c80e107d60c7423f81290f3e373c4a34fed80ae2b047f68a22a2bf0364070912f0ba617541f583e900a64014788823d0416072489381b112c6078c23f909f025218e4545821b177a05940da8ee91cb627147444963839206c40f88963201d44be8028de2a20f015c6818d3b04a22f7a802d12f220e08247709004a2b7008c60c50058ada08f45eb83eb19a2387c53d85d50ba64012883d107017e209402a912f00ae4474896915592f234c2883c053225e082c11e82f999a229ec2ea85d301c2403c0da82f9220d44be06e912f017e209418e912f017e20944bc8f049fdf264c7f7898ea25f0fac8108c99225e08f423f831d0252452c19a9044a29708d4276836ca26744cc23f512f81ba0fac64c823d1e0a03640708cc502ca11fc0948978a24718cc17f4ac380f62b0a890ce8b1cb611b27e6cfcd1c1533363198302933728b466649778af21462203c40709ad251e5b281648cdf251c4bb899b023a2692335c3510cd619ba88acb3f0b3501c601680708fd70ddc0da84e189c21faa888c66b06a138267048486a20f3f9470f8a7b01760592865c7b11f8537863798de10369427e1058e2b213d42c659c8e06a00b06d40708eb902c90a661bb805501c203641f483eb08fe40144e2808102ca253c75c8e5880af015c14c893ca15f1bdc0298b2ca0d7453423c502d9f22061a815ceeb0cae18bc0f84f8f81263e3a668c57519a140164e285a102c939fe3388e7e9ff72cfc3394fd1825205927b9c6f30bad3c8e2988b530c393b2629886270b313afe0a3816501ea0d4275bca2d1fa9214600988509cd3118423f4de18a860ebc3188ee899a30cf411a4b8194be1052596c98312c60eb2452d161114929a602681e8949b016c5348150936706dc0c344d98a1e0e4214ec4eb136502be22284d880e71a4c526405b81be035c0b24057815e015c5c080731c5e3c442d982a900b6009c14e8cd100523c040ce81a51dfe08f4596837499a31bcc668869109d133462d9837b17fb1624379858f0d221c3e31981b486bf1b1c19c82fe8643144c75d42a980261c3a039c07317020aa477886f70d7e16cc02b832106be015c02f828700ae0aa45c08ef10dee01cc19086f30df60dec057823d01c211fc0948cd102c90c86190880517f90d7e14981ab06bd338626d84d70862384a668c33b06d932c680a8164995f13ec0da42af8de2243a154c057015e0aa434e86911702163c2b6837b0b6606d43198829064632bc414837b0b6606d43198057015e0d4c15788c513263b840e482e49703015c5c041ef86f606d414986330a9207ba5e3c63908fd0aa61548bc6995f13a40ff4bc780ae08f40578e1f06ea0db419e859d161e2f1c02b82ae978f16cc1bd80bf036e3b840b2804d03de0be4522c5d5036920a62d9837b0dee3d040da42af855e20a228dc4eb03dd095612a8bc48307060c66a842d19b5060e215842f19e1015e02b851b1de2060c37d8f111dfe0fba28dc057030638bc0ed81df148a08f428d8f01018602bc1b69109165e25e40484bb5885631a25d9cc69085e36ca596d02b030d146e02b81831c5e077c78081a50b660dec28d86f322223bc44018ee88a37015c0c18e2f047a3c0402480c3033a06947888eff06f602bc28d8374907715a43f5c66b0a31060e02b81830de63bc42c7856d0b660dec0578691036a18cc11e87eb224a37840ef81dd160a1c1425c800f00b2038476447eb815e060c02b86f31de21a8c3538691047a387c11585b30e1e1bcc778858f0ada16cc1bd81b51e82411c79187eb1dc244e23f5c58f0ada1bcc2d9837b036a3d0431981df050e3ba43828f731d7d1c3e0068b2c8a571c1431a85188a37219c02c801120562d820c1c183055e211a12dc517047109565e383b31799060e02b85b3017e3b8441281df148a060c817825a830702fc02b80af047a0dd40db805506da08b41158e6911760fa41bd85b31a0203ec3cb80e3067a) (q (ReplayFast.packedGroup 6 0x37a475d850d208e34c41588203132622bc4b64403900a2e3c467428583de16442c584930fa20dbc13784031dc237a475d83e91c0a16cc1bd85d50f9e045c0d1898f050a3d32201c7d106de07bc201800f21791f460f78829206e344c0228ebb1e223abc28a85490fa120a60f7803b1dc207fc4678ff1125a42f23e8c2690baa286c59441519fe2379c02e847f0aa21e3c72d81508f9f11fc29586c72241100e0f790370926174c02e847f0902011c8b1873b0c62100c3c7449383de1bdc24985d71de216b43e7809d12d11f3e37b85d71de207bc1398ff11fbd124e06e81ef00762d0c07080d90b161bdc2c8836f181217e4137820d0af63fc46f38e0f217a433c4148f230cb2124c2388a93026e21ec451898f0dde3d5c3e787d10efa1f7c199868111b521ee4c7836f10f6228c78a89858402261243dc36f171e21ec60d813b040636640af8bfa935b26b47914b438076179e0db85d307d207bc2c8858b0dee3fc46f38f4118122d0c36685e71e46286c2238b60968706d40d481ad109a26b6223844f1365213654f884d08f2145458b846c93033fc485e4147828e189201dc3eb00751d9e4d6898106b21d9a54ac89b14db040c4c4403b8076263a500c1b721d1243616988a905a921fe8c781ee8ecf1b8c7aa475b938a36ca279c6e3152a3a1226dc9bd22a227c2206c6b11686134a14cc6690bed00ee0f7803b0b260c6418e910b0d92194c14c836905c63654277805501b203845dd89650eb628042064213a2c2084c279403b81ba3fec0f7803b04ed084e3e7876704250a1627784a522f2458201dc03b0639084e109890d1329084e43a828510fd00ee2e983e90c9a0c6437b81ef0b223fec27783050412014c02a8a3301b203841378ee104263fac238806109b600ec5368cc3232201ec7fb4a6d80d62cf453683770e813fde238803b09e61f4c39883051fee05927f5c6f7129a3bbc5c787eb1145084e0f7858b1f222ca40c585c91fd6084c44142d1844e0d34168861e9e9b3d342795007a00e2e3a4bbced512ed464602a861f0b4203ec236518f9e2209a47784ffb860a24b20a4c4a522c2052401d4db380f608ea6d5cdb3176636ac634403b89de00ea35ac34304dd19fe35a84d6896703ec591403b807612c425988a08927135c26d84931ff513c6370867f09e146360ed8ee0a0631bcc818518b8b1e1bcc7748e6b0e0946263188403035a11b268dd1871a36082a8c3c6f3193240845748bff09da21a268dc1c903621bcc2c785891a3630228c2c3131245460e07080d902c90be637981c903620be2295c52b0369460637b8ae8a06340c414c517f86b62e724b2c96505a52b9657281f51509459e64f86bb1a7d41a6437836112493f4619c87129eef0de4267816f1fa211e250dc1451eed10362e986530dee3e7423c875b09a600d42068a1a9ff711c4549486d90da247a0f7c1ef11fd24d672489348e5f02e43974feb8bb23aaa7eec6c90d5d3dde0d381a902863fea397c11b02663ddc39749139e2a247a188d06906e90c1e18883071225276623f863913b13d8e31c847699ef18cc2a6410d8052379c08648ab861222aa399cf630e651efe0d884ea8677392448342459fba0db20f7c0dd1fd60cec2c786f322ce25c42b68245047a174c06c8cf7008a45fc33381ef0f7d45fe7f884b899ef459c4b8833b0ada091411e8ee119ed3fae19d916712e215b46688245047a0fac2ea85d301c203642cf8b0f0a6233dc7f88ee104723aec7f5847f121e0d1c553858702c945f60c5818d00523e328bdd13f09393cc60d38f30820b1084082435586aa0d7444751799cb612728bbc49521190d2e1a781470e920d2a8bac12913aa0bc477751738ce2457a0a6c14d029619ca8b8c3791bde00640b280f9060545be2b5877522d645b64288164a2d744fc89e5169802e1dd2121cacd1c9d075629881d50485235e18488d6848714fc1214a938aa22a4a8b3c35300ae0fac7f649eb9e2a277a4eec9dd13d6277c256889a9753008c5d451638c6a15328afc4a1094610c420a514b82363b2a897c11b191d344e2d98e50839b34bc6998d371a4634d40e68c9c97e32fc465682491a253a661bb81649b07015c5f18ca10492341a68ac8690d55092e68a8cb30496360a68cce9908fd091e68c82471b05447e2ba8234a1fb0a844c7506b8aea06d219dc0dd1bc60cec37b8245047a3bc483550eb8a6a0e42862c01303d142be1198851090d427e003911f02c92746553912b13a141ae7f88e070bad40b602b8a2315fa098c5404cc78646331a80ace7f21f93fb678a898e9fd70de4094863902ca0d1c0da4dc786f2371a547c993151e233a6e3c1291c0238aa40ec81d1b8d3b3671589788677038406c80dd07d609144a38de31fd60ddc19d816506463b347824feb81ba378c4a3823d204232641b688c322953b3680a880485f3078c62742998de61aaa122c0dd0532015402982f9047a251c4b88cd10ada3b3418b82091dc22f5c7f28f5b002e01ec1f586f700ae08f407085d314660594122812b0b3e18b423885310bb20444755813b0c8e2252766c20b05f2251c02b83e91466449c68b8ecd194732a465183b319413b3602b825f17cb2fb45f183b317c9345e6a490eb1a7d339e1ae887c998b015c56082471501324602b8c9d048e340a4b8c05712e2331412f824d1921) (ReplayFast.packedGroup 6 0x22a66be8d81076635ea43fcdb7085a36c243dc5310d2a4452426c50d226d0a4681c8045206e02fc14841059a6a2f7c6998d37020a30da2e7c5170b9d209e6ab86bb1951204601d805e900b21f44be899506b61efa3e3c2eb1006084a3dfc87d131e255c4ca47a593162c644c747678c962cfc8a6472f8336061235acddf1bb915f6189881089ff092427f43718afa23fa1aac35506e1002e2fa800a8d0714a450b42258a1e08922f3c01f0f8d161e02b8d1083ef07dc40241cb80ae072a278c2691c3d122624484390a1e0f3400b8511082d13b60e487be8927169c3d2440386ce3e62151c03b07d90a0e151828287d70de457040e984c603a21f4cc19186209245d5429f80ae23fa109c5910e763b542a641ef932a25f44c78b9d10f907b652e882682ab015c60c8c4704c62eaa0a6cd5b1a4e32848278c3a80770fac01d4125861e2d9a06dc81f22e100ee0f7803b029a036c35a862f024a164c1bc84ed0dee3bc41c285d70b5e34541b2881f0ef60172092c12500761ad431780db0dee05341bc81ef07d2174c4878213053e07b428a815522ea460a0aac81f1b16286c19f8155130107b614f8213060a00ec0a680db0d6a0494317881f1b161bdc2e9890f0cb203847f881ef0b22379c2c5857b06f2124c0f690bd06060d4c1b781a3171e2d842528766853f084c182803b029a036c35a81250c5e207c6c580d90dee174c48786591fe207bc07085911bce15ec1bc8f031e223b8489681e710fe2c142c38a8b2306435c8be84a50ece2c644c542138076053406d86b5024a18bc40f8d8b01b21bdc2e9890f0cb23fc40f7858b07d20f2c0708591208e15ec1bc8dfb1c56179c17f82fd080611e42fc8819088e068c0e4914d093a22bc341835304de08342788213119e0a7c69844f186a621348b084f111ce261487646838d0632dc27989fd14121cbc4b34683909a45843418994824b00ec35a862f01b61bdc0a681ef07d20e1477885d70b5e16b474888a9024a068c06e805d1fe23dbc3bd8f5306a60d8c43d48a98c5e3944181487b8cfe12841828cb7131d213618788ce8d6b036c0a6803b0646333a0aac34704dd036e06e81550dee036c0a681ef1de2175c2d68ff109ab09cc0a8823a873f10845da8dae82ab0fa40aa41e59a5e1aec64e41558076053442680db204207bc0aa8095013637bc1bc805b060203e431281e5073e1354138439f81f20d041cf8db289ab055442681ef013600ec04a8def06f2016c19b84d482ab036c01d81ef109a13540a8c273066a09da06dc03b06f207bc2c580db0dee1ad404a809b1bde164431985d300b605540da40db83de00ec1bc86b5012a026c6f785910b1618cc0a683230602036c06a804502a2059235ac3e903de00ec35a858b10f616443198dfb0bd61bdc76a890f029a0de445485eb03de164c19c8b65135a0dba457c1e71c1521ee43d81ef0b2200ec2c58633029a0de42ea85d3036a22a66f3826f06861c4a14fc29f128921ee0f786b50b2200ec2c586330b260de443d836f059a0ce476a8a4490f70d8c26a46b5915200ec42686f705d63b840f7858b0b260de42e98803121e21ec35a8e290ce6397485e48a9909a1bdc0a6803b06f2379c2e98fd1121d21360a683228d0f17d447a8e28829b03740a644db894a43f20a6c05500a60534104803b062e46340f7847f0f3e1a1c1378f93217a005c1f484db05b11a1e01d8379029a0c5c23f812903de21342c98687230521ee3ba894f002e3872426c03b029a0c5c1bc81ef20420824029805501c20364139917100f632c2275cc8f2009136e23f8e1109011356866847e829b00ec0a681ef0416078c39d85910b1618cc1bc85d50ba62d4c4018dfb199d053606e814c82a303e4312414d8076014c02a81510dee40bc5748bff0b5a45340a6847882a30154029803b08fe05360f78e2b04e60fa47c990cc8077054402981ef029a164c37984d5007625e477885d709d628645a38d30829b03740a684d512f2136a343cf91138a0dba26dc4d503de09dc1a98b8f09b513ae8238a87041505360a884d503de16440a68f110b6602fc1118adb00aa34041f488a908fd05360a884d508fe00ec06c80e10baa07bc029858b0416072484781f1036214542a484eb232205340b2811712f23fba26ac151007607bc37b91591bf62134343837b017e3b847788b5303be1352426c593230d1a1e06e815100761a1c37b8ae900a607c4105468783de162c0a8803b22b237ec1f4805300aa174c07080d9109a11c48a6844f088e2534874854d0392263c37b81ef007645640d881b50cb2015402983e922de162c2bd8dfb0bf21a1c137875b1526052427889948d0f0d4c1b78e5922c21a1c4ca484d909a06b479145738b5a16bc5fb428586ca08ea0a8c1ef050a164c379803b0bae326481083850b5a16bc0a88bf71636037c0f7809b012a02742c99031090211fc1b285a110f6439c22d80150ae6293243dc47f0902323423684351c89054601d82850de607bc2c985d70b5a16bc5fb902119323bc4070905706ca0da43bd8150905345ac0b2474581f205920fdc7451efa38c20fbc1b103ee07ec540480595ca06c2142c1ef050a3c0c01d90370fa307fc46447cf802e052c50344938dee3d043f544038dee27444a684711e450a1606e803b092620140f78285100a09dc1a9840303fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc572800d1fe20fb406c8135218e0f8c3b9876701c211c446e8dfd102e3ce41b7909d0af60ac43fc820186de081c1008c2719961d0412a42b186de0ac446688a9059e080c3a08bfa8ecf05143b34817821a0fac0a791430ece0dd23fcc8c710d6233a39bcff10c6a1954329803f10220c641f687370f4b3a1c10f4791a17a0d04137473786f204d410f8eff0d66146c24a888a8db312441f146358c6a0c8c408803f09ee314402b88e303ca32f231ac03f026a017c191847f0db21cdc40883ed0f2218d43d242cf859e315231aceff1d0e1acc75d87710c6a396c2618e7d08d91e461918811007e04d402f86d907da11fc39b86fd0f221e9681b87f911a11e4674386b313be3aec274850d0a2a185c24a473781c203641bc8e2b0252086c39b85f523062d941374767898a26ca39bcdc70f211b6614f803e891b079c77741b384e62e7413b403f9fe200fa0a5c30302962b4a01fc03f1bce140402f80d901c200a402e80430db624cc0d9848d1b3a3edc088804708ea10dc227888310222a9c863903d14920aa42a8816707da28641f182c3103a09d40928910891b209c0d9c03f0052379c08888830a02017c06c80e100ba010c36d8047126620441918319207e18bc32a881f13a21d1c396814502ce1b2428b85110f6a2a1c2cb82731bc623f4489403f836600fc0158ffd1266010c24681ff1b3a29345b38e49119d18765b388cc891b0c1401f81b31f3a111423a864d0caa0c6401f8ffd008606cc82385350a22379c01589331466017c07080d906f2207c06d855105b22d9443f86db068a053c355813b1b9621ca228c68d0c3900fe24684510366194c01f45639876107462040a186f204a46e48e2b23062b4c34383410142086a246c7a5091a262488290df09ee158a2e5ca670a2e20aa2b1c12521f9123622887a50366017c01f8811060a12341f384f7220a237c4f089d70aae28ba246c655060a18bc1bc80e101b2204423c81292306158c71a9105096612342c086c909a63ddc35544518366017c22886530c9e14c42bd87a501b220443bf86070d12172c27488f503fe22f22e5c77f0d121d9c5ed84ed0fa10a461488b5888a31cdc2bd87a50366017c07080d91022205c2e58e35220a13dc3ac847908b6431c880845107c5172e46589a111aa1b642e548178e6e0c62259c49709651cde0d9862f1bce1e9402f80d91022205c55390c70cae0abc37c8b310b3a11e46e48e2b0e6e3cac2cb8f372135205e1bc8de70f4a06cc02f80e101b2204432a8aa31c6a441440b84f70eb2114435983e308f2394409489d90f3d2a8e3d2898893b31a1c8c1498187da2cc48378f4911cb41f41f1403f903600fa06dc0e101b20de431780db23062d9416c834104e91e960d9847108ea1e9440dc30f11910c7e238898a836706cc7ce81b31022017c067848109ee097c18f88e31aae31146b7842b10350c7e30c86a3031a2ec212fd105131106ce12f905103660c7c413c81111c6314469c41b384be106c408805f019e111c0d988e310372a8c4738d5717da2adc6228d6f07163eac40d41b384be10d422388e70836204402f88e511c6355c5f68ca9188a35946b78d690a5e0e2c07381b28f6737642f5839981f203d474c82d484bf204412f802b12660e6418f81ff1326238c462830d1a710e6612f8ffd00861ecc408805f0866276410d83e711c6262c4c383991abd097e12f841b1022238c55b882684bf204412f48e592520b0c4c0877484bf106c4718bed1952209c11e825f049238f468784531c662ea2471d0c911c6154c4724bb1919221f48648f131add2ea646490c919e92d5e22c83cc8bcf179c681487f9bc60cd44a347778de2195a2b7cc6d0eee21fa22cc56f08b1235e11e88d693a30de44e84509885a1422473c8e70046007c5d54b198ca6234e3138f3490d7234c8bf886a941f06dc5ab49df9d760a4427482211d1523364668b19119d158e4ef88df0ac627824fdd0c7154e0abc09249d193f62744181477f8efe3cd228dc045141e243c28d4b9d84420dba4e8c02913a21c425b7c15105b12d0e3508ec88ecf0de43178b3e8ca319443b34a459b2e291239bc5130e6e3caa582c59518112ba6743875895170094545477798da1ddc2158dc0935b1bc4604498187ce282a494c3d7212e2c5a387c6f10d5910ee1bc870e8643450c3b8429b8402081c4d6892883cb362462a85df1b31071e06c80e12306382456183210535043677f8ea90d6500fe6978bdf003e34ec293805f019e379c78281e5193a106c0e3803f0ea634cc38c800302a6043461b8981085e056c69e843b1a6d22ae18788aa91b7009446d4ae59fe224cc79f42b791be0adc4f04ae1803e2ea2545c01d00422ec2543c3ed0ee23a1c7ef83e294bb050c6d94a4d88ea3e72522c14d0d760e2c6568b6f1935244648889209437011c8734817a20a205c71a4a1987da0f8c50bc7712286428a504c92319fa247a503c6cf0d9217dc24849fd9a9a30e42178d3e91af438c6f148d5861e235a45ec8bd11c6124c46a49d1836e1b4240bd07f0a86116c40b49ad984e109466b49858c92193c59f8f34930334bc61b84251a6925a60cf818492cf3344690897092af25544f08493136d16662888598925b145420c48f59d420a4a473cbe3003630ea12fcbed1952097c6a448db803e2efa457c6672179) (ReplayFast.packedGroup 6 0x43fc210910282eb194c23e8fe102e9280e28a8e731405300e06481f082d305a470c4bfb839206c414381dd0446071a522c29b148928be42e9105145d2366076805a8f7f0d4c3df404b9dfe449c46c804b05192ed62148c589763319c2158da097533bcc73585f6974b276c34785f71de612447774b9d899e36f25bcc627199a0c725b3c1a5033a06124a5c1c903610cde0d18337060522064a5888090030bb41778345868a06a40b241e986ee228a024ce7503d2200402483e295cb0de43cf8dcf07ba200a56ec0c521b507be45181ee8b7f2cfc2df81b495a745240848f8c956f12445474aa98d8236d24e8ce49135627444a24aa38d7e3632547c3a322c52a1e208841522d2303a534c4ed1de505d6298879f043617a48398ef30b1a151414d416982ea05a40b24a67801e2aa2522c52b04c129061f1845b1d4928d651a8423148128be4a089d1134128162ca89ff9cd61ab24efc975128a124c4d549db8b2a276a1a2c165068a11423a0c45b0e81276e35686c9180527663328a048b8f171c85d49d7842e14b42918db693ab2e9424e48fd93aa23f46698cda93ab33c46728cd4894f2634253898e92231afc48847bb8f7631824e8c5a70b9926060a2849c9267199c5a449118d8e1b3c29548fd8852107467548eb8c161a242a18ef291c71b1c36786d30a55237e2b5913c87330e6416b48298ad60f6c414470782e23fa20f5c1eb09da199c0e481b103d607a453484ed0026005438342db8aea0d0c56e82da91ab19a425145e18de6222a1dbc3b713e501be03783e2891b264c185896e84531784114848c919f39ac35548cd80ee315a246c5e10919232e5eb8e08918f03c438948c588e60eaa45ec9791b9211f245ac057216522ae37b803b1117218c2eb487388f2260c236486d8d1a2d42435c11913fd20de1d1847890570c244e1461d8686187222cc4591cc5204602b8810904f11c440bc99b1f6920466238c3104a22eaa126cbdf1a06093469647f9a0b641ac19447d19c9220da3e0c07902c91e9653b86890a863ba23b9c66706d51d9e2a687ea849f3dc4700424b8d8e1532123c247049e092a3a2c60b0c2614623a0ca5f082108a611485188e6f16cc7d9472f801a0eba343c6a10b390c1e18388b48c6b3b142f08ea88c3b15d4339446988d22e322d7cc911a590ea689383a88b3303d416b457d9da60f8a2a3c03b07dd12ce2598164860318cc18043a99b920ea44ea85470601146e2de80cb052912367b2851884c306d42a1863a849f093c1308c92848f091c65f445181ea0b621cfc55101990b3e3178ea1059d0cf628b85988297052c8b842fba296276a178c55900310b3e24684e6856f21f41b0899485630bb419b81648297005c0a5816485371a54344843a8523068c397416f82f605bc0b2403f80be037401f414d829a291435d915a84af44fc251421f82ee05ac0b24201a18e3c5a0ffc37901ea3f020f3c50d1de9071e00c80f581ea1d1206dc87b0b3902862d7854c80bb0bc45bc403f814200a401f8de71266044481f87d0807f028401481c701b60284014803f102201740f3844f218e0aa410f41e7807e04d4050802900ba010c02f80d901c2379c28086db10220a7c4998ff106320de48c18167028a2a1c13741c79bce044206dc0a1005224cc19181ff198e0a42050c0a1005624cc01f81c7208e144406d81ff146620447fe829f1f3a11d46f3804316de0bec4c988e30afa23120e3c0a11f3a0284519805f1ffa00fc14f909d06a6010c0158933038e07fc54784711b3a18720e3c0a101b6144482340db9ffa00fc14f80431bce3fc402f802b126628cc19180db0631060e6d58c69085a0e7a050c183014213ec02f81e7007e071c18c87d104020a7a0e3c1c71191079634484ed17b5071e02f80d906f203840c1803f026a02840f381c708e6206432984f710220792103c26f053d079602b82b7184a0a6c10181e4838f11f419181c68307232405084f703ce00fc09a881103060ada0e3c2071c5502860f3848100be071c32984791bce0284327803f053e08040ff8290840313a410082570d124272148c8c5119e2d9c475425783923aec2a282010e122a7c84e41c7838e204410f803e840f0de409489d90435071e1bd81e70902379c281847900be00fc408820706320a4432b90c70dba1bc44ac8ebb0a1a144c28a82d7056e071c79c8319026a095c46288cf16ce1f0212bc1830b2e42741b7816f2306117c14d83ba830715bc1018182838f079c24086f106323fc423c805f007e015c45581c708be0eea103c37b03ce1204281847900be038406c803f026a2044094821b23061a1c7158655192e12ca0c1c18318420ecc60f420183923aec2a287091d7613a4286845083cf18d423a803f1022087c10381e71bce18d430786090c2200fc02f873701c2036409a837b052223d47508ebb0a2611c45a88a93068e19cc3b38200840f204401f821f03ce18d439b8de708e23c3c8638aa71fe2017c07080d910220dec14889591526146c75d86f10a1a144c28a82d7038e3ce4103898121390806158820116cd081e1b7816f028a3ed20e3c03f00ae071c45582391b9a21b20f3c635040e017c408803f01b2079c10f4255867a09ca0f3c6090c220de447a8ea103ce37f412b914c840f204401f83ed0f4a204401f821f00be18d431787371022)) (q (ReplayFast.packedGroup 6 0xa2c12c802902220fe422bc47507ed0fe67e1804100861c5c014811116720c741bc83f9086e086c23f81b90aa21b6c01b90bc87f33f0c1cfc17302ce1542168c28b060a432c168857b066f0fdc27b8475145d0b46145820910260fe41348377219605d438b8b39063a20fc16886cf0d923a0c19b8e6f05da115c443839f14210b461bb82d10f230ddc3cf8e7f08fe11f427b881687f3204c1bb90cb051608241828b39063a43bc13783f9039e22043cf81290f22115c443855119922e2a22bc3e1108205921fcd0ef04de231423f847d09ee114c1fc845704d62204462c3770c721e7c1a18caf07ed22064c9847f110213dc09d484189fa0fda41fc4fb0df9204e145817506de204c877826e902715b459c823a8dff41e41f1428b84120a2c13486ff051d0a2e104828b004e09ac64d8b590e2d1ffe2e782d88eff346426585cf08fa0b643cf4711885a2ed2251cda31b4a0ecc6cf428b8efe09bc1048e8706f6308438883f107da0a2c008801501c245f47ff84a301f61f2e23a88ae8eff0824574471780221ffa388c5bd0dfe0fc4387c2230c3d085e4eb821719b6147c66b46ff96b237fa36ac1830967117c22e84b288af204c42084571e4d12ee86782e08947005c367826f051633921a2c28f052609ac5b342d185de0ce40da4259943605d412c84bb008e0b4467a82d1008e05d459883af08e20eb471b907f007e0c5c4568655041212ec4ac80cf03e608f42bd80dd07ae0d1425181531f22460c52389570b9b000451a8adf11f9128e598907f1c6e011c1d683d7068a038406e80c1007e08244ac857b045217341379183167e1d6a1a2c4d10b021b5425142d1897605d416883e716622c5a168c17509760b442318461007e011c59885cf075a030410480e1063a1bf41bc834506051b5636691828adf329c4e48d548a0f0ddc16944bb808e0164014803f041205d459883f7184241fc1d784f708de11cc7b58183067f20fc42a895513c6278405885a70e490b46598907c84b3011c59885cf0efe0ebc2388fd484530dbc1bb833e82eb00fc12c83170ca615bc104817504521b24360830501c20364168847308ea13dc4cb83e70e1e3a6c1b480610daa22ba168c57b07da16f438885bd01b2038406e86d70d921b04367858d0b2a09bc248875b05a21bfc7ef896510a2117c5d242598ade05d401f805300aa08242ca82290d821b3c0678675047a0c7428384ef0376096467e80dd01b20f9c27b87c51d3643b48b88063118a1a8c30d844f21e6106c47380870e2e1f2c25d48c5a1da08f4554836914223ffc3238129132622040ad86ba8adf05d401f805321ce08a212cc6cf19fa073a114c59504b2193401f820902ea014c11483e7118a340c23a8959062e194c378857b01ba13dc4ed836900c20a5e000895710ee15bc1d98b6a84530a5c2ca82590c9a00fc1048d03034e15340ba8959062e1bc42bd830501ba0fb4114871186a616a65c789de852f0e5c01f81750412256412c83170ca615ec18280dd01b20fb41eb82970b520d4c35383691e62277c5818b948b9b3cc4000847900c2277422d8bb312ad16a636681a70e1e433c00b888319f21734238898b0b5225b22e6c4791482134a14bc0dd007e08244ac83170c9a347469082970cce42f4231885084b3173412c86f5195a331a2e6c17504b200fc1048cea84b305d401f8209090211fc2e6916304b117360ba904908fe118c22d8461090200fc02980550b1a16546678d2111d6114c569831d0e22411214bc0dd0b1a460c690875b04dd05d62bd829707ee05d43298475060a0fc427b85bd15520da46484175852e286c2e683f10b1a16540ba45cd8b2a0a5c1fb85a3007e15ec18283f109ee16f42488aa9039e0d4c1b4831d2196191c2e684530016045c76545cd8b9a278214bc03f041216342ca83f7052e3d04329847308ea2914681837b10ba4402522cb39008e41f443380590a2a29dc0088029082b1054457c18313110a5e1fb86f5007e082465682970dea2ce42c68595008e219c53b90cf184222bc3448a44915f22bc3564a778b1a16546784a4594ee29124cbcb5904d2265a681ceef09cd325e0e2818482eb16e43a281750639141e240847f0252086c3cf8507192e0d947144cfd817e082402a805316b20c741119170998f00fc10486f5052d32b62c685950d2232da12cc25923123bca12cc3ed01ba038406c83e3007e014c02a82090b1a16548b58cc7195a09bc3338227069a096430f4cf587ce2312678c6a7219e333a675c05512b2412437a804719d61a441f3898299d706ec02383e701ba0364661826e99cb45c418e4cd5826a438474381ce91d71a544754cd388c611fa667c68f0d3614ac2a1907c90ef222444e849310ed28661a686c91431012e025908e93ab11fc72d89d4999710a43614cc78d221a7465b46bb98321aec61d433f82ca0cfc0da4c9180c228ba14bc31d0b1a16541bc863305363242025ceff0096449c2868296997b11bc7da4cb788760c72114c229195b3a1c13790bd195a2a5e54b90a299631dc41f14cad80ee0f8a64dcee7051932662d38944992f16342ca847f11c632344ed4c939c0a09ba648c73913b531b627b818298d311d47494c578db608ea62ac1b9188b062c7558db2984f354c6ad841f1aa930960dc818898433a1c4ac83f098373bfc3b886b2981f) (ReplayFast.packedGroup 6 0x10626bfc4f70a8e1d62027c463009d35f61048e869aef164c0054d6982b643b2066c0410199359622d9162853b011c7e1425d8d660f8c0d2819d0356097414e49d793ae462a6afcc1b218a0f326a9c9d70cd135160ad8be8809b13f402689649a87329c6b88d631d022faa57bc6bf15ed34e601d89d09a5b378c47f4d2789921ac215bd165056d345627b86b09a27333c49389fd1311261e65e847c823b25b44c3898b023a24f2499c6f10d5624cc1204d11960643f2108c2110721343e299800a809f013c09543b58b4e0ed2681cedd1df209ba3c1c00d22390bae1758398876b154c49b87830769096e176825a923b1e7c094825b84b60592256c86f123212b448e4cfd98da262267bc453115d33d627b910499e321940b14b8d88be2e32675cd1d1cd11876401861d0369339e2428df88a4b149428e8d7699cb14f40ec492b80ae24aa5edc24b0d571b0436486aa930b0cd425d492780ae249a2a1c5291e422aaa1d7c543075d193e28a8b65203116e63278649167e2f6c4c285b90d122d4224cc3e300fa12640d449dd8d422772393c07b035215d4393437386e638aa0b1cd451a8e34fc0b18d42925737d44954b95923e0d545ca42618d121a541304347868e06a234bc6970d1606a21a3c3470ff1333e6548ed906a90d2618883489993361c6c98c52998f01f41e547738d521dcc358449989320f32662c18313d52d362868b4c998744c4436425b80f60d0412d8450998317342364caf9176306a656c6c51f5132a6673906899373c5473b4c938a2638da648c00b04e50a5648a82950a363ef24d7d01d20e925264a482a5135d126e80e8ea9047219b424d4c4f8a66166c6f9884d223a15ac0068fda93ff167442689fe8a131494284414b86f2052a4a1c1ab01fe2b72411c0b71046106215bc2b71286263a125c6ab0496233a621cefd1942148c6ab4c039fc632a25f9c81312e12ef605381791fd12ed62c7858919ee23ca5d9ccc515cd2c662988b18975b076c7434749858a0442283c5070e912e9626885810afe116c8af48f180ae23c2383c0a7005a1c1a1e4c3c909392e2e2e98eef1dd12dae14f8e3496cf10a420e8d6c85430a844834b4b82ce042a58cd15d0c352b1e2988a3d0c2d20ce05880b9106518de31b8ac6960b39fc1778e5895d3300c1f14ad39ff2216a559cfbf108d2a3e2108d8494ef299c1e54a6990d23d045634111805a0442522c4ed03e129067338c92946b17dc1094a2f847636cc03b916c895312a442d4407836a1534334429989ae101c14c4a1983c62ef2211cd67084635ca508cf411bf526164c28f6a941f182c344869514d127762c6869b16090fa602b83e891e70de44794037834e00da10ec1fd0439276e37a902893af16e454749a9813a283a4cbccd12059142e06e850a92cb11d46f6495783563a724a1cb4f172902660238cc28127024c04c48fd80aa3302479c6f3189d0f0620f83c0806f066401b48e380ea4372462c6f11a2922360a79172910f0c2488d424d80ae0932441c81702be05745d648819c8e223402b813a9083392447945c994ce05042e4483f8212041c00c4817989635fc0ad8bf2902715b47468f5a8fff306c8a1810c8f7f1efc42882c28b3315b47ad8bd70b323a3207cc2d705aa03e475647cb8dea12fc80f47c1810a23fa3dfc8df0f820b0a253c4a713111e464b888fe8eff076c6e4466f9d9e2d2a2ffc99506b225f22e6c6bf11c516a60ef8a048acb264415d8846897703d416944938a66395c5ce408182820202208c56906ee380c1a583f986f20bbc59f4337935225cc2498942809337a4359804885672d940c342979466002a145cd671886109c6b942598aca350a10bc1dd1f5d05d65548f48801700fc0ba8b19001503b6820831c8017002c06e820904b205d4076829706c6085c18b828b066e0acc498433786f23e448c142b382421dfa145c31706f20d4c0b39183022e0cda10bc00b052e0d4c07680e101ba014c02a828b0af60c1410b90e909ee16a210bc00b01da0a5c1a9828b02ea08f40c0816701b2038406e857b063a054c02980cf042e07cc18285cf05661b345c789df07ce11d42398a870b9a2622159c31d0566071214bc0ed0016036407080dd00a601548be8039052e0b4600b8882852f12ec30f40ed8016036407080dd00aa05d4076829704d20dbc168831706ee08244e2918305da0ddc8c1812106a21af4364879085a305d414b800b00aa037407080d901da0a2c18e836f06ee036407089c505a215ec1a9836f04d239fc1a891110cb21efc1f384f708ea11cc208866f03062acc4a042d18b9e166214bc1750016015406e80e101b203b41458259060a09bc2b6875b07f20c5c14b82d104dd0a5e06e826f0ada1d6c06c80e10af617fc14b8377044e187c07d84f70f950a5e85e801708ea11cc27b8297152517fe2bd89df1432401a1fcc0dd04de015418e83792306045c6f7822711460cde647899285a30b4400b90cf01e90b4630f822705a503b608580ed073a3ffc00b86d30d8a08a4867400b851615ec18283f9066e0fe459c871705a20a2c104825902ea0c1418e83790bfe09b41b1877f0016120423e81b91b9e1e7c5b28b60801724c42298e2900161e7c23f8419028a3e222ffc7ff028617fc1fb47ff8af61ffc3bf879f145e173c1fb8453229e10621fcc71705a2))) (q (q (ReplayFast.packedGroup 6 0x97a0bac4fd08fa261c2298fb901ae03ea09ec58f208e01742668c890b1e01d434885d30dea162435180711202017427e84cd1a4214ac7a08175030e069405b813c82eb01d434886f50b12174c2c7803b0a5634847a086a306d201c4480805d058a360409ecced08f901d602e84fd099a06340c48141165e133402e80511b76164c1f8405180e2240402e84fd0dea13341f28075031a2e240c48b0d034a069c09f813d0b2a35dc2c6809f1f1a05d402888eb0c161b62028d1570b7201441f186cf1ebd014602883dd074a0c04516826082eb16540ba865e827b017427e84cd00ea06240a08b2f031901d61f383e500e2240402e86f5099a0d4c1b483670d221a8c8ae813d034a069c09f84f1032601d42378c4f197901d68ae8f29082e060c03a41938d66146c2de8aeb122904f68ae83e709fa061c89482c5127632f420b812b83063bfc03ac903109225044cf89a1027a25fa038c05d09fa13342b58dd5030e062403a8369165d0176038805d025615ac0c983e714ed064e038812b0ad6064c1e580131f85064e038812b0ad6375427e86f5099a0f940c9851522ba0da40c58a05228a42320c9c07107b20f5c1e8812b0ad6375440a805d09fa1bd42668423047a0da40c985951de6062c29c8083211a01d40168a7d0cca1f2c0798eb3087614ac6ec801908aa06c400081f700d200cc5d0874b0e021d5c1d081d9164a0b7c584442380e20f5c1ed83e5102a108c1bd8001055a42da211c071025615ac6ea805d09fa05945c68a7d14ce0f32095c071102a108c221812b053e0da404e8274884701c421184438dea1dc4732908b06ce3aa2211c0710dea1334095842314fa08cc6568f811b1a11646e982751bfa22d2211c05d0dea133421182331cc9108e2218ec30cc21aa2119c369053d04ae02e906500e21bd42668a7d025605f4471412b94fa01c427e86f5099a04ac0c58cad1f0205045ab412b8202133427786751886378c0a982330846236c09587c88847378c5f18d591a0e32844ae8065003a2ae2095cde3083a32945f48d0b1ad604ac341423382a635546b88d0d1b9a3f62095cf7d156904266138b670845041e69d8bdf0bce34ba02ec107099a01c4227843714fa12640e886f504660b8c35486cd0cc63b442e383691d52059c084847508de13f44388b5702ca004c095864100ba37d2320caaf11ae23fa119c071086e29f4161894f002608ca2e3c4fd099a1ac446f818a893342340be86b080e31bd4266807106d2126404e802d012e19042c983f10b8e041c227883f15ba2aa432fca05074e0f8a2e3c5c700e119060388369099a1ac422785c78932027417e449980e20da413b807106d216342c984cd09fa062c6e986f522fa2dcc2278aa31552371c023849907e1100e105803e84670f9c7e1419386d213340c988151aee1ac422782fc8327371c8a44071846601c4088c03b032501c608884fd0dea133423a865316e6100c35686cd00e245f2201c23308e6044423a8b7309fa1334533817d080615c447f802901b233445a54571862e00fa201c6531b6e34b2119c11109fa100c11981ab048e11d40e24233899a044420184fd0dea0bf40848107089e08cc35886a902ce059456e8de684670bf423a8233022215c428a872d207e0c740f190188ae30bf423a844f020e042423784fd02221334201857107e22b740b28167155223922b9c91b1246248432088ec8ae3174c479831c88070de418e847505fb2dcc7e1423386ee1c1c0e84111822208cc01d8247932623fc4238057070d08ce088819391fe264c4c880570aa6171a088c11103261a8c0b3847509fa2dcc23986f50cae410c31782bd035629420c9c47509fa133437a82330326069c0c580dd0e91064e32b8531032508ce3248aa28327195c59f887b0ba63772088c4fd0dea1334123847514ce100c6fc86490c1a08cc0c98cad00e2207447f407180e2044446c8748846708e411985130ae20dec2734193899a1bd41238df90d1a05f4303860d08ea13f420187cd16e611cc480819307ca15cc4bb83ab09da3bba0c9c8ff220e206c4c6897d13221c5432f819305fa076c49e4df9954e1aa2123c2471beb05f45a78f0511fd091e37a84cd0d621abc6c68cad089e199c33188c708fa38ac53389790472091c47f4ded8d9e1b5c554887b1b19379e1c283f094a329448c187169b1300748428d888f931f241c54ddf83e600fa6eec44f0d1214ac5a8847c9b9b2ad47be895c8afb06ac2be4dcb92e204ec4374725932624244748725105d16662cc8dc984b6204a6e3cf91007d200640083989b83394c80e8fc49b6f1ac47e58efa9a470aec1c347fd9a6e30dc5ef8d2f1a461ff469e45478b6638521cdc90f07350fb62a383ec9b6b0dec37981b5101e39ac0ef91248e4b02c42d382a70e49171e18985c6870f1ba418983871e3136c602b83051b4910262b584089b5f014c01f4dab80161672470c3e711c12d2e1708b4b05792b865458ae09b4b0a7c19d4da3885e1b0a6d0c2731f62279a6cfc001139201a26cecd2f139232726cccd2f193a34dc69e842913911c56184896c810f007438a80868d0b1b8c3424d958b0e23fa6c6c6c11fb9218e01d8862877310741dc4d8b88561b0a5a4c1b505de2d226c4c01d0385361e2b685b10a5636147f28bd7002637841f14d8591761aca6c0ca5f0a56) (ReplayFast.packedGroup 6 0xec05384cf161a32222dcc5d30b2600ec0f480a7099e2c1c162858f0b121bcc58685b90d221a8c6768d81226a3c922dcc5b90076164c05384cf03d22c1c0c480271f1916e65868593007607a405384cf058a1bcc0bb85b90c1e3b8c41345b98076164c053819d0b12163c3798b0d03d200d423f852b0d1245dc51c83e307dd15ce3188bc88a73293c2128af28a37015c5d945079aaa1b0c6534505834a06740c342958e8a0a52278c18d10dd10a6227808d00c200d440343b98bd22e32193c5a1198107a60be8b5a82ff281c1f1417d82fe020c40a8001099a377c034817d15fe332c57a417d83d205f426686cd0dae1b14369870d197507a626683b9102a13bc59e80830e862c445cd86c50d9a1ab41bd832710ba02740f44327a0b6167456a8b970cf60c9a0f4cb3d0d8a1b3435681e8877320540008ddf010601a426681b103961d4c3cc8057005a367c1dc841b085241545c844b189622722193c1b106ee0dec13d832712a113be01d84cd0362072436686d70d8a1b4c01685d721ee3f0c0238b071ef228d226ec4cd036207245b18402899b00fc8318b270361126622191828927015c5e58beb04c635c2221c94b080507b60f6803b11a1108e4d5803b1095008e0ae842b00461ca21e5c867008a100a1dac43120d90e9e763898e874b1374775438b81ea0b641ab8e4b1ec10d5e4018800849f42bc19f8e4b049e2a22124c01d049242d20e3d0a500fe071a178c0f506ae0bc4228435781ea0bd47d08018868f392c756433f90a22332194c6bf05de141a179c87d05bf0d5c4be42678a62099c5a842b386f616242c785d31b6a244445d85d51dfe3a1c6578d85021a077c0a7863506ce3ba435385ed135d0a5613386ad0b3d099e2b48c2284c3005c007822b1c19097e294805704ce072a123ce0500fe3a1c53742338c5e1dda108c209007d00de3d88041001a00dc0b8855083ef056c6c441e5955603a43a685052121074629583ae832738a410d890c82f323ec485886b120d050601a85e107ed01760a0809d00e200d402e83f682831d8c038c141007e164c037800b1c4a050401a8593007e01bc005858d0b2a05e40149139173a01c424041798016271a0a0c0350b2600fc037800b06d202747c891491652277471d40718de207944d6406f80e205043b18535089601ba0bacea11fbd05061b4827706d23dd47a5413f8d563dca09bc035090101c60388f28825700d41fb4107834e25a2038cb0d092501be04f839280bb0da47b986d71b1a017413b803b02f205b45b4405d86d216b46c685b10b6600ec138827713ce08ec0bc816d09ca082c06683eb1c4d00d637a807100de0174083860d0c0e00d2083c07100de133437a83850d510176037803b048e041c038805d09fa1bd42668369146206247c0872704e1041e03780710dea3bc2052c2b3031901be038805d09fa1bd426681f707ce01bc0c681871b7a06940d38141028a02941c4905105c63b443548b571f960f8c1cb81071dfe0ab46f1899312120ed4474410788ea11cc1c6838f0a1a1cba052c05d099a13f40378187027e05140a081a7034a04dc0c683531b7a07440fb83e700e21bd4083847508e6330c2098ed11b6e060c5ab80a502562462083c05d099a13f40378187027e05140d3818d1b7a07440fb83e700e21bd4083846f1b5a09846ea821104661a340ba8193055908ce0d381a505c61b52108c9e113c6348c42a41758d1a2b240c98c3f181e0cfa083c05d099a13f40378187028206946de81d103ee0f9c03886f502ea106c5a782110a26143c28b85b50cc63e8c0d485f90c76041c52a85b5034a15e480b82ad11ae15ca083c05d099a13f40378187034a36f40fb83e700e2054c48a82f307c6110c77f82ad020d084620d805d099a13f40378187027e05140d2818d1b7a074449881f707ce01c40a982611baa02941568107063a0c8c10881e30c9d084637a87451f46144465e417580ba1334037818d1b7a074403886f51b5a23fc1308de282571aa40c1865913c2272c4aa876910a9029614a86b280df07dc038805d09fa1bd4266806f014a05d4095908b06d228c404f81890d5e238c0d28f8d0cc60f8c1d383a510d21d1423e412b80e213341198f811b1a1bd402e84fd03120d1c0fb914f11c606941f1812b08de0a5423a80a50bf20f9c10888390ae5084602e84fd099a08cc0c480711f021bd46c683470b0d04ae2668071046636340fb805d0dea13f40c48f81068e3bfc0fb83e7058a0174119914f099a1bd403886af0cc2105c471806f00ba13f426681890286453c0fb83e7055a30fc0b18c0f10c902960fb806f07ce01c402e86f5099a1ac41718ed10d520d4c1b4836702ea1fe43328661058a32f4591812a80df0f9c03886f5099a0b7c8288f4b005e0da41718ed10d5211bc71680a5160e1b34108845900dd07de03886f5099a097c16f83290d521b340fb823382d608ca0fbc4cd00ba13f40fb4329a0a2097a16fc07100ba13340c690270d61098602e84fd099a0da409ec329027907de0fb818684bf017427e84cd03ee061c0ba823389fa009c06e8c9483ef371c1f8417580ba1334644407588ea2d3a038c071046601d209ecac3030d01c6266805d146604f403a86a30d220da40288071120205d20eccae1071505d68ae817508ea11cc54388ae82eb0fc4644817508de)) (q (ReplayFast.packedGroup 6 0x100a05ec0bf017601c453d8035036e1a9c267803f00aa014c7c8847902ca3e3c73685c9052102ee7e980bb0b3a02fc1bd81b704d6088c01f861f05c2400205dc0bb0ada29745418fd31d2902ee54181b70ada02ec7e984f7188902ee0938395150606dc142856d090211e405e83b701e2005c05d807f067a08d4134800b188a2a9c86385cf07da2e941f1433d80fe0ddc11386db1c260cf45c640f1824e3e3401f8a83036e15b4537861f047600e40789140824f15b400780291fca26a411d40bd836e004c05e812718ad0b262b682690592232a1dbcfd3150606dc2b684d118890a162b68531050a165a1d0d01d214645ea142c5310ada1a5414285190e8a21a41d081c90e122cd41f38480874314c42b682850e8a3b5c13c87da850b1a5434484ed050a28cc13c432b817e23d2142c5310fb509e6005840283f702fc56d41e58a2a143450e41d3860a3924425414982920eda0c8c6ed0dc627da074cfc30309003613b828504e500161eb8d7e8007000c5dc80dd000a44ec6384005990a00141d98c6e800730ac0028c6f03ca321c2938003190200340e9819101d231d20e9c1f300bd03a600181e5190e30ac1318c85000a31bc4e483b3030631c422d83d7129900360f28c871856098c0028c6f004a321429380cf007e07cc62481c313922b7c2e180e8800732140f28c87001a13dc0e98c7507ee35fc01f83d703e6000c63841d383ca321c6158263000a31bc0128c850a4e00340e9831b07a20fd4067827903f507960028c6f001a29e462480571856009429785e703861d2c3ce81e5001632141d98c71026a286c10588a7224e24547118c7507a211844e4806d083631b40c18c3507ee42b439c826921f109261eb8b1683cb0a7c62440518b3a0fc41fb8051014d00160068a79190a00ac6158523000a2ee45868c8701ba3be47a583f707e2143c70b843309fa320463d87171672219c877855115ba2cbc0218045043e1b6c6ea823d1d0e319c11d8c750cfa339c61a4005985600740418c850a4600345198c8704c6377c555874b0ea61d3c3ce87190fe207942778c7518e23e74872800307e20f64823850f190e3214015800d1892170c49082730ee201fc219901d0e2e340411d40038a7630ac555874f0fe21d4c38c874b0e02098c00e80cf0492022c0018c49186a00142e18abb1c0a160c4f483d1074109e62e18c4883cb30ac5198c871bbe2aac3a787f10ea61c643a5879d04c600746428523065506460338aab0322157c1318d89095e150a0e9c5230f5a1e743aa87ef0bfa155c71840e98e9e12dc56b400d83a6011c63885ed146600346158c8503a6011461781f9008e31c429d80330a46170464381e517720074074826319ba15842af82790c69079600681d300762c1a006cc2b190a074c0228c2f03f2011c63885ed00860104006803b0b8229e45198c87080631241c290211c1617842878bbb190239140f28bb90faa087c633867d05f1079600985230106079426a863d103e0c720e9c1d318e217b4015803b00b118d661a90e318e9074e6428c2b0a46312402b81d30c6a2ee4637801d0cee1d2c3a9874f0f3a1c643f88a3309de321a0e9cc49026a015c2f38c2b190a2d1c31a8c6f161a321c817843703a60fb463a83d1209a1fbc3fa879d0eaa1d742fe4635807618d42f38641071230ac64285c10c9e321c2ea8c4900ae19dc4e4874d08361c0c32f8209122a449c89583e50901197e20d8b470bce321461585230b8230bc29e855b0c7a120423e83e5075a3594636464f985603a42b0855f186a420c63a4641826a31222f3cc850bce30aa31ac867177117b663783b31909179e1018c488bc332141d9904718dd171e01387d889df074c1958c74886f1bec67943438d9209bc1a1822700ee0f14339434384de1b2445c90bd07c60d0c4a1424f8076093c59885cf0b3a343c681800a849f0fb4060803b094a1a6c3478445041242b402a80e100a63a1c21b824f08fe13bc23085be89df346418e424f80160c142388317049e0a7c4b882a0886f111401d90ad00160c144cb8da487df360c60183b30f510df65878a3d0b3e3b742b5804b1dfe2ba21a5cd530a550be6829884e852b219c877804100860df20d4c1a90b1e411a0d4c1a90d4e0a542c4858f0b8e133c264868f0b26174c379843b12f211fc2e6852b101e0d5458f42958ba606a426784c90d1e1a9c25284ef0b1e16243798593007610ec1f782b3052a0ddc1a590e31b0d0a567ad830512e22e520d4c2f909de163c2c486f30b2600ec2f085d30bda0fbc1598b390bce3f947c181a9052a06346eb85150e5a20fc80c80471dde0c720d4c6f309de163c2c4803b0d221a8c21d831d1e8206d40d4819f030e3edc21b829d0bee2e2a2f3c2f90b26179c1bc83770d9a0c741b587b48bcf17842e9803b0bda0fbc4eb86f30ba600ec2f683ef05f2179c1ef87a50c6a1a446758d208c6b1ab433281bd016e432c22945e78bc2174c2f6858f0b12179c318cf4108fd17b62f085d305f2163c2c483e5006a11bc4a68bb50bce3d0418e45e78b1e16243798593101e0dac2a682948bc3082417cc4ef0b1e16242c9803b0b8e174c2f086c71cd6199c6da8f5b0416259c17c854b1c8e22d469845e18ba61bcc01d820b039213b40d88ee921a6266a2e3cf410c1e37ea2dcc18d1b9513be2c985b909de) (q (ReplayFast.packedGroup 6 0x1e6439f8a15172507d60d8800115f22a640fa8a71096a015c0e4837706f612dc5d181ed041608541b786a50bbe2e4a10ac083042a3e1225bc00115f22a645388057116512d651d84ab82fa01aa251cba7116629d2244c4f7088e11e46bf83dd000a13dc223845b08c611841d18489168a2e142518b5f16a20fdc34584d111aa14c41c244a3888e02345c28b4506f60de40cf83770d9a15fc35086a500ba231455e857920b62a24533818489131a5c2c044698a623b545a8424f88d21224264830507ee037405d824f128e3692244c6b10de20a5c35684750cce15ec554830504123e5449389d088d306a409f432198b2318462f841d1391057e04e8f91136505660ac8c65176e057c63f415d86423aa20acc46902ba05646094469980e056c6d3446586ee0bcc573423f82b22b9a051ce631f3a10cc01580dd01463754524838500b208fc1fb443995f6143483f4393891210e41c9800f0022172a208c0dd05290ef606e803685a7068c0cd81ab01ea0bb475682d2806f00dc7e1403180620ef201bc17d006d0fd62938e3087d70ddc75f43cf82fa1c1a13cc6bd04f1043637a810c86531b3c19443c58d9e15f21dbc38915c10e5606283c4869b1644687404d807601321a1c50310e50cf61e78b7886330bbc3e342fb835a255a167c379059d0b6e2b384108537259c6f14289940a1ac2142c5150ae509e636482da845714c414d41ef975a0c7209ec8691df504563078efa821b199448240bb807609dc026826e812700ec0058d0f08ea3b5a026c0bb017e0dec04982850ada04340dd804d022a088c50984f7007e187c63580fb18da114c4c441158b3a013601f80bb021a04f442680bf22ba390c2b68093050a01342018e87060a35fc4ac829f017e014c4058ded0c8e2b0c1a9829f0d9e014c02a81bb017e0dec1b5822b232245c44b282fa809b043405d813d050a0dec2b68055109a02fc8ae8e430376024c0e482890422076c51584f7022a2b0c6909183009a11a40898cfc822b0dec5518c6b0eee045209ec10d0dea02ec1428269052e13dc01f85a90805043605d80930af6043409e822103dd04f62ce810d827a02ec519810d051209e414f410d81c228cc05d803f00a6015405f837b01260a142b6833d01e2140c18c859507da04346458c1b18d608ac41484c308a603dc30f433d807e02ec05f82930422076c0e4837b050a1ce43bb8d2101c2037405d80bf06f6024c6358114827b02ec05f837b050a15b409e803f00aa014c070833d0512077c1a185951f5e2fec07880fb17510d0e09e803f067a084405d81db0512038451980dd017e0dec049828518d645741f6839906861a9c39c83190ffd0d0e01f837b0ffa25e437887770c5a37c4657833f2126114a19ec2d101750c6623088ba85a33a1c1f6413d8176024c2ce82210af607ba05dc0bb027a16720ebc9fd22cd04f609e84f7012604f4776856d01262a0c05d8269027a284c005803f00aa1d6c1058aad01b2038424c8b310b9e35fc2188e3716660d0c03f867e827b00fc09e826901762a0c04982850ada15ec5098319214608ec6d9801303ae100c24c82d111462a9c863902b09421be419e8e371916128c25a88a521ea25242d2899c867b152c0f184a3066e21dc25589de863304f41348a8301260a142b68377044e100c3ad805501b2038424c861f03922ccc63580f51bde15241a689a7022b264c4bc80bd10f20454442413d817615b4093cd0f0b2d02ee093826901762a0c04982850ada00fc519875b00aa014c005827915461ddc09e823b03ae0b465a781cd817a21f209ecaa30cce089c1a68abf0d5a00647c986f5211e1012093c7db024e15b411b8ff1017601ec8718f0d050a005c04985110a66073410482d11122140418e879f02790b460e685110ada2f5c53d80e10b31073629981270ada08dc7f881f3017601ec8718f0d050a3d6c3338093039a1ab437a84810836249c5818506839b14cc288856d046e01ec8718f0d1eb6199c00b801314f61a7444885010806403c715813d930e11fa093c56d046e3fc405d807b21c63c341428f5b0cce004c53d80930de21f6c093902b0415049e1828d1d053e3db41f38d10817b220c40b8bf902b2314a05dc0bb017a1a9c40984a5050a00fc093819b037604f410482f70eee249c5a790fc827b00fc1bc84a508060c1418b82ef191a1ce466a90fc824f15b47ad881317ae0de46e483eb080502f605d856d0b2a1a6c347843b047a0a14580803f001609e40f989dd166a073c1f38df108362d3c6ce40bb817602f40d381ad052e126205ec0bb0b2a15b405e84c9088a03c439c8279007e014c6c740f18b9a18c205ec4f701763ca400589dd090102ee2b68237002e1a9c5ec8812812715b40db80bb00e2024c5418a5d046e3d6c67c836705a23aaa049c0bb00e229ec01a80bd01261a3c26780f10e720abc7b140f1817e00d40db8289123a11e2049c0bd017e02ec0388a7b006a06dc142856d01261a445618165025211fc157803f062e431a05ec0bb017e01c453d81b7050a15b405e80f101260d9c25d8319024a3aa425c813d001e299c2268f79053e0732049c0bf017601c40db82850ada3fd4554893b01260a4a078c0f1036e24ec049836715522562078c0bf00e229ec0db856d1fea371c02a805302ca26cc71c8b1508ca11c4690831d0512) (ReplayFast.packedGroup 6 0x79414f82a300aa3e448c185bd03620b84091815f195e131423c41e5853e00040f28475030a00fc2b281ed036e02fc04e80531f22325c1f384731c7235fc0af41ed807e06dc0c280bf1f5a0704387829e83cb00040c28565017e00fc0f2803503220a7c54d8f912306045c01a85ff169e3d0a0f2c565053e00040c280bf007e017454d8f912306045c5a785ff09d50746433826e834f069c4f841cb886e0fb20d8c2171f6506b677f83ec834f227c4e784df13f1067e2c98f72830b05f401d8ab282fb24f4152899082933a8c3404135928e04ec27841338002116c40c40e5800222c41498e08814712848b2406da1461bfa00fc5eb0c2e3b54817400598c601b462c90470a6a000c0158c1d000a31945dd8c610d6219e400f8baf04c609dc492401f80020014632806d18b2411c29a8003003e316c29d802b177631847ce843318be0f0462e850f0145007e0368c59003e3d9a036cc1d1872318c036800518ca015c2e1820307662e8462d874f0a9609243f883f518b901b6616800518ca30e463185c30766316c60e81cb04be1d2c62e87e70eae08748418c32803f039484e800581ca318c0008a3318b201b4252857b0766316c27b80050912011c50d8c5d0006007c2ea85930b1616440e886590266312c508863f13e23ad44fc4133800201b45198c5909ee0ecc62d800518ba007c2c88a1b008e162c2ea81d10d8e00ec61c813503e635fc02b8209052a3a1c60e826f167208ec4e4841b0bb101b65198c3900ae3164036813307ca318c1d98c5b026a25340f9845b06423072099cc5918c604cc1d98c5a8267000403680e507da0f7c1eb85d50ba616442c58593007631646308c39026a011c0f981d1026619a41d1817d030a106c20e81491702317a0c2cc3900ae272460e417d90ce0632099c1f30b2600ec6308c3900ae4594254818d04d63c0460e905309622b4a072c29f187101b662c8c3901ca317400f806d07e20ad442e86b31d0e2eb40ef907d041211cc4bc8c4a80db30e402680dd040d007e61c805707da0fdc1e880cf009a03746198baf00da007c3db40e598b203941f683d7026503962b58c3901ca0f9c520829e81cb318461c805707e20ad442e83d903e630840ef8c1d01ca287c1904157a10e0f6425f83ec828f00040138bbd014e171c1e2803507d904ce62d83b318c5041e000841081cb316460e80030e221b0a047c2211bfa0a340ee86c9011e051c1a740af8b2604fa049c7350265023e110826e80d7279c7f3827680d335542938d7080cb14a42918d748067218c1fb40018362072426e820b000200cc03286d706f20c748178456800328cc000403380d2069c06e800100ca111422689b308961b143668a330d5206b424c80330dae1b4c23a850b1b6101a60d681a720921262033c471063901967ce8000806700cc2668afe80672a040198a4f004200040d8852d15f214f40fc8e4f0ea21f740328af320e22b8c2ee80670c0210b457a91191c2e2bf44cb8a6107262bc2033c033149e019c2168af50c7a01941da8af280cf00cc52781b115022be40fc80211c9e1d2c3b7806515e641c45718157161603943a887dd0a5a21641d8835b22a101960d88a8115f207e40198a4f0042393c3a9872b0e961ee400085db084e298c1ff8e1b0cea120c2578153015e2bd2019c815000306c40338069060a00cc0d8806500020de4540802503f201ac51189970bfa1d4c3cc808f063a44043298aff11c21cfc150408f8066440414e8065006601ac4cb8a81000206c40fc91011392106c52788b30a722bfc0f2907e80d308f403580690016170401981b100ca14f4000852106f22a040fc8ba10e9a1c0c82e855a80d300cc57e8001144608f4032852103620ddc1bd8a8104e609dc0fc8ba121461d3c57887f11b12412c550403380d6110c1bd83770066428c03281b103fa015c000852106f201a4026831d0c7a194c0478a3f153a2e0c6c489c90946054c77690a8811f01940d881fd00ae14f400085210b86156c3f687e90eaa1fc40e5821480d300cc0d881c9035a0ddc36b819f06f601a416489d3167242f2034c37b0dae1b142eb885c8067023c03281b103fa015c29e8379020e01a453f827b02fa1f943f387570ec21fec51087f3153a2a440198a8d12520f5c00783ed00b20c74049833082fb06c4047806503fa14f4000852106f20c7431e855b0b82324414f4107811e0de418e81b100ca14f400081cb0e9a1c0c04781fd0a420dec31e855b0b823244493408f820e01940d881fd0392082c5628a27150a04d413d808e820f0c14221408f89fe00f459240678392100a032c1ed00ca019c56c806b14760dec1bb90a316fe2d0402b8ddf1532291c16f8d8880d7020c255406780ca07b4000837706f62b9c56090a315e2019c7ad905b046a2bf4511855d0a4e09946ef8a811b120d842a1406786f60ddc8518af1000208f4035817d1446007c033846502a6023c38c87530002377c0fa406b95ce0ddc179895f020d0196032820d03da06c40cf81a706f601ac28d8083030a09bc437827f047d019610681ed000205f46ef851b04de12d45408a23174201943a987191ed2054c23244b583620dec13f423f847e293a10ace31152107d65d08a8083db06c40e4837b15f207d410a8ddf0852082c0f64215953200045d181f5096a2be40d881cb0ea6))))) (q (q (q (ReplayFast.packedGroup 6 0x2f0a075c0011d36297a074c9c91831037e00088cd0475032e07c8ed88187445c47a40ad800221ea04dc6c709c1025600082671bf5023e02b88ff030a026c2d9819f030a026c04a808f007e02b40ed8e2f044220940ce81a50b663f5c5d6803b039624ec13480e8815b026c05686fb030a023c35e90a10dba02544bc85ff16ea263a056c001030a026c2d9808f015a0aa404a8979007600fc0f980571de208745198fc300b244e40ef873b16a6297c1dd85ff01863c041348cb3139235ea061c0cb1afe3b92056c0950639026e04a8185007e023c0af8565000201547c88297063a460c8538dee812b023c01f818501360c1404a80c301be02fc0568a9b006a17fc0c8838281bf1594061c09b060a025401f8185221a081c2ff8e851329026e047803f030a08540af40958002023c01f818501be02540af8565017e06dc04e80ad00a601540e284f721d1025600080df0186025404d81190f0e1f7c3c48731007e06142d986f71ce2456410381b50af617fc32c84f30d0a04c4216898881bf0004061809b0f0e1f7c047803f030a11d406f85b30dee39c48ac8207036a15ec2ff83ed0cb21a1477f8e87094a088c134893b03ba20fc0c640df811e11d401f818502be02b406f89ef0576216a06fc0c30f1a1f5c84a40c381362652056cd7d0545026e047803506d201c4378908b21f6263c4c6878d0fae294c4c440958f1a1f5c0fa808f012a270c01a836900e21bc44de908b21f626ec52989b6812b1b8c3c687d70f121cc40fa8f2709ea26e423989bc811f025404781f512d9023e04a808f018600ec0758191030a037c07781610272026c4e189c11fe626e432e8cd909c618843c68785032e40d43be80ac8137030c01d80eb011e064401f818503b6026c3be878507060c143fb81ec8137030c0c2803f03b62d6410680ef007603ac047809501be026c0b0c191007e061444e88a11112227c44b8bad0626402c2718621112640243c240ef818600fc0c280ef03b62d64110897c81df02544b640df812a030c01f818501be25f41108b5903b625b206fc16101be025404780c3007603ac0c8803f030a03bc1c188890f0a076c3cf877d065e2d62077c16101be025404780ef01850586075899481df04e401f818516421e343c287d70e7a1df435b8f5d041a2d640ed89c1136e1b7c23789bc81bf00fc0c283050efe25e204ac08f018600ec0758191030a00fc18483830f121e143bc877d034e0254106887d12fa026e7ae8994812b061401f80c3061200ec0758191011e0e0c3c48779034e2c4c06180eb011e06145ac803f03ba026c04a862501de0614184803b03220e0c3c4877916b2072417480bf01be00040b285a1131503be18480c3007603ac0c8808f07061e243bc818516b20724174803f034e0584077836f000a21f418f8a6c834f088479c8b590d92072417382bf138a0d42047c0c3007e06141a9808f05e5058618480c3007603ac0c8818507061e243c2880d0efa05847438b5912b2083411085a3034e188c0f281f9111e3bdc44941f980763d7449789cc83cb00ec49789f6834f227c4fc8f5d139d05860e482e5132503ae0b082dd030a00fc06181fd05e600ec43e89910dda1c5408c83830f121cc43bc80eb03920b941748993131611c4536813081d70b7438a803b13221bb41c187850efa1e244068185007e07f44be8b5912b2083402686c10d923ccc4c680eb125e264a075c03f030a07ec77d8e2d094a29b40754161830a00fc06181fd05e600ec4b681db03ea2d644ac8f2f169e083402686cf02c2227444f888f20661e343c287d70efa1b9c799889b11322dec08684bf16fa30520b0c0c3030a00fc4b681db16b2013410681f5169e25640fe82f3007626444c9897d206604e43c687850fae1df4373832d131e0afc421904081871594051c03f030a16cc10b823f02c212940d38bad03b607e441282251c5e2a5c0d281ab018609242c881e5070a028a124c001094a18cc6668e290792459437d861c834f06142d9819f042e0c74124803f042e069c1f28979047e0bcc105912706de22a2124c03f042e069c82381e58b2210da0d3c21702c208fc179818503f209220b0c23f05e6085c0c281a704be09940fc81e5030a00fc0ed8e2f041a402c3c2877d02c2223c450865d1f92323a0b0d00b0f0a1df40c2803f03b638bc1068825034a2a5c0b0897d02723ccc1998f5d13da196425e89e484cb085c4bc825f034e1bec0c2823f05e61ba480587870fbe09948a889b11112270c778857b173109960fc818484bf085c4c941e5807e061418282ab12f1069e11f82170b82061402b81e503f2069a0f2c23f05e600fc0c2825f22a207944de425f847e0bcc10b8b4f171d09264bc8fc720161e243c687310fae3d5c7c589bc847f00fc0c282211dfe0fb437d8ef1043b162c2c885b304423cdc71781a503be14643f585ef0cd5085e000803f030a0854182820722b216cc37b81b50cb239c42bd910d132a21f44028e4108ea262210ac00122b239c437b85b30cae28b439d81df0415081e0008e710b2245642d986f7036a088441d81df1c5d080e18e81ff800234720fec365011d07ee306860703f507e62d9819e83eb00fc0c2831703b618bc3fb8f5103da1592047c0bf011d07b605f8fad03b607fc38741e5975a0fb20afc001030a159405f803f036e) (ReplayFast.packedGroup 6 0x263c49e88470dd62b44529406f80de00fc68d812b099e04da095c05d00de00fc0b6812b03021bcc1058045033e258c2e98382833f09240c6412b80720b8c7b9812a82f72d3c7828d9882db01bc01f803901ff434c105405d80ba00e401a8d9080bb03fc0c0805d070a391202ec0ff00de01740c086f302da00fc68d803503523e540ef82e708f505b633381ae828f1bc46fc40ff807200d46c880ff033e3a9a07fc0ff007e00e401a8ea707da0acc09f40ff807200d46c8807302f61a4c34f8369098e00d41f68eff1d0e306c657846b050d01be01c812b028e01bc07f858f0b1205b4319831c81ff051c1b3836901fe3dcc2d985fb1a59051e07f829d006a051c13b8947060a0e6a0a3c0ff053a063401c8ea701fe0a740c6869b0d1e133c03780350b1e162412540ff830201bc14e803f006a1bcc07f858f0b1206a40a382490d22092e2e982bd08ed092607f803f03523e942c98039058a1bcc5518b1d15523b8c4719157101e1fe45b58f0111e233c20a3c0ff0072164c2c786f30ba6051c12440ff8de604fc5b885d680df01bc038829f007200d41fb80ff00de193414e82fd031a05b62e982e081ff00d418284da80df01bc461818080df03fc03786f109160c1401c8035053e092c0ff8665223e0a847ba816c854328940218041043e378c19d424ba1ca0b8a0b6c06f060a00d42c384a7054103fe01f83170de20a7419683690a6e09041fa86610cc60da446786ab1eea1ac4730848b007e09dc138809f02da42e456d81b103be06ac07f834304950cb614f803f053a0c1401c803509b60c5c37882e31df644148178665083a1c5c196448b8cce31f214ec039007e122c14e8035093a38ec358429d84121bc440a8537093a0a745ed449d873e3f0a245c03f007200d47e18b73091306a41fb428786ce0ffc14384b902de1aa21cdc18d094a0a7c150422f93f631420cbc0570b5d06164a388fe815f0da40578181807204aa048cc0f0ac643fa01cc0dd0072024406c803f00a6015401c8181036e43a40cb8a56830306dc0c280390123133c7ce4039807202440c084cf007e036422241859b8e062a048c08f036e00d401f805322fa0d4c1b48913006a00fc02981b722fa0da406c803902ce03e41cd8197030a0d9c1f680911bc63aa41e28f05080612245a781df045e21a43bb4091806a0fb401f8053009a1a743518eff1806024420184650c7e40ac4c9439b807206dc01f805322fa059c06c8197030a03e41b38369006a08241f68e870912013434e869101020f6414d839b1d7112266f188d70bf608d46498c8a807300e46e389b28073133c26381b7006a00fc02a805301b200e41b4816f0d4a122400b829f131238d422f841289131a941a9829f13d6006407d8e34890f31a475e446580ae2fc2208c71117610d160478a0886431a242084319886a434217ec03f05fa00ec3298e2485fb00ec68f803b0b22162c7a0826d0b262c3437b80830ba6302419083ed08e611d4878821121de1c5c17e83450ece0c64636895508ca212479d89a2864343c401d83210192219a190c5d30b22162c37b8c091e820f8c190821106f50f5e06e83ca8267116c4a683df02650a9639180d284bb00d40304145898205140dc818680fb0af41a5848f0cd2122c2a5825c80f32db41eb807900fa0a941f6425d84360972183c3070fa2210449a80b120250a4614881be86e30dc44c844698db60c4a232c97f06b2268a1e4c49d07b60f2222cc6c916364042102c63f159a081222bc6b300d90eae37d85d6800f001c1d54451801609da213c427187d11160db8f9101ba0d6a221c0f50031097e5fb825e886f023c662442794da2252169c02903e9053e0dd84bf029e11f480e845f01f10a9627e82a485170a2c1698c41083e000a061c1df018510860228a24883b26847cd896e85a70a2c210842d1ad9000600082d288230004234438b80020e2a1dcc00107710d2e000834a82270004089433f80020cfa178c00105e1101e00089d6852b000414a439f80020e7a1ffc00111990fd60008932878300045a443af80020eba12dc00104b50d5e00083568563000415843bb8002247212ec00104b90ed60008984873b000425d43938002208a1c1c00117f90dee000840686f300043df4377800228ba1b0c00109650d6e0008c9682d300040b4434380021d02199c0010b7d0cc600088c6865f0004436432d8002209a190c00108b10c7e000834284f3000413c431980022e02189c00108a10ba60008b5681eb000407a416f800205ba10fc001043d036e00080da85cf00048c542e580020c62170c0011a410b7e0008650859300048c142bf80023c8a15ec0010a550ad60008a92854b000484f4073800201ca151c00113350a360008eb684ff0004596405b8002016a13dc0011bc1099e000898284cb0004302425f800228a2124c001180102660008098847f000463540b7800202da003c001000d08960008b60843b00045a9421780022d42106c001116d081e0008b3e83fb000459141fb80021ce20fcc001057907d60008b1483db000424341e580021c120eec0011561072e0008712838b000452f41b5800228b20d0c0010341069e0008818832f00043cb40fb800203ea0c2c0010da10596000855082c30004273415f80020e7209cc00105c104c600081b481f300040b240ef8002)) (q (ReplayFast.packedGroup 6 0x2f020f6c08f1a6906fe0c6887c8337023c69e41498d2a04c2052c08f186d01266af8048803f2d3c05283050dee144428b8c09043a007a052c01f0dee00b418285d303361434289862b181204c4052844702c50296182803f007606fc10a86f7003e174c0cd862b026219642868513181217e401680a505fa15ec0c68353090e263c0a482f91e2906fe0cd801f005a2c3a0a4d0950dc205220cdc01f00760c142e980a50e76025431686490e2e28cc0cd847509ee10520cdc305003e00ec39d85d3012a18bc36386f7007e1c5c45681af05ae0fb43ff812186a6023c7f640a5860a029401f40cd89ee15fa052c03b01fd007e37b830523022ffc77885d7025616b48a6801f014a299c7cf40a5860a408401f80cd0f4e007c8c08bff0dee175c2d6914d0b6204ac1c28d7f031a24c41b181bf1c5217ac05281b9063d033618286f71de20e140d7803e803f1bdc7788305070a00fc0d79181060a2ffc01d86f70bae16b48a6812b005a033400f81bf1c56068c0cd8121167241dc11240cd860a408401f87a700761bdc2eb85b102563bc41c2802d0a22082c38b8fc31672033486181ed14e60a420f6c03b05ea0b6436d81b9111507860d487331ee5067e88485890b1e145419089ac83333d040fd41978b6e16ec8638bf70a62151a0c2c04d217d05a6020804302d1060630181ce82eb01840db82d282db10345a28353086d058e27b8d7f20ee1344336807c8257388417e803b002a1f5481785b1141a04ac0b680d1008601041f6829508ea13f422c81751f3a1b6c0b1417588ea11642094163811e17fc0b140d18faa010c06841718076347a0b6c6f7007611cc44541518076164c01680a6829701041f1411586de05441ba410f826219a417440e9804203a2085cce318e603a678387530e561d2c3dc8a6322a612bc70d40d780523f0c1cf810a81ab34bc64e8d3d1b4630da068c041043d027e0748c3a812f076c04f809703c237bc7c6820c81833c146ce408d811e04d2034c78f10cd016e782808f1b390006000850d0c1a184c18e8dd106460bbc176805300aa016c0a581bb0119016e02a80c120362c5c165819308f900e616480d901c227141894001800206640cd82c8800300442f580390d1201340008069069e1f3402686a100b602fe05d80ad853e16e2034c04d034a01a418940398bd6004401c87b306260bb433380f9068201a6626803e8073035401c8011017500e647f85eb0072004411e858700d206ac06b887f03d901a612d87b280730cac05f82ea802f249c5a7875e8023004406e9051011e004401c8e0f019e17ac5b286a50d4619d44738017015a043c0488771015e0344034887c81a31dc45f78be317aa149c74b85610f2a1fc46f1858480d3056c0348d0d1efe35c2057c8e7188e30c45d58c3b0a4e3dfa056c6a3015a38a200bc5eb16ca1a947868017086a258200bc6a3002e02b61b280d0802f1a9400880391c1e17ac5b28f0d02ee183c057810505de17ac309816d05b2005c0ba86a3002200e4139836a802302bc35286990d461a342f5802d015a00440b883650f9a38a416c8b7d002e045417783c105d2023c0bb861302ea09ca0bbc091084d0456351817106ca1a945be8e290f9a0044056802d0d1a09cc3b8808f0122041408a8426820b023c5a7810482e31a8c056802d01a20daa057c5eb157a0d9459b8b650d4602bc02d80d190fe23fa057cabd06ca23fc35180ad157a0cd46f1403189fa06f2008c5eb00620b6400890ea806317ac018801106ca14d401680af14b63d62018c365066a0c94056802d0cea0a7c6f180d114b600c41bf8c471756306461885611d3e37dc34140d18bd6030e29a80af8896186a056c02d015a0d9405340ad8bd600b43d040719c92212c4a280b101a101760078780805b00fc01680c3030201740578071006a05c41a286890d2a0bf40d7862f015905c60c0805d00e200d414f808d0c1e2822016c0c300ba02bc35186a100e200e401681ab079e2c72016c0c302ee017405786a30d4201c47808dfd030a40940b8802d03e9030e02e80af0d461a846e980c3032e1b3c6fe803900ba02bc35086a3031a065c01a819e835f082c0228a44833f179436785310d121a540cf844f0c362dcc105890f1489067e2f285310c96122430d419780ba00d40cb86071d81065e02e80af0d121a5409882070d461a840c680c31f061f346eb85310a321514105901920c1030e02e80af0d461a840c685310d121a5403880390185060602e80af0a621a8c34486950d4201c401c8181031a25c4061c56d018617ac6ed8edd045618dc85840c3815e15b402e86a30d121a5403884e5102608e40618131204a299a061c56d0a621b3c2f280c31db9060601c803507ee05dc02e80af0d460bf40c080af0b1201742e9822a830b14c458e8df31bf9060618e8979032d05de02e80af0a621a2434a8a83127615b453484e50bd63b740ef86370f8505b634c868d026105ae3e8838712690506623842b1ae104de210820a825704dc5c3812b00e200e401a88ff1bc636442fd4137825601743528071030904ae038805d007200d409586a51b2228dc6ca412b807236340b5817702ca219a012c02522b63282012c025004230ea038c071015f00e40a0405d815e0172037cbf3128d017609584cf00de00e401a805d098e26444c6898911fe) (q (ReplayFast.packedGroup 6 0x1ce0fd83f70072120423f8eb90986118465c88df059100e627b869b0d42431c3bb82332256067c28184c3115a0fdc65c80e106f1005e08888ff00ae01cc00b8039007602bc055802d019634ec5c78e76819702ac01688ff015e015c00b803b06e20c2401f803b07da3c544ba89ab175a326478540ab815e23fc02b80390076032c1ba80aa81971bc447f803f00e600e4029805501ba0364070894706d6199c72584031bc613b4065825f046208b459940cb8a1e183429b8bbb027902be47f835d10fa0d4c056803e80e7005c039834500e6084400b803901ba03640708de3063a0eec23f407380e6084400b83ed1d0e03741828039007623fc02b8809193634e2056cf9101b2037474a844480e7038406c80dd002e0fb42b8803f042200e40298055005a1bc411f864d0ca61dcc5dd853711fe00b44a38de30d2601cc0728a6501ee0bec24840178072005c06580af015a1bd432984f70ee502b60578039002e084406580ad09ee1bd43b9800101d902be05780cb81ba00b406c80ad02ea13dc11540ad88ea044200bc0d901ba005c1f38e05015a054c01f803903e6014c02a80cb169e11cc23a817520ee2802065c08f1a662f7c69d820d193902b605680af86ea32a401c803b06e20a7c6a5401789ee005c06e8039015a0dd440e886f037600ec06c823f06e2056200bc0dd007e014c02a80d9002e05d427b8a00802f02b40dd80dd007e3e4406c80cb06da0c941f3803900a6015401d841b099611d47c480af11fa041419c814f1f2e37042208fad002d053e01c803f00aa00ec6e283c709b2005a082c36d202a29ca065c35b0996062a057c4cb1f7102b606e80390dea00b4056803f00aa014c1b58e4b01960c4400887730992053c33a8f9d019e21f40478a6d015d032e01f8055005a053c01c80dd019603de43e8a6d02aa23fa065c0dd07ce381401680ad06d6199c01f80550dea053c0dd8039099211d423786a901b2069c08240ad81ba23fc4a38039807e014c0268055007616748ae802d007202b410580cb068e053c0dd8a3301ba03644b8831310de03dc34380db017a19248c240f7832e333c10a40cb809a0dac72584991f0e0c42056c0cb042200fc02a803b0b3a00b401c814f037628cc026915d063a02b41b586a30d4e1a4478e80d901ee042c3cf8986829f06ec06c815e815b00ec8ae859d007206b4026821116b228cc0568197029d06b601f8053009a015437a81bb01b20e2a0cbc7cb0dea06ec01d84c908de37b422980d9016d02b6065804d00762d0c06e80ac819701341088b59007200ec2ce802d146645742b88475019601841b582d5041e053e0168d12807300ec2ce802d146601348ae803f029e00e406c80e1047e065c2b8860f08e20e64127836b0d4e1a441f58e7f1f69065e01d859d01b2038401c8a3322ba00b411f8211009a0c740cb836b0d461a9c348810b1f9e39ba0cbc03f00a601541a38313218100e60a7803b109a01348ae803f00a6082c0cb81ad03e200fc23f8129007238aa0cbc03b109a1674026803f00a60924307820103e1053e01d884d009a00fc029814f0416120412481f1032e3c5a124c59d0c5e036c119414f890201341088b5900764574519859d005a15c406582d5029e083e32580da829f0dac1088b59060a018401d8ccf124e369468289fd12aa083c4bf40cb807616740168061146601348ae803f00a6015406586670f9e1a8c3538e4b0c3e0d2407e8dc103060b0c495817681ef00ec2ce802d01b203dc2378b19029e0dac3e540f780761674016803f00a6015489f803b0b3a03640dd804d01f22dec8a380f71e1e10243e5836b06220bd41588402848b023c06a42399992364c547417390420aec2e8416782ce05cc07c422b848a0632055c3711a95023613b808c805f0374055802f211107b617a8402815702ac01d83cb015628cc095803b1a3e408477c850f1f3a10cc8728815005e444c512871700d2034439b847f04e2297461240ab81ba3be42878f9d0866439451988150112347c51280410086034413880ab0372453c36d8e6308ae0fc2085c2b1062502ae1388b1d07ee0e1401983ed149232c2044d0f121ca0222043c56d0fc609a40d4859a80130ec40048086811328cc001c815087207b48288239000630446df8ce918f210b401f81f31e0e1d4c39587191ece033c044400384563e742378455089a106c11c81ed20a200ac023803f1ece280400180ab179e038c6144003982e000c071c15b10f902ae0f980e90bb6320c5db801d04921d2c3dc83fd07f6038c24184850032042c03f881104e602aa124c677188d08e621c81ed20a233bc6e18db91f3a176c20d844d18fe039c115845507fa1ef43aa8ddf1e0d07b6047803f1f3a3d9c872804700562054828857b21e2280412481f3083621f411c9047007e3e747b3822b08c60b244e280e120a215ec40a90e50a1e143402383ad08de11c4878834504e6037c7438bad042225e40f642499ece10e4872881521e2011c0158a0110fa023c6b38d45188108e60aa86b50926056c0748bbe8457411c286907c844b0bdc1cc421f811e0bcc6a3421586fe0012106c52904c636220cdc20d20a2066a106d0e50bf207b651983d71f3a10cc0f6841b1e0a00ac0cd80a50806377c0228059019e08346cd80e9197d08366ef820d011e34da106c0e90a12) (ReplayFast.packedGroup 6 0x7fc23c816304121c5c1a581fd115d00f601f8005000e17541b183e50b6200ec1048717039600f418b90c0807b00142ea85b1000e0d8c01d8717039628cc20d8013002a08f418e863d011e194c0a6401580763f0a009c013000e00b4002803f0412010402180471c161e0c00a8317007a0d342c5833d0c663334109823b0bea373c137816702de3eea01ec03f002a0c5c16e8041000a08240238043002600f450582c300f900f6003802d158e28f40028e0b1fca00fc0f983e50372023c3ba86db08d205d410c803d04b23412043cfd505be2a7a00ac7830082001401f8209008600ec0658015063a4184027803f0412011c0028013063a02848ac86f7069a021c2e9810e810f001403ec5d300f9013e0028e0b000e05140dc847508e619bc0ee816f115d00560028041007e082470580430026001c7f2801503721b6c0ba8790802b0054003802d147a0b5c0098041000a00fc1048e0b1fca0c14027814302ae29ac364807d81ee0fb2027c17512e205e2003c005000e00ec8654007800a01f42c5834d007e028c2ea85d3009e11d4237800711760c7417281c4809f00142e985d5014601f42c9834d007600fc1f6808722b20c5c32981bd1466082438b81991d0e084c027804707be03e4114872703a1071631981db1f99001e00285d30baa01f42c5834d196e021c27e80a308de13dc00283e50baa01f42c985d3051a00ec36381d50112001c22984970389075636380a3010e13dc03e8211000a174c2ea821314660a8a043ca3300fa00141f685d50b26174c14680a30b160d3401f80f108fe066439d80870639066609885f3045a0a8a0c7c1df1d0d028e4c4800500fa164c15f8f29155a028c323407d811e00140c7803f03522624002818f0b1e162401f81a91e52174c0c2806119ea01f4323418f800a0dd46548a33031e0f945878b17011e345a0c7c199031e015c1828178831f28cc002818f043a194c7ea4199946600142e985d5007e0c5c146808f031f001401d8ca906ea00fc0f98d3f2196327c4fe86c2830b063c055400583f600141fb41279db6080a057c35303321ab2043c51503c6080201ecd4119f634946a48d4d007a14ec67285dd0a3e0b02002c1d50a1e049c01a834d0a62021c37a84f70d5a06640578475000902be0ea850f024e00d41a682470a62021c37a84f70d5a066411a8004810f07541a6850f024e00d412385310a6614443538087053e05d427e83f107b20f842de8f1f030a02bc84c8989219632f2043c1d50a1e049c17082470a6200fc104864d0e2e021c19480ec848f07541a6801683f70a5c00b41d5852e005c14b859b0b3a00d437a87db03aa029c1f881fb06aa3bfc156824917c1075614b801703aa16742cd856b0d4e00d43ed915d07e20dac77f8f1f055a091c79480af1311091e2cd856b0b3a1a9c0ea803506d63c7c3ed86f50a7e457423a836b040e15ac18e83f90c723c741888419034a035e143817e810f021c14b915d046a1a4426480350dea14cc1f8831d06d611bc78e80d7197a22341ec8b04810f00fc11a829722ba00d4264836b010e14cc1238f1f0e2e035c65e423593b6199c2b484c915522a8c20d8297006a1bd401f81f3014e27fc2998199063a08d40ed8f94846b0ab411a8c9f1a7e0a6c4e44287808e0eba0ccc3550cce32a203ec5d507da2ab4269858f0b12066403e8476850b1bc45cf41998b1e16240cc425f80c22084052425b86ca3ac203bc07700fe0f8a0eac6a30b3e159c35181d5158d03565a780d4849f18a42fb423b8a2e0b3411d40d78e2e035a126c18d0399059e0b387b08497023c6984249835a21f208fc11f12a907a6164845f20ed027676f8770806f07a404e8036844b17bc11240e9883e03a2119c0dd1a3d049e093859c81371af404d401b876e006a068cdaf01a106fe21a81be84631444142422d8a2a0a62115c2f1073108565548c04841f023c1d341c5838a0e4a106c08f21f907661c481d88403143455b40ef86c203ba0fdc56d05b506fe0d583b8837700fc07f80cb887e08447e180130086011c02080cb006e00a47bc87b1073e06ec0168dab1c163f943c841bb88a20d34137858b1c16330462a823b08fe03c432a85d30ecd06de2c58591142106b63e08846812731dc0ca8092800b001443e41a790fa01840d3400580c200120d3ca6d014904ee047802d0d4604ec43e4197811e062e09d81be82eb0db4016836a82d302c405989451d0e26620acc0dd21dd055e4228e7f079905565b7851709a9054e378868d0c1a29a20a8c6c706be0cc417f414f87b2043a050c62b0141052e03081b703e905261ba813480730e043c687231caa37ac49f401b95162f1400d8c1e800b29b4002400b8076002c01c413d8272187a09bc13700bd04d601790e514662054046411184ee04d2082c993225e269207bc0470295039613189c8819711240b440af88364414761810881571a240a4407380e602ac4bc8d1b007242aa055c0730d4208cc5a7403980e61a84117808f094a13dc4c78ec70d4e00e4347802d009a31341aa4073815600e62ca8593007235fc27b83f700e60134367815707ba124423f8c8d081e068c85688fd007d02ae27b80ab0ba6163c34786a70d36162421d81fb0b9a054401d83ed007211dc26181a9195e023c0c2824d060d02ae1f6857b07ee01cc14f85bd1a71)))) (q (q (ReplayFast.packedGroup 6 0x37401d80cf012e1acc65c86c904ae028402e8017017602648b2808f1a850176050803b012e32e41648003000200fc02a80dd01b2038409485a1014611c4863838f00ba005c228855906dd028e01f805307da00ec04b8cb90d66028402a806d0d92095c1e88003009a000406e8481039e028c8b28d5d1ae2358c6b98d6f17d6359c29d85250abe0c6c2ed870a81470134000803f00a601540f980dd01c243a4226831d02f5028601d809719721b241f686b30592045c036800301ba19fc0668e9506a602642388129032225e47a1409987da16d4000803f01c211fc863801716760d8c1bb4097859201b41f68003000200fc02980d901c2022471b84630a26152c0c788370132112404b8377067e33844d482368133114c0fc80979676100a036c001007e014c02a80d901c200ec07d861f00f60ffc04b845f056a11fc59d90c7154e32e427c809880070134000803f01b2038401d80a1016a428c00180fb0c3e01ec1ff809708be0b8c78680b701321bd465c4003814202d406c80e1005a00fc026823f00020154001838f19fa140c1e190a302da40ec3934003814202d485180d901c200b401f80dd009a005c11f80010076000c29b845309ee35fc03684710de2028c1e2877708a22cec34983b501ad028e05080b5214600fc029805501c20b2483c8e4d014501b600080d901c200b401f804d047e000c2298d7f09ee129429b80a1016a428c23f80bf05920ffc036900d08c241144bc820c817f11fc6698129073a05fa001c0a1016a428c070803f01ba01340008055007643941c8800305c61ac42878cb906a6037c23a846f022e2d3c4c981050dca3d0a05ac0d901c200b401f804d002e08fc000805300aa00ec111801901ea03ec05a80f921ca0b8c6108cdf0422051c05f40f98a6e114c56d84c31afe2bdc205866103ca32ba05ac0e101b200fc02a8053002e088c00c80fb01ea00b4026823f00020e3c4c4853718da060c56d84d3046211e2050c017007e014c02a80d901c2271412d82270885026646084671259022e12980988037006c050808b016a2f443618c0c816b02d44e48bc115da2f3205acbf515da302a050c01b0e361c643cd875303b2070c66d8cd715da32d204bc43103d1020e00080d90d8e1b2414982110169000605082110002020c30c841b012e414401f81f301ba016a063c273002d028682880dd0076100c0508083018e000430c803f00a6015406e80e101f2113c87440f9802e0364070823f0806020c18e80010c4e025c01f805300aa037405d8da10366045400c875b01f639ea065cda1138a37bc16440c780023a3c041c001007e015406e80d901c2032c0fa808309ee43e41a9808309ee01c2041c03f00aa036407080cb03ea0004828805301ba2804063808f032e26241b780911e3e020a063c017007e015406c80e1019607d406e80531402000404b80f906de271416481bf203a031a07cc0dd032d032e22780dd007e014c02a8447140211d43048611012e000400b83ed032e12441b78255042d031e3b88272814700ec86c8cb88143324400b4097812e00ec00088d2812f00ec00085310b2e3d242b4821680030004303809701b203843078aa50141025e07080d901ba00fc02a8053005a08fc000860f0c1a181c7ac8017005a2b6c05d827306ca1a3435290a309f2023c0bb808381f62b22000c03f01b20384016823f00aa025c30980a30422000418e879f018e1a343528699050e005c11e83910105031e06e80bb002d028e05180970c26106c01f805503e603741c8805b969e016a05fc9790335028e06c80e1007e001403980a1805a08fc06e813a812f0364070802d047e037404b804d20be1a8c05f4097969a00b401f8053002e120423e906d07ce00dc1d68193169e069c10880ec810f02444c44083883600fc0f980dd011e21f42b786bb02b62f9203ecbe521aa328a033c36f0269013e7788db2807b181c7508160807308e4052403786ca3dea00ac0610ba20292009c0fd0395001e0648505018a20fa002c015000e001401e8fe500762ce2003ca33000e005447f4007800e001401d8039006e004c7e140398072001c0168015147a2c3c043808f007a001401d8171002625c402c83ef162e38dc5aa907f07ca05bc8404039807e00140478007005a005451e8b0f007a00ec17e8317010e004c0f88fc3062e00b401d8305009e360c4b8846507d210bc1a980670072221c4bd406783a611d442440398dc63c6401c8b8f07ca05a2027c8e9121620bc0588c76807b0054003803d000a16cc01d82111f2a0a4c1308143033a031c7e18b2b1afe061a01eceff007e3a1c0c78bad000a0f9451985b3002a001c0168a3d06fa021c2ea806703fe193409382790ffe057445d845b007a013c10c8e89130201c6252820e809f17644c4808f02110056002803b1466032c0038005002a0fb40dc8d7f0ba600ec2ea858b069a00fc027826d05fa2e240c4831d02861d1c04b8ccc809f001c002801507da06e46bf85d30baa162c1a6803f126214141ab8209199a0c74830804e802b023c00a406783de00fa00ac005002a020c13582fd1dfe00141f2803b060a264c3748070802b001400a801307ca001c01d83051f860634252820c807b2eb403388ba802b0014003858b069a175401f83e50b62004c016803b002a00f479482bf0902) (ReplayFast.packedGroup 6 0x1c27b8059141e234a02cc13b002d012e00380050c2a00b4351802b9102012a014c00108e61c5c18c847509ee0164015802900f7023c04340718056009c01481f30122044404f837f0ef6054c0d9406d800e0eaa02cc00100be0164022907a80c7001c817405d800242aa02ac007070a078482c8e4480a7001c2e24051800e4082026c00107ed00ee003800100a100c600f801b0902106c01d805f026e0f2c0f9800700b5007e00d801d800e22aa00dc01b0df6007404780070bae286c698401d8076017c00d86fb000e175c07f801f1436023c43e80751312040c61e401b807604da00bc59d000f006c0038005033e0f9424081a9007d001e00d83e50baa16c400e800500621acc1f180c9002e2c3c00386c7080607c44878bc6800f007400d80310b620f8c0d58017161e013400283e5012a001a00bc01b0b62007401883e303560f942ea80050b22162c078801700522b7407984050aaa113c6044017803616c400e803107c606ac1f2858b0b2203c40268017000f120464689d5000e0ada00bc01b1466013401f8005003a00c435985b107c606ac01d80c92272175400b81f10b2203141f281b70a2a44e40ce81a515960e940c384350792459404790ec809b006c2d8801d00620f8c064803b10cd00c600285d500360f9401d856b007e00c459c83cd0b6216440788e251cb2053c0c7804d00a500c600d85d50ad6167c298803b000a00fc59c83cd146603fc10580531a3e007400f803b006209245f2403187b60f942d8803b003e37c41ba8031092a04c445a82250ffd014e519801d000a092a00dc01b1afe08cc01d81bb14660074002808f1a6230f45f290ed003e038a012cc3d17ca43b46a88c4303ee328200dc005007e07cc2ea85d31466164c11e801d007617040478ca3188634c40dd8d7f004a30f487685df1aae353c29d801b040a18f41468d5a809b00ec59c801f1e8d007601d8005003a449c89c404b831a02f4200886e803b023c026891508c217541038a33007e152c0f9803b008e3f0c2d88005003a025413280d4803b023c2d885d500a60134519854b1c6e00fc01d80471f86012c11e8591002e1cec04d801d036a17fc0eb405382621184143404d8076001489c404b809616c42c78005008e00fc0d4827b033e153c203847c809702242c986f300760014023803f1a3e067c7e1827f0352099c1d4894d0d1e1a2422d824d0306123200ec005041609a4025401b8a46090a00bc0050b1616448918a190601002e7248061152a0292004c08f05162622001c14506dd000600180dd0002001406340018002006c00b40018016036400180010012431c6fe83e708e6047200dc009001603640018001218e37f4553803f00361bc40d7401b807e0024005801b01b2000c00090c71bfa014c02a803b00ba007489f82c9022e263c7a784f5137e1f4c398804d061225ac49c8359221d017606786ef0dda108a00ec03f0012002c00d80d9000600048638dfd01ba01741648f9106de228c00e8275023215ec4ba897b0cb625ca02ec0090016006c06c80030002431c6fe80dd022e00744c7803f015a0d4c08b805300aa0374054810100e22802026c76d12f5007601d836f114609d42bd833713be196c4158f4e803703640018001218e37f4553803f138a0d441648abf0805002e00b8009001600fc0008aa7000627141a881ed0591002e004805d007e000455390c7121e1be407080d90382187c157800301ba0dbc7c88081059204a445f835307da0e54322820e8013000c06e8017001200141394009807e0024016808f002e08f4001800100a601540f980dd01b2038406780bb04e6082c348869d1466002c2ca858d02be13b46cb86470a3201ec7d3806300350026000806d011e00fc06e8017000609cc5198d9700762cc4108823d00a607cc067807f009a0f9c13e8d7f003a328c5f290ed187a056c004401d809a00fc0f98017047a023c00080dd000609cc519803b1662014c13e80e101b2365c06781390c3e018c6518be5003a01f2026c03f000601b410880e101b2037402a80530002005c0478273146600ec598807b0b9e013423f407f800200fc02a80d90076106c0a58cf50dfa37c203dc23d03e607c477f83ed00f626240a58cf480f7106c4bc8d9c80db037400b800304e6019e002840280bb037405d404d845638aa001c003000200fc06c80e100ba13dc0268067027a20541ff808f022e04244c48475002e089c5a785ff1d95013607080d9007e015402e83e70116381427d84f70002014c01d80fb0c3e0ffc22f8f0f009a10640758223002d013602684f90d8e1b242ba85f101de10cc29b851903c60dea033c00100ba00fc02a8067071e33f2033c05d09ee00fc02a805301ba2804000847508a601b4001804d007e015406e8017063a032c033406d807e01541c8850f0a1a000c02680dd01b203840a4820b036636843ad8b3280bb000401f805300aa0364070805d038e01fc3b8857722d600640d080fb024611fc0368bbb091e093c00b8771007e014c07080d900aa071c03f857722d601b4252804d000214dc56d8a1706a6083a036c0d9007e0154029801901c2068409180fb0742127c35e808280bb0fb40018001007e014c02a80d901c201b402e81a31f22271489f807b08ae135c09e808919ed017603683ed0006013401f805300aa)) (q (ReplayFast.packedGroup 6 0x960008990804321f46c58d28803b007c191401b8002013200cc00100b9001e6ba8007008e358440a83b31ab1001e01f81f3188e35d46558021000e1e6c3aa8e4e800f001c6558065011600fc0f98c470112024482890e5005e35840228d791ae22fbc67f8f07085a03a40ad874b1ad61d943ab8afb1a56150428883be800f00046ac8c471aea1b2c20d8141084a0ecc6b58d6120fe13dc41b8758800300fc018800100d608240138007077a028404181070116028c58e8b890e6e007400080190256120200cc001004e022c0418019008a1cdc0208043000e0564051801b003b01b40dc86db1fbd006e00380010116020c0518159004e006409580ad07da00cc23f80f714961dc2000c00100d200c410482d08003023c0188305003a00ac00d8001004a2d7405a80aa803b006c00e402b8062001c00d802b0116020c0aa820900c644ca015c5b107da006e02880070056015400d8a4d0122020c045804302aa296202ac08f005601b42d183e503e6001c2e08b770f8a016402d805f12a602cc069871d0f5e0f5402a83d280bf02c4039405b800e3cb202cc00707ca01b43e28b77005607cc2e0807500be3cb405c805b148601561cb8d09194500ae03683e5000e023c03d805516ee1f1402c805f005602e4128826300b60e5c651405987ca023c036800716ee168c058805904a201ce14082a50ed501660478059016231dc182801a80b30f9448b808f124a00b402980590dd246148334055800e01cc6f1808d124a13dc02a408d800e01cc6f1802b07ca01ec00380731bc6006c0478305011a31da03dc08f07ca001c05b80730036378c18288ef00f602cc63b40b7811e0f94003801b060a01cc6f188ef00f623e405980d300a61c8447b878b087901ce03680831c0d016e2d58f3d0f460a02012c07300b63c541ae887d005a00946d4895a80b7016c4f98053016b0e1c4f840ab80562d7402d40a381462cba039c8ed123e36a40154071902a066a037c9911316264c4b6830b0f5501a637d80b480a7014c047803900d211d4016801f06a6221c03787890f1a1cc439180d31bd60654765812f10f221d41878f09175a012a037cf1b110901a601c847508e6014c047801f06a629b4034871f0e421cc43c5812f1e3626d2034c0d3032a04bc39887891e362642029c00b00a600e6090801e805301f45d5401f801602dc026802900160014358802d1dda09046938473003e276467e4029807e002c3788285154e01cc356401f80160e342998d148017194c00f8029007200b405f82170cc61994333860d0c92058419780ab0ca602f4303860f0de200fc0458083106e23740e5841700160c9c034806f02fa01c205fc6070c1a124476a8039805200e205ec6070c1a02f476a8491009502f63458216812b001404a40bb800e0cca054c6bd015101ce0028072816f001c09f40b5800e3bc2056c007070901266f4804880df08f403740a98d920542053c007163102065198005012e0912023c0470101021620887ba80b321f4491808500b100f6003804c8017181c167803d1d4215340ef808f024a002a051c0a104e101ae03e80a1000a01aa050c0d11c410006000816a813f000412f409d800206b204dc001049102660008172812f000407f4069800201a2035c00100d500ce0008032812b0004712409180022892046c0011065022e0008716810f0004865408380022ce2040c0011f8501f600080a680f700044164075800220f202fc00110a5016e000885a80b3000442f404f8002211a025c00107e100e600083f280570004418402580022182001c0290002017c0f9905109ee012c01c804f0006286c0158429011a186420d846f00b2023c02d83e519462f945bb826301ca009202dc353060a00040c88f43032a046c78c885680b300e4014800309ee189c364805900022ce456783d9198e127a015c003009e016402584f720a200a4000805f03e6100c07f81810122030427b807500f5000e027803900b2012c27b84fb20a200a400085d700060fc404780f71f8601ec23781e720fa0f8c282805a800713ec02585d7036a013c01c805909ee414401480011672017c03e800315de00ac104828f09361dc2015c00105523f0c27d85d709ee07cc20182ab03be0204237863b02620ba4338814506da00aa040c835091a0302001c00109f6012c2eb807d05523f0c027803904ee09cc3b88221000501f60278059009613dc014800111ae02741398724809f016402584f700021c5c02f80271c42013c58d85c70362034404e8270809f012c27e8e2102ca010402190f109f600048778d1f01a21b6c138845707e20eac2d6804e8073000459c802d1fce00e4214805909ee414403d84f708de00e4214802d009613ec828808f02221a34143805b90fa30f46b48be48073012c82880290072106c00083cb00be07cc02d403980020f2c02f80ff006200b402c804b09ee414401481f3169e029401c8173018101660008717086a2b2402584f709f600a402f8059041601f433286af00ff0044076407d886a00a430c405980021c5c21a8ac909fa06fc18c845d0266012c27b84fb20a200a4108861900020f2c02f86650d5e04c40088181208a4552025c005080600041e581bb000e13dc27d802900b211f47b586890d4613b4126807d01b618e4025407d800a3bcc2f58ecc80b3) (q (ReplayFast.packedGroup 5 0x2540e64011800e003477980050dea13b4201400d801600040048007000a000c00f86f50a2a198414485e5036a17a405d847d06e611b4801806680170024003802b0b2a19943e5800b07b23794248400b80121f2c00380010b2a16340c240038012000400f800b000600d462881a68017002400e8003800e002437a802b031e000c14440078012007c00086f5006a001c79480a7004e02bc0428988800f002400080351c7e3dec00384ad043d002600480011e521a8c01a808f0c8e2622004c00d04220044000825d08e6002c77d89d900110046006800100560c74008803708fa1bd43cf8ae509fa38a408583df0435004600680010dea00d403f8772801b0084008800d000222f2008c00d000200d41a98015013e0aec1c0878b0fc20184052802b1d0e014c08f8e5f1325003601180110dea1aa433186670032005c2a581df05c600ac01a836b07ae0032008c00b004e004405285f906a6000401a8033002a0e0437687890f1620343f08993126e154c35c8642804f000412e40118022002c4bc40238022008c34686f509d1008e37a86a90cc604340088049005500460008011025211f4010c00b028d005e37a85371f45004600b82ff00221bd435480a9000204344b08019030600044c4401980023e7200bc62f0c72004e23e80018002002c5a780190f1211bc00b898a8003000400388fe8003000423a803f03e62d3c040400189921bd4015847508de00040098c51064601c2009c089005e1aa433182e31c5a39e4006c27300ee0032000c46f08ea13243588353006e1bd401f801312f2023c1c08789101a0002009c6b106a60b8c7688e2d0a6e3e8c0f18a030026114c08b8101011e2d3c5e9401386060cc400984528033023c21e90bb004d005e40680250f56264a003c23d0032005c00c8057000e08f40184019805a008c014847508de264c01c8087007a006402b802d047a01f45f58bab17c600944c58315004100e637a8019007600b411e844b0ee500a601e8989005a01847a2802d00ae08f40144023804600e42404023805a08f401c80430c16383c061843500fa182c3098993083600f400c80570076001c5f58bab11ce2fb45f18be91d2e1474073879300461dbc3dc8be10d3200443468bdd0bc60b1c096830d17ce01045ef4043803200ec09086b0807b08f4016809a807708f401d803d0d421a8c02b8043089e062a021c03d001608f4053403d800a00b402b823d007600f443e809d17be025c117403d807a015c5198cf5131211d40278387132501066f188d71d8a18dc18e4001800201ba00ac001002900ce0008098806300041b8402b8002012a013c00113e9) (ReplayFast.packedGroup 3 0x3003600044ca40039bbe23240128003000a24f2001c003009d00160278025057600ac5d687150125000e05882a70b4e1bb415c8f1905060c140e4820b1191000627b8001000e00247bd80030dea1abc33190230012000413b800680031bd4000800b0012001c2c6800d079a003c01583db11c6001400f803509fa044c0e6847d001600340048079000a007c000837312f100360088009000e00ac0068ef30746007c009401180221a240038595001200ac00684910016001400f80010dea08541f1819d002a0dcc23e40158dea0024001801f006a07ac013800512f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33252 : (runProg 6 (evenMask 217) (s33252,get4 s33252 0) p33252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h68 h76 h82 h88 h90 h96 h100 h102 h104 h108 h116
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4385 u26 26) u38 38) u90 90) u102 102)
  have u81 := (R (R (R (R Z4386 u26 26) u38 38) u90 90) u102 102)
  have u33 := (R (R (R (R Z4387 u26 26) u38 38) u90 90) u102 102)
  have u97 := (R (R (R (R Z4388 u26 26) u38 38) u90 90) u102 102)
  have u12 := (R (R (R (R (R Z4970 u26 26) u38 38) u76 76) u90 90) u102 102)
  have u32 := (R (R (R (R (R Z5533 u26 26) u38 38) u90 90) u96 96) u102 102)
  have u36 := (R (R (R (R (R Z5542 u26 26) u38 38) u90 90) u100 100) u102 102)
  have u16 := (R u32 (R u15 (R u12 Z764 12) 15) 32)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s33252 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3832,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z981,Z5836,Z981,Z981⟩,⟨Z2110,Z6983,Z2110,Z2110⟩,(R Z2989 u26 26)⟩,⟨⟨Z244,(R (R Z5109 u26 26) u90 90),Z244,Z244⟩,⟨(R Z1153 u31 31),(R (R Z6178 u82 82) u88 88),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z7169,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3199⟩,⟨⟨Z459,(R (R Z5332 u26 26) u90 90),Z459,Z459⟩,⟨Z1392,Z6402,Z1392,Z1392⟩,⟨(R u49 Z2510 49),(R Z7340 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3318⟩,⟨⟨Z716,(R (R Z5528 u26 26) u90 90),Z716,Z716⟩,⟨(R u32 (R (R Z1627 u16 16) u31 31) 32),(R Z6620 u116 116),(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u32 (R (R Z1627 u16 16) u31 31) 32)⟩,⟨(R Z2776 u38 38),(R Z7640 u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4754 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1051,Z6042,Z1051,Z1051⟩,⟨Z2143,(R Z7044 u82 82),Z2143,Z2143⟩,(R u63 Z3024 63)⟩,⟨⟨Z294,(R (R Z5164 u38 38) u102 102),Z294,Z294⟩,⟨Z1188,(R Z6232 u82 82),Z1188,Z1188⟩,⟨Z2345,(R (R Z7205 u82 82) u88 88),Z2345,Z2345⟩,Z3220⟩,⟨⟨(R u79 Z550 79),(R (R Z5387 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6454,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2544 49),Z7442,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3395⟩,⟨⟨(R u79 Z746 79),(R (R Z5569 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1791 u33 33),(R Z6704 u116 116),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R Z2805 u102 102),Z7696,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3656⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4807,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1078,Z6098,Z1078,Z1078⟩,⟨Z2171,(R Z7089 u88 88),Z2171,Z2171⟩,(R Z3092 u44 44)⟩,⟨⟨(R u79 Z335 79),Z5219,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1247,(R Z6294 u88 88),Z1247,Z1247⟩,⟨Z2378,(R Z7238 u82 82),Z2378,Z2378⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z5424 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1490,(R Z6522 u116 116),Z1490,Z1490⟩,⟨(R u49 Z2610 49),(R Z7513 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3462⟩,⟨⟨(R (R Z886 u17 17) u26 26),(R (R Z5623 u38 38) u102 102),(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6905 u82 82),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2859,(R Z7850 u116 116),Z2859,Z2859⟩,Z3719⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),(R (R Z4875 u38 38) u102 102),(R (R (R u68 Z193 68) u76 76) u100 100),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨Z1094,Z6134,Z1094,Z1094⟩,⟨(R u108 Z2223 108),Z7124,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u104 (R u68 Z397 68) 104),(R (R Z5281 u38 38) u102 102),(R u104 (R u68 Z397 68) 104),(R u104 (R u68 Z397 68) 104)⟩,⟨Z1344,Z6348,Z1344,Z1344⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7264 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3267 63)⟩,⟨⟨(R Z694 u16 16),Z5496,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u32 Z1516 32),Z6568,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2707 49),(R Z7537 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3519⟩,⟨⟨Z951,(R (R Z5799 u38 38) u102 102),Z951,Z951⟩,⟨(R u104 Z2013 104),(R Z6948 u88 88),(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u49 Z2930 49),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),Z5859,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2116,Z6991,Z2116,Z2116⟩,Z2994⟩,⟨⟨(R Z269 u38 38),(R (R Z5118 u38 38) u102 102),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1168,(R Z6194 u82 82),Z1168,Z1168⟩,⟨Z2326,(R (R Z7174 u82 82) u88 88),Z2326,Z2326⟩,Z3208⟩,⟨⟨Z503,(R (R Z5337 u26 26) u90 90),Z503,Z503⟩,⟨(R u32 (R u12 Z1400 12) 32),Z6414,(R u32 (R u12 Z1400 12) 32),(R u32 (R u12 Z1400 12) 32)⟩,⟨(R u49 Z2518 49),(R Z7402 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3325⟩,⟨⟨Z720,(R (R (R (R Z5552 u26 26) u38 38) u90 90) u102 102),Z720,Z720⟩,⟨Z1712,Z6660,Z1712,Z1712⟩,⟨Z2781,(R Z7649 u116 116),Z2781,Z2781⟩,Z3616⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4775 u38 38) u102 102),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1058,Z6058,Z1058,Z1058⟩,⟨Z2153,(R Z7051 u82 82),Z2153,Z2153⟩,(R u127 Z3045 127)⟩,⟨⟨(R Z298 u102 102),(R (R Z5194 u26 26) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u32 Z1193 32),Z6246,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2351,(R (R (R Z7212 u82 82) u88 88) u116 116),Z2351,Z2351⟩,Z3224⟩,⟨⟨(R u79 Z557 79),Z5398,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1464,Z6462,Z1464,Z1464⟩,⟨(R u49 Z2548 49),(R (R Z7498 u88 88) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3417⟩,⟨⟨(R u79 Z750 79),(R (R Z5578 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6884 u82 82),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u63 Z2824 63),Z7729,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4819 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1082,Z6108,Z1082,Z1082⟩,⟨(R u108 Z2175 108),(R Z7094 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u108 Z3100 108)⟩,⟨⟨(R u79 Z344 79),(R (R (R (R Z5226 u26 26) u38 38) u90 90) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1260 u17 17) u26 26),Z6310,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2386,(R Z7244 u82 82),Z2386,Z2386⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z5430 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1494,Z6536,Z1494,Z1494⟩,⟨(R u113 Z2635 113),(R (R Z7519 u88 88) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3467⟩,⟨⟨Z917,Z5650,Z917,Z917⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6911 u82 82),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R Z2880 u40 40),Z3745⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4901,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1111,Z6146,Z1111,Z1111⟩,⟨Z2231,Z7131,Z2231,Z2231⟩,(R u127 Z3162 127)⟩,⟨⟨(R u1 Z424 1),(R (R Z5313 u26 26) u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1366 u31 31),(R Z6362 u88 88),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7281 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z704,Z5506,Z704,Z704⟩,⟨Z1546,Z6580,Z1546,Z1546⟩,⟨(R u113 Z2731 113),(R (R Z7554 u88 88) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3538⟩,⟨⟨(R Z964 u81 81),(R (R Z5804 u38 38) u102 102),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u104 Z2066 104),(R Z6953 u88 88),(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u113 Z2946 113),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,Z5869,Z1031,Z1031⟩,⟨(R Z2130 u97 97),Z7025,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3005⟩,⟨⟨(R Z273 u38 38),Z5135,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1179 u88 88),(R Z6202 u82 82),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2330,(R (R Z7188 u82 82) u88 88),Z2330,Z2330⟩,Z3212⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5348,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 Z1412 32),Z6434,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2527 113),(R Z7409 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3345⟩,⟨⟨(R u15 Z731 15),(R (R (R (R Z5556 u26 26) u38 38) u90 90) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6670,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨Z2792,(R Z7664 u116 116),Z2792,Z2792⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4790 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1069,Z6068,Z1069,Z1069⟩,⟨(R u108 Z2163 108),(R Z7068 u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u127 Z3056 127)⟩,⟨⟨(R u15 Z308 15),Z5202,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u32 Z1197 32),Z6260,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2360,(R Z7218 u82 82),Z2360,Z2360⟩,Z3228⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z5408,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R Z1470 u31 31),Z6494,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2572 113),(R Z7503 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3434⟩,⟨⟨(R u79 Z754 79),(R (R Z5589 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1817 u97 97),Z6891,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u127 Z2840 127),(R Z7763 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4835,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1086,(R Z6116 u88 88),Z1086,Z1086⟩,⟨Z2182,Z7112,Z2182,Z2182⟩,Z3110⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z5232 u26 26) u90 90),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1280,Z6318,Z1280,Z1280⟩,⟨(R Z2395 u102 102),(R Z7248 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 Z3258 127)⟩,⟨⟨Z669,Z5453,Z669,Z669⟩,⟨Z1499,Z6548,Z1499,Z1499⟩,⟨(R u36 Z2657 36),(R Z7523 u88 88),(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3493⟩,⟨⟨Z934,(R (R Z5679 u38 38) u102 102),Z934,Z934⟩,⟨Z1977,(R Z6916 u82 82),Z1977,Z1977⟩,(R Z2885 u40 40),Z3759⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5083,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z6158 u116 116),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u108 Z2271 108),Z7144,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z440 65),Z5320,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1375,(R Z6370 u88 88),Z1375,Z1375⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7289 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R u127 Z3291 127)⟩,⟨⟨Z708,(R (R Z5515 u26 26) u90 90),Z708,Z708⟩,⟨(R Z1550 u96 96),(R Z6592 u116 116),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2739 113),(R Z7562 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3555⟩,⟨⟨(R Z969 u81 81),(R (R Z5812 u38 38) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z6958 u88 88),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,(R u113 Z2955 113),Z3813⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3875,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1044 u17 17),Z5915,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R Z2135 u97 97),(R (R Z7039 u82 82) u88 88),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R Z3014 u90 90)⟩,⟨⟨Z284,(R (R Z5160 u38 38) u102 102),Z284,Z284⟩,⟨(R u32 Z1184 32),(R (R Z6222 u82 82) u116 116),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2341,(R Z7200 u82 82),Z2341,Z2341⟩,Z3216⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5383 u38 38) u102 102),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6442,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7432,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3378⟩,⟨⟨(R u79 Z742 79),(R (R Z5562 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1770 36),Z6696,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2801,(R Z7682 u116 116),Z2801,Z2801⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4796,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1074 u81 81),Z6088,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2167,(R Z7084 u88 88),Z2167,Z2167⟩,(R u127 Z3063 127)⟩,⟨⟨(R u15 Z320 15),Z5209,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1201,(R Z6282 u116 116),Z1201,Z1201⟩,⟨(R Z2370 u38 38),(R Z7232 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z621 15),(R (R Z5418 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1480,Z6502,Z1480,Z1480⟩,⟨Z2594,(R (R Z7509 u88 88) u116 116),Z2594,Z2594⟩,Z3451⟩,⟨⟨(R u79 Z788 79),(R (R Z5619 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R u36 (R Z1844 u4 4) 36) u40 40) u44 44),Z6900,(R (R (R u36 (R Z1844 u4 4) 36) u40 40) u44 44),(R (R (R u36 (R Z1844 u4 4) 36) u40 40) u44 44)⟩,⟨(R u127 Z2849 127),Z7838,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3697⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),(R (R Z4871 u38 38) u102 102),(R (R (R u68 Z189 68) u76 76) u100 100),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨Z1090,Z6126,Z1090,Z1090⟩,⟨(R Z2214 u44 44),Z7118,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3124⟩,⟨⟨(R u104 (R u68 Z386 68) 104),Z5245,(R u104 (R u68 Z386 68) 104),(R u104 (R u68 Z386 68) 104)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6338 u116 116),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2399 u102 102),(R Z7255 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u127 Z3262 127)⟩,⟨⟨Z688,(R (R Z5478 u38 38) u102 102),Z688,Z688⟩,⟨(R u32 Z1504 32),(R Z6560 u116 116),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u36 Z2667 36),(R Z7529 u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3500⟩,⟨⟨(R Z941 u17 17),(R (R Z5793 u38 38) u102 102),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u104 Z2006 104),Z6935,(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z2912,Z3763⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5102 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1129,Z6166,Z1129,Z1129⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z7161,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3194⟩,⟨⟨(R u65 Z449 65),Z5326,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1387,(R (R Z6390 u88 88) u116 116),Z1387,Z1387⟩,⟨(R u108 Z2493 108),(R Z7308 u88 88),(R u108 Z2493 108),(R u108 Z2493 108)⟩,(R u127 Z3296 127)⟩,⟨⟨Z712,(R (R Z5519 u26 26) u90 90),Z712,Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6600,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2750,(R Z7566 u88 88),Z2750,Z2750⟩,Z3575⟩,⟨⟨Z974,(R (R Z5816 u38 38) u102 102),Z974,Z974⟩,⟨Z2083,Z6978,Z2083,Z2083⟩,Z2965,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3842,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z983,Z5847,Z983,Z983⟩,⟨Z2112,Z6986,Z2112,Z2112⟩,(R Z2990 u26 26)⟩,⟨⟨Z247,(R (R Z5111 u26 26) u90 90),Z247,Z247⟩,⟨(R Z1154 u31 31),(R Z6182 u82 82),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2295,(R Z7170 u116 116),Z2295,Z2295⟩,Z3200⟩,⟨⟨(R u12 Z472 12),(R (R Z5333 u26 26) u90 90),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1393,Z6406,Z1393,Z1393⟩,⟨(R u49 Z2511 49),(R Z7399 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3320⟩,⟨⟨Z717,(R (R Z5529 u26 26) u90 90),Z717,Z717⟩,⟨(R u32 (R (R Z1629 u16 16) u31 31) 32),Z6622,(R u32 (R (R Z1629 u16 16) u31 31) 32),(R u32 (R (R Z1629 u16 16) u31 31) 32)⟩,⟨(R Z2777 u38 38),Z7641,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4768,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1052,(R Z6046 u88 88),Z1052,Z1052⟩,⟨Z2144,(R Z7047 u82 82),Z2144,Z2144⟩,(R u63 Z3025 63)⟩,⟨⟨(R Z295 u102 102),Z5175,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u32 Z1190 32),(R Z6238 u88 88),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2347,(R (R Z7206 u82 82) u88 88),Z2347,Z2347⟩,Z3221⟩,⟨⟨(R u79 Z551 79),(R (R Z5388 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6456,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2545 49),(R Z7489 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3397⟩,⟨⟨(R u79 Z747 79),(R (R Z5571 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,(R Z6706 u116 116),Z1808,Z1808⟩,⟨Z2806,Z7701,Z2806,Z2806⟩,Z3658⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4810,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1079,(R Z6102 u82 82),Z1079,Z1079⟩,⟨Z2172,(R Z7091 u88 88),Z2172,Z2172⟩,Z3093⟩,⟨⟨(R u79 Z340 79),Z5221,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1248,Z6298,Z1248,Z1248⟩,⟨Z2380,(R Z7239 u82 82),Z2380,Z2380⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z5426 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1491,Z6526,Z1491,Z1491⟩,⟨(R u113 Z2632 113),(R Z7514 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3463⟩,⟨⟨(R Z887 u17 17),(R (R Z5624 u38 38) u102 102),(R Z887 u17 17),(R Z887 u17 17)⟩,⟨(R Z1897 u33 33),(R Z6906 u82 82),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2872,Z7851,Z2872,Z2872⟩,Z3724⟩⟩,⟨⟨⟨Z194,Z4880,Z194,Z194⟩,⟨Z1095,Z6136,Z1095,Z1095⟩,⟨(R u108 Z2224 108),(R Z7125 u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u127 Z3152 127)⟩,⟨⟨Z406,(R (R Z5282 u38 38) u102 102),Z406,Z406⟩,⟨Z1355,(R Z6350 u88 88),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7270 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R Z695 u16 16),Z5503,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1534,Z6570,Z1534,Z1534⟩,⟨(R u49 Z2713 49),(R Z7542 u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3521⟩,⟨⟨Z952,(R (R Z5800 u38 38) u102 102),Z952,Z952⟩,⟨Z2029,(R Z6949 u88 88),Z2029,Z2029⟩,(R u49 Z2932 49),Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3858,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5860,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2119,(R Z6998 u116 116),Z2119,Z2119⟩,Z2997⟩,⟨⟨(R Z270 u38 38),Z5124,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1171,(R Z6196 u82 82),Z1171,Z1171⟩,⟨Z2327,(R Z7176 u82 82),Z2327,Z2327⟩,Z3209⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5339 u26 26) u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u32 Z1401 32),Z6416,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7405 u88 88),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3326⟩,⟨⟨Z721,(R (R (R (R Z5553 u26 26) u38 38) u90 90) u102 102),Z721,Z721⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z6662 u116 116),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨Z2783,Z7650,Z2783,Z2783⟩,Z3617⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4781,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1063,Z6062,Z1063,Z1063⟩,⟨Z2154,(R Z7052 u82 82),Z2154,Z2154⟩,(R u127 Z3049 127)⟩,⟨⟨(R Z299 u102 102),Z5195,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1194,Z6248,Z1194,Z1194⟩,⟨Z2352,(R (R Z7213 u82 82) u88 88),Z2352,Z2352⟩,Z3225⟩,⟨⟨(R Z562 u76 76),Z5400,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1465,Z6478,Z1465,Z1465⟩,⟨(R u49 Z2549 49),(R Z7499 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3418⟩,⟨⟨(R u79 Z751 79),(R (R Z5581 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6887 u88 88),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u63 Z2826 63),Z7755,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4822 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1083,Z6110,Z1083,Z1083⟩,⟨(R u108 Z2176 108),Z7107,(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3101⟩,⟨⟨(R u79 Z346 79),(R (R Z5228 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1273,Z6312,Z1273,Z1273⟩,⟨Z2387,(R (R Z7245 u82 82) u116 116),Z2387,Z2387⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z658 79),Z5436,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1495,Z6538,Z1495,Z1495⟩,⟨(R u113 Z2636 113),(R Z7520 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3488⟩,⟨⟨Z922,(R (R Z5673 u38 38) u102 102),Z922,Z922⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6913 u82 82),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R Z2882 u40 40),Z3746⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5059 u26 26) u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1112,Z6148,Z1112,Z1112⟩,⟨Z2235,Z7133,Z2235,Z2235⟩,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z426 1),Z5314,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1369,(R Z6364 u88 88),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7282 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3272 63)⟩,⟨⟨Z705,(R (R Z5509 u26 26) u90 90),Z705,Z705⟩,⟨(R (R Z1547 u90 90) u96 96),Z6586,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2732 113),(R Z7555 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3542⟩,⟨⟨(R Z965 u81 81),(R (R Z5807 u38 38) u102 102),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u104 Z2076 104),(R Z6955 u88 88),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u113 Z2947 113),Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1032,Z5870,Z1032,Z1032⟩,⟨(R Z2131 u97 97),Z7032,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3008⟩,⟨⟨Z275,(R (R Z5157 u38 38) u102 102),Z275,Z275⟩,⟨(R Z1180 u88 88),(R Z6210 u82 82),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2331,(R Z7190 u82 82),Z2331,Z2331⟩,Z3213⟩,⟨⟨(R Z510 u90 90),Z5350,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 (R u12 Z1413 12) 32),Z6436,(R u32 (R u12 Z1413 12) 32),(R u32 (R u12 Z1413 12) 32)⟩,⟨(R u113 Z2530 113),(R Z7410 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3372⟩,⟨⟨(R u15 Z732 15),(R (R (R (R Z5557 u26 26) u38 38) u90 90) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z6690 u116 116),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2794,Z7674,Z2794,Z2794⟩,Z3632⟩⟩,⟨⟨⟨Z88,Z4791,Z88,Z88⟩,⟨(R Z1070 u81 81),Z6070,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u108 Z2164 108),Z7071,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u127 Z3057 127)⟩,⟨⟨(R u15 Z309 15),Z5205,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1198,Z6264,Z1198,Z1198⟩,⟨Z2361,(R Z7227 u82 82),Z2361,Z2361⟩,Z3229⟩,⟨⟨(R (R (R u12 (R Z590 u4 4) 12) u16 16) u44 44),Z5411,(R (R (R u12 (R Z590 u4 4) 12) u16 16) u44 44),(R (R (R u12 (R Z590 u4 4) 12) u16 16) u44 44)⟩,⟨(R Z1471 u31 31),Z6496,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2573 113),(R Z7504 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3436⟩,⟨⟨(R u79 Z755 79),Z5591,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1821 36),Z6892,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u127 Z2841 127),Z7765,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4868 u38 38) u102 102),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1087,Z6118,Z1087,Z1087⟩,⟨Z2187,Z7114,Z2187,Z2187⟩,(R u108 Z3113 108)⟩,⟨⟨(R (R (R Z378 u4 4) u16 16) u40 40),(R (R Z5234 u26 26) u90 90),(R (R (R Z378 u4 4) u16 16) u40 40),(R (R (R Z378 u4 4) u16 16) u40 40)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6326,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2396 u102 102),(R Z7251 u82 82),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u127 Z3259 127)⟩,⟨⟨Z671,(R (R Z5473 u38 38) u102 102),Z671,Z671⟩,⟨Z1500,Z6554,Z1500,Z1500⟩,⟨(R u36 Z2664 36),(R Z7525 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3495⟩,⟨⟨Z935,Z5683,Z935,Z935⟩,⟨(R Z2001 u40 40),Z6930,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u104 Z2888 104),Z3760⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5084,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z6160 u116 116),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u108 Z2274 108),Z7150,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3175⟩,⟨⟨(R u65 Z441 65),Z5323,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1376,(R Z6378 u88 88),Z1376,Z1376⟩,⟨(R (R Z2477 u16 16) u44 44),(R (R Z7290 u82 82) u116 116),(R (R Z2477 u16 16) u44 44),(R (R Z2477 u16 16) u44 44)⟩,(R u127 Z3292 127)⟩,⟨⟨Z709,(R (R Z5516 u26 26) u90 90),Z709,Z709⟩,⟨(R Z1551 u90 90),Z6594,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2743 113),(R Z7563 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3557⟩,⟨⟨Z970,(R (R Z5813 u38 38) u102 102),Z970,Z970⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6971,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,(R u113 Z2956 113),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1045 u17 17),Z6030,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z2136,(R Z7041 u82 82),Z2136,Z2136⟩,(R Z3015 u90 90)⟩,⟨⟨Z285,(R (R Z5161 u38 38) u102 102),Z285,Z285⟩,⟨Z1185,(R (R Z6224 u82 82) u116 116),Z1185,Z1185⟩,⟨Z2342,(R (R Z7202 u82 82) u88 88),Z2342,Z2342⟩,Z3217⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5384 u38 38) u102 102),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6446,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2541,Z7434,Z2541,Z2541⟩,Z3380⟩,⟨⟨(R u79 Z743 79),(R (R Z5563 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1773 36),Z6698,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2802 u102 102),Z7683,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4797,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1075 u81 81),(R Z6090 u116 116),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2168,(R Z7085 u88 88),Z2168,Z2168⟩,Z3068⟩,⟨⟨(R u79 Z328 79),Z5210,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u32 Z1202 32),Z6286,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2374 u38 38),(R Z7234 u82 82),(R Z2374 u38 38),(R Z2374 u38 38)⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨(R u15 Z622 15),(R (R Z5419 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1481,Z6510,Z1481,Z1481⟩,⟨(R u49 Z2597 49),(R Z7510 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3452⟩,⟨⟨(R u79 Z793 79),(R (R Z5620 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,(R Z6901 u82 82),Z1871,Z1871⟩,⟨(R u127 Z2850 127),Z7839,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3703⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),(R (R Z4872 u38 38) u102 102),(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨Z1091,Z6128,Z1091,Z1091⟩,⟨(R u108 Z2217 108),Z7119,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u68 Z390 68),Z5257,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R Z1287 u81 81),(R Z6340 u116 116),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2400 u102 102),(R Z7256 u82 82),(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u127 Z3263 127)⟩,⟨⟨Z689,(R (R Z5480 u38 38) u102 102),Z689,Z689⟩,⟨Z1510,Z6562,Z1510,Z1510⟩,⟨Z2669,(R Z7530 u88 88),Z2669,Z2669⟩,Z3505⟩,⟨⟨Z948,(R (R Z5796 u38 38) u102 102),Z948,Z948⟩,⟨(R u104 Z2007 104),Z6944,(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u49 Z2920 49),Z3765⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5103 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1130,(R Z6170 u82 82),Z1130,Z1130⟩,⟨(R u108 (R Z2291 u76 76) 108),Z7162,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3195⟩,⟨⟨(R u65 Z450 65),(R (R Z5327 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1388,(R (R Z6392 u88 88) u116 116),Z1388,Z1388⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z7309 u88 88),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,(R u127 Z3298 127)⟩,⟨⟨Z713,(R (R Z5520 u26 26) u90 90),Z713,Z713⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6608,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2753,Z7633,Z2753,Z2753⟩,Z3578⟩,⟨⟨Z975,Z5828,Z975,Z975⟩,⟨(R Z2104 u33 33),(R Z6979 u116 116),(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z2977,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3847,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z985,Z5851,Z985,Z985⟩,⟨Z2113,(R Z6989 u116 116),Z2113,Z2113⟩,(R Z2991 u26 26)⟩,⟨⟨Z261,(R (R Z5112 u26 26) u90 90),Z261,Z261⟩,⟨(R Z1155 u31 31),(R Z6186 u82 82),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2300,(R Z7171 u116 116),Z2300,Z2300⟩,Z3201⟩,⟨⟨(R Z484 u26 26),(R (R Z5334 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1394,Z6410,Z1394,Z1394⟩,⟨(R u49 Z2514 49),(R Z7400 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3323⟩,⟨⟨Z718,(R (R Z5531 u26 26) u90 90),Z718,Z718⟩,⟨(R u32 (R (R Z1630 u16 16) u31 31) 32),Z6626,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R u32 (R (R Z1630 u16 16) u31 31) 32)⟩,⟨(R Z2778 u38 38),Z7646,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4769,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1053,Z6050,Z1053,Z1053⟩,⟨Z2145,(R Z7049 u82 82),Z2145,Z2145⟩,(R u63 Z3036 63)⟩,⟨⟨(R Z296 u102 102),Z5187,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u32 Z1191 32),Z6242,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2348,(R (R Z7209 u82 82) u88 88),Z2348,Z2348⟩,Z3222⟩,⟨⟨(R u79 Z555 79),(R (R Z5389 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,Z6458,Z1447,Z1447⟩,⟨(R u49 Z2546 49),(R Z7490 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3399⟩,⟨⟨(R u79 Z748 79),(R (R Z5574 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1809,(R Z6708 u116 116),Z1809,Z1809⟩,⟨(R u63 Z2814 63),(R Z7727 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3660⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4811,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1080,(R Z6104 u82 82),Z1080,Z1080⟩,⟨(R u108 Z2173 108),(R (R Z7092 u88 88) u116 116),(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R Z3094 u44 44)⟩,⟨⟨(R u79 Z341 79),(R (R Z5222 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1256 u17 17) u26 26),Z6302,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2381,(R Z7240 u82 82),Z2381,Z2381⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z5427 u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1492,Z6530,Z1492,Z1492⟩,⟨(R u113 Z2633 113),(R Z7516 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3464⟩,⟨⟨(R (R Z888 u17 17) u26 26),Z5640,(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨Z1912,(R Z6907 u82 82),Z1912,Z1912⟩,Z2874,Z3737⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4886,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1096,Z6138,Z1096,Z1096⟩,⟨(R u108 Z2225 108),Z7126,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5283 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1356,(R Z6354 u88 88),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7279 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3269 63)⟩,⟨⟨Z702,Z5504,Z702,Z702⟩,⟨Z1535,Z6572,Z1535,Z1535⟩,⟨(R u49 Z2719 49),(R (R Z7543 u88 88) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3525⟩,⟨⟨Z960,(R (R Z5801 u38 38) u102 102),Z960,Z960⟩,⟨(R u104 Z2064 104),(R Z6950 u88 88),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u113 Z2940 113),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,Z5861,Z1023,Z1023⟩,⟨Z2121,Z7000,Z2121,Z2121⟩,Z3002⟩,⟨⟨(R Z271 u38 38),Z5125,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1176 u88 88),(R Z6198 u82 82),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2328,(R (R Z7185 u82 82) u116 116),Z2328,Z2328⟩,Z3210⟩,⟨⟨(R Z507 u76 76),(R (R Z5343 u38 38) u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u12 Z1404 12),Z6418,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u113 Z2525 113),(R Z7407 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3327⟩,⟨⟨Z722,(R (R (R (R Z5554 u26 26) u38 38) u90 90) u102 102),Z722,Z722⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R Z6664 u116 116),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨Z2788,Z7651,Z2788,Z2788⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4784,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1064,Z6064,Z1064,Z1064⟩,⟨Z2155,Z7057,Z2155,Z2155⟩,(R u127 Z3050 127)⟩,⟨⟨Z300,(R (R Z5199 u38 38) u102 102),Z300,Z300⟩,⟨Z1195,Z6254,Z1195,Z1195⟩,⟨Z2355,(R (R Z7214 u82 82) u88 88),Z2355,Z2355⟩,Z3226⟩,⟨⟨(R u12 Z568 12),Z5404,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R Z1468 u31 31),(R Z6482 u116 116),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u49 Z2550 49),(R Z7501 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3420⟩,⟨⟨(R u79 Z752 79),(R (R Z5583 u26 26) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6889,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u127 Z2834 127),(R Z7756 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4823 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1084,Z6112,Z1084,Z1084⟩,⟨(R u108 Z2177 108),Z7108,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u108 Z3107 108)⟩,⟨⟨Z349,(R (R Z5229 u26 26) u90 90),Z349,Z349⟩,⟨Z1274,Z6314,Z1274,Z1274⟩,⟨Z2390,(R Z7246 u82 82),Z2390,Z2390⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z659 79),(R (R Z5445 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1496,Z6540,Z1496,Z1496⟩,⟨(R Z2645 u116 116),(R Z7521 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3489⟩,⟨⟨Z925,(R (R Z5677 u38 38) u102 102),Z925,Z925⟩,⟨(R (R Z1922 u97 97) u102 102),(R (R Z6914 u82 82) u116 116),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,(R Z2883 u40 40),Z3756⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5074 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1122,Z6154,Z1122,Z1122⟩,⟨Z2241,(R Z7134 u116 116),Z2241,Z2241⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z5318 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,(R Z6366 u88 88),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7287 u82 82) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z706,(R (R (R (R Z5512 u26 26) u38 38) u90 90) u102 102),Z706,Z706⟩,⟨(R (R Z1548 u90 90) u96 96),Z6588,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2733 113),(R Z7556 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3547⟩,⟨⟨(R Z966 u81 81),(R (R Z5810 u38 38) u102 102),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R (R Z6956 u88 88) u116 116),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,(R u113 Z2952 113),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1037,(R Z5887 u82 82),Z1037,Z1037⟩,⟨(R Z2133 u97 97),(R Z7034 u116 116),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3012⟩,⟨⟨Z276,(R (R Z5158 u38 38) u102 102),Z276,Z276⟩,⟨Z1181,(R Z6218 u82 82),Z1181,Z1181⟩,⟨Z2338,(R Z7191 u82 82),Z2338,Z2338⟩,Z3214⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5356,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u12 Z1414 12),(R Z6438 u116 116),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u113 Z2531 113),Z7423,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3375⟩,⟨⟨(R u15 Z735 15),(R (R (R (R Z5558 u26 26) u38 38) u90 90) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z6692 u116 116),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2797,(R Z7675 u116 116),Z2797,Z2797⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4792,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1071 u81 81),Z6078,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u108 Z2165 108),Z7081,(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u15 Z315 15),Z5206,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u32 Z1199 32),Z6270,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2364,(R Z7228 u82 82),Z2364,Z2364⟩,(R u63 Z3233 63)⟩,⟨⟨(R (R (R u12 (R Z591 u4 4) 12) u16 16) u44 44),Z5413,(R (R (R u12 (R Z591 u4 4) 12) u16 16) u44 44),(R (R (R u12 (R Z591 u4 4) 12) u16 16) u44 44)⟩,⟨Z1478,Z6498,Z1478,Z1478⟩,⟨(R u113 Z2575 113),(R Z7506 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3437⟩,⟨⟨(R u79 Z757 79),Z5595,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),(R Z6898 u116 116),(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨(R u127 Z2846 127),(R Z7766 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z179 68),(R (R Z4869 u38 38) u102 102),(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1088,Z6120,Z1088,Z1088⟩,⟨Z2189,(R Z7115 u116 116),Z2189,Z2189⟩,(R u108 Z3116 108)⟩,⟨⟨(R u68 Z380 68),(R (R Z5238 u38 38) u102 102),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6334,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2397,(R Z7253 u82 82),Z2397,Z2397⟩,(R u127 Z3260 127)⟩,⟨⟨Z676,(R (R Z5474 u38 38) u102 102),Z676,Z676⟩,⟨(R u32 Z1502 32),Z6556,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2665,(R Z7527 u88 88),Z2665,Z2665⟩,Z3496⟩,⟨⟨(R Z939 u17 17),Z5688,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R Z2002 u40 40),(R Z6932 u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u104 Z2899 104),Z3761⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5088 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1126 u88 88),Z6162,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u108 Z2280 108),Z7151,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3177⟩,⟨⟨(R u65 Z446 65),Z5324,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,(R Z6386 u88 88),Z1381,Z1381⟩,⟨(R (R (R Z2479 u16 16) u40 40) u44 44),(R (R Z7291 u82 82) u116 116),(R (R (R Z2479 u16 16) u40 40) u44 44),(R (R (R Z2479 u16 16) u40 40) u44 44)⟩,(R u127 Z3293 127)⟩,⟨⟨Z710,(R (R Z5517 u26 26) u90 90),Z710,Z710⟩,⟨(R (R Z1552 u90 90) u96 96),Z6596,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2744 113),(R (R Z7564 u88 88) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3561⟩,⟨⟨Z971,(R (R Z5814 u38 38) u102 102),Z971,Z971⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6972,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,(R u113 Z2958 113),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1046 u17 17),(R Z6034 u82 82),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2141,(R Z7042 u82 82),Z2141,Z2141⟩,(R Z3016 u90 90)⟩,⟨⟨Z287,(R (R Z5162 u38 38) u102 102),Z287,Z287⟩,⟨Z1186,(R Z6226 u82 82),Z1186,Z1186⟩,⟨Z2343,(R (R Z7203 u82 82) u88 88),Z2343,Z2343⟩,Z3218⟩,⟨⟨(R u15 Z525 15),(R (R Z5385 u38 38) u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6448,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2542 49),Z7435,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3392⟩,⟨⟨(R u79 Z744 79),(R (R Z5565 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1774 36),Z6700,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R Z2803 u102 102),(R Z7685 u116 116),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4804 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1076,(R Z6092 u116 116),Z1076,Z1076⟩,⟨Z2169,(R Z7086 u88 88),Z2169,Z2169⟩,Z3071⟩,⟨⟨(R u79 Z331 79),(R (R Z5213 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1205,Z6290,Z1205,Z1205⟩,⟨Z2375,(R (R Z7235 u82 82) u116 116),Z2375,Z2375⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z5422 u26 26) u38 38) u90 90) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1482,Z6518,Z1482,Z1482⟩,⟨(R u49 Z2598 49),(R Z7511 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3456⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5621 u38 38) u102 102),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6902 u82 82),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u127 Z2852 127),(R Z7841 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3706⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),(R (R Z4873 u38 38) u102 102),(R (R (R u68 Z191 68) u76 76) u100 100),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1092,Z6130,Z1092,Z1092⟩,⟨(R u108 Z2218 108),Z7120,(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u104 (R u68 Z392 68) 104),(R (R Z5277 u38 38) u102 102),(R u104 (R u68 Z392 68) 104),(R u104 (R u68 Z392 68) 104)⟩,⟨Z1341,Z6342,Z1341,Z1341⟩,⟨Z2401,(R (R Z7262 u82 82) u116 116),Z2401,Z2401⟩,Z3264⟩,⟨⟨Z690,Z5489,Z690,Z690⟩,⟨(R u32 Z1514 32),Z6564,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2700,(R Z7535 u88 88),Z2700,Z2700⟩,Z3506⟩,⟨⟨Z949,(R (R Z5797 u38 38) u102 102),Z949,Z949⟩,⟨(R u104 Z2009 104),(R Z6946 u88 88),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u49 Z2921 49),Z3769⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R (R Z5106 u26 26) u38 38) u90 90) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1141,(R Z6172 u82 82),Z1141,Z1141⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z7167 u116 116),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3197⟩,⟨⟨(R u65 Z452 65),(R (R Z5328 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1389,(R Z6394 u88 88),Z1389,Z1389⟩,⟨(R u108 (R u104 Z2498 104) 108),(R (R Z7317 u88 88) u116 116),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,(R Z3316 u96 96)⟩,⟨⟨Z714,(R (R (R (R Z5523 u26 26) u38 38) u90 90) u102 102),Z714,Z714⟩,⟨(R u32 Z1617 32),Z6616,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2768,Z7634,Z2768,Z2768⟩,Z3589⟩,⟨⟨Z977,Z5834,Z977,Z977⟩,⟨(R Z2107 u33 33),Z6980,(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z2986,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3848,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z988,Z5853,Z988,Z988⟩,⟨Z2115,Z6990,Z2115,Z2115⟩,Z2992⟩,⟨⟨Z268,(R (R Z5114 u26 26) u90 90),Z268,Z268⟩,⟨Z1167,(R Z6190 u82 82),Z1167,Z1167⟩,⟨Z2318,Z7172,Z2318,Z2318⟩,Z3203⟩,⟨⟨Z492,(R (R Z5336 u26 26) u90 90),Z492,Z492⟩,⟨(R u32 Z1399 32),Z6412,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u49 Z2515 49),(R Z7401 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3324⟩,⟨⟨Z719,(R (R (R (R Z5551 u26 26) u38 38) u90 90) u102 102),Z719,Z719⟩,⟨(R u32 (R (R Z1631 u16 16) u31 31) 32),Z6628,(R u32 (R (R Z1631 u16 16) u31 31) 32),(R u32 (R (R Z1631 u16 16) u31 31) 32)⟩,⟨(R Z2779 u38 38),Z7648,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4770 u26 26) u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1057,Z6054,Z1057,Z1057⟩,⟨Z2146,(R (R Z7050 u82 82) u116 116),Z2146,Z2146⟩,(R u63 Z3037 63)⟩,⟨⟨(R Z297 u102 102),Z5193,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1192,Z6244,Z1192,Z1192⟩,⟨Z2349,(R (R Z7211 u82 82) u88 88),Z2349,Z2349⟩,Z3223⟩,⟨⟨(R u79 Z556 79),Z5395,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1452,Z6460,Z1452,Z1452⟩,⟨(R u49 Z2547 49),(R Z7491 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3412⟩,⟨⟨(R u79 Z749 79),(R (R Z5577 u26 26) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1810,Z6710,Z1810,Z1810⟩,⟨(R u63 Z2815 63),Z7728,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3661⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R (R Z4817 u26 26) u38 38) u90 90) u102 102),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1081,Z6106,Z1081,Z1081⟩,⟨(R u108 Z2174 108),(R Z7093 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R Z3096 u44 44)⟩,⟨⟨(R u79 Z343 79),(R (R Z5223 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1259 u17 17) u26 26),Z6306,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2384,(R Z7242 u82 82),Z2384,Z2384⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z5428 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1493,Z6534,Z1493,Z1493⟩,⟨(R u113 Z2634 113),(R Z7518 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3465⟩,⟨⟨(R (R Z889 u17 17) u26 26),Z5647,(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6908 u82 82),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,Z2877,Z3741⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4891,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1110,Z6140,Z1110,Z1110⟩,⟨Z2230,Z7127,Z2230,Z2230⟩,(R u127 Z3154 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5284 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1362 u31 31),(R Z6358 u88 88),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7280 u82 82) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3270 63)⟩,⟨⟨Z703,Z5505,Z703,Z703⟩,⟨Z1536,Z6578,Z1536,Z1536⟩,⟨(R u113 Z2727 113),(R Z7553 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3536⟩,⟨⟨Z961,(R (R Z5802 u38 38) u102 102),Z961,Z961⟩,⟨(R u104 Z2065 104),(R Z6951 u88 88),(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u113 Z2943 113),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,Z5863,Z1025,Z1025⟩,⟨Z2125,Z7007,Z2125,Z2125⟩,Z3003⟩,⟨⟨(R Z272 u38 38),(R (R Z5129 u38 38) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1177 u88 88),(R Z6200 u82 82),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2329,(R Z7186 u82 82),Z2329,Z2329⟩,Z3211⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5345,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u32 (R u12 Z1411 12) 32),Z6426,(R u32 (R u12 Z1411 12) 32),(R u32 (R u12 Z1411 12) 32)⟩,⟨(R u113 Z2526 113),(R (R Z7408 u88 88) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3328⟩,⟨⟨Z723,(R (R (R (R Z5555 u26 26) u38 38) u90 90) u102 102),Z723,Z723⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z6666,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨Z2790,Z7658,Z2790,Z2790⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4785 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1065,Z6066,Z1065,Z1065⟩,⟨Z2156,Z7067,Z2156,Z2156⟩,(R u127 Z3051 127)⟩,⟨⟨(R u15 Z305 15),Z5200,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u32 Z1196 32),Z6256,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2358,(R Z7217 u82 82),Z2358,Z2358⟩,Z3227⟩,⟨⟨(R (R (R u12 (R Z587 u4 4) 12) u16 16) u44 44),Z5406,(R (R (R u12 (R Z587 u4 4) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u4 4) 12) u16 16) u44 44)⟩,⟨(R Z1469 u31 31),Z6486,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u49 Z2551 49),(R Z7502 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3432⟩,⟨⟨(R u79 Z753 79),(R (R Z5585 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6890,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u127 Z2837 127),Z7758,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4825 u26 26) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1085,(R Z6114 u88 88),Z1085,Z1085⟩,⟨(R u108 Z2178 108),Z7109,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u108 Z3109 108)⟩,⟨⟨Z353,(R (R Z5231 u26 26) u90 90),Z353,Z353⟩,⟨Z1277,Z6316,Z1277,Z1277⟩,⟨Z2393,(R Z7247 u82 82),Z2393,Z2393⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z660 79),Z5447,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1497,Z6546,Z1497,Z1497⟩,⟨(R u36 Z2655 36),(R Z7522 u88 88),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3491⟩,⟨⟨Z926,(R (R Z5678 u38 38) u102 102),Z926,Z926⟩,⟨(R Z1923 u97 97),(R Z6915 u82 82),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R Z2884 u40 40),Z3758⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5079 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z6156,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u108 Z2269 108),Z7136,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z437 65),Z5319,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1371,(R Z6368 u88 88),Z1371,Z1371⟩,⟨Z2454,(R Z7288 u82 82),Z2454,Z2454⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z707,(R (R Z5514 u26 26) u90 90),Z707,Z707⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6590 u116 116),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2738 113),(R (R Z7561 u88 88) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3553⟩,⟨⟨(R Z967 u81 81),(R (R Z5811 u38 38) u102 102),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z6957 u88 88),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,(R u113 Z2953 113),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1038,Z5911,Z1038,Z1038⟩,⟨(R Z2134 u97 97),Z7036,(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R Z3013 u90 90)⟩,⟨⟨Z281,(R (R Z5159 u38 38) u102 102),Z281,Z281⟩,⟨Z1183,(R Z6220 u82 82),Z1183,Z1183⟩,⟨Z2340,(R (R Z7199 u82 82) u116 116),Z2340,Z2340⟩,Z3215⟩,⟨⟨Z512,(R (R Z5382 u38 38) u102 102),Z512,Z512⟩,⟨Z1429,(R Z6440 u116 116),Z1429,Z1429⟩,⟨(R u113 Z2534 113),(R Z7431 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3376⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u31 31),(R (R Z5561 u26 26) u90 90),(R (R (R u15 Z741 15) u16 16) u31 31),(R (R (R u15 Z741 15) u16 16) u31 31)⟩,⟨Z1765,Z6694,Z1765,Z1765⟩,⟨(R Z2800 u102 102),Z7677,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4795,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1072 u81 81),Z6086,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u108 Z2166 108),(R Z7083 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u15 Z318 15),(R (R Z5208 u26 26) u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u32 Z1200 32),Z6272,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2367,(R Z7229 u82 82),Z2367,Z2367⟩,(R u63 Z3234 63)⟩,⟨⟨Z618,Z5415,Z618,Z618⟩,⟨Z1479,Z6500,Z1479,Z1479⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z7508 u88 88),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3439⟩,⟨⟨(R u79 Z786 79),(R (R Z5618 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R u36 (R Z1843 u4 4) 36) u40 40) u44 44),Z6899,(R (R (R u36 (R Z1843 u4 4) 36) u40 40) u44 44),(R (R (R u36 (R Z1843 u4 4) 36) u40 40) u44 44)⟩,⟨(R u127 Z2847 127),(R Z7767 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3688⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),(R (R Z4870 u38 38) u102 102),(R (R u68 Z188 68) u76 76),(R (R u68 Z188 68) u76 76)⟩,⟨Z1089,Z6122,Z1089,Z1089⟩,⟨(R Z2212 u44 44),Z7117,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3119 u116 116)⟩,⟨⟨(R u104 Z383 104),Z5240,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6336,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2398 u102 102),(R (R Z7254 u82 82) u116 116),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3261 127)⟩,⟨⟨Z678,(R (R Z5477 u38 38) u102 102),Z678,Z678⟩,⟨(R u32 Z1503 32),(R Z6558 u116 116),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u36 Z2666 36),(R (R Z7528 u88 88) u116 116),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3498⟩,⟨⟨(R Z940 u17 17),(R (R Z5789 u38 38) u102 102),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u104 Z2004 104),Z6934,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R (R Z2907 u88 88) u116 116),Z3762⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5093 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1128 u82 82) u88 88),Z6164,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z7159,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3189⟩,⟨⟨(R u65 Z447 65),Z5325,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,(R Z6388 u88 88),Z1382,Z1382⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z7292 u82 82),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,(R u127 Z3295 127)⟩,⟨⟨Z711,(R (R Z5518 u26 26) u90 90),Z711,Z711⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6598,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2745 113),(R (R Z7565 u88 88) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3572⟩,⟨⟨Z972,(R (R Z5815 u38 38) u102 102),Z972,Z972⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z6973,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,Z2961,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1048 u17 17),Z6040,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2142,(R Z7043 u82 82),Z2142,Z2142⟩,(R Z3017 u90 90)⟩,⟨⟨Z290,(R (R Z5163 u38 38) u102 102),Z290,Z290⟩,⟨(R u32 Z1187 32),(R Z6230 u82 82),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2344,(R (R Z7204 u82 82) u88 88),Z2344,Z2344⟩,Z3219⟩,⟨⟨(R u15 Z531 15),(R (R Z5386 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6450,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2543 49),(R Z7441 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3394⟩,⟨⟨(R u79 Z745 79),(R (R Z5567 u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1783,(R Z6702 u116 116),Z1783,Z1783⟩,⟨(R Z2804 u102 102),Z7693,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3654⟩⟩,⟨⟨⟨(R Z113 u4 4),Z4806,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨Z1077,Z6094,Z1077,Z1077⟩,⟨Z2170,(R Z7087 u88 88),Z2170,Z2170⟩,Z3086⟩,⟨⟨(R u79 Z334 79),Z5214,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1235,Z6292,Z1235,Z1235⟩,⟨Z2377,(R Z7236 u82 82),Z2377,Z2377⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z5423 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1483,Z6520,Z1483,Z1483⟩,⟨(R u49 Z2607 49),(R Z7512 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3460⟩,⟨⟨(R (R Z885 u17 17) u26 26),(R (R Z5622 u38 38) u102 102),(R (R Z885 u17 17) u26 26),(R (R Z885 u17 17) u26 26)⟩,⟨(R (R Z1894 u33 33) u38 38),(R (R Z6903 u82 82) u88 88),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2855,Z7842,Z2855,Z2855⟩,Z3716⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),(R (R Z4874 u38 38) u102 102),(R (R (R u68 Z192 68) u76 76) u100 100),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨Z1093,Z6132,Z1093,Z1093⟩,⟨(R u108 Z2219 108),Z7122,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u104 Z394 104),(R (R Z5278 u38 38) u102 102),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1343,Z6346,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7263 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3265 63)⟩,⟨⟨Z691,Z5491,Z691,Z691⟩,⟨(R u32 Z1515 32),Z6566,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2706 49),(R (R Z7536 u88 88) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3517⟩,⟨⟨Z950,(R (R Z5798 u38 38) u102 102),Z950,Z950⟩,⟨(R u104 Z2010 104),(R Z6947 u88 88),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u49 Z2927 49),Z3771⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5107 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1142,(R Z6174 u82 82),Z1142,Z1142⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z7168,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3198⟩,⟨⟨Z455,(R (R (R (R Z5331 u26 26) u38 38) u90 90) u102 102),Z455,Z455⟩,⟨Z1390,(R Z6398 u88 88),Z1390,Z1390⟩,⟨(R u49 Z2509 49),(R Z7318 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3317⟩,⟨⟨Z715,(R (R Z5525 u26 26) u90 90),Z715,Z715⟩,⟨(R u32 Z1621 32),(R Z6618 u116 116),(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨Z2775,Z7639,Z2775,Z2775⟩,Z3591⟩,⟨⟨Z979,Z5835,Z979,Z979⟩,⟨(R Z2108 u33 33),Z6982,(R Z2108 u33 33),(R Z2108 u33 33)⟩,(R Z2987 u26 26),Z3831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33252 ok33252)
