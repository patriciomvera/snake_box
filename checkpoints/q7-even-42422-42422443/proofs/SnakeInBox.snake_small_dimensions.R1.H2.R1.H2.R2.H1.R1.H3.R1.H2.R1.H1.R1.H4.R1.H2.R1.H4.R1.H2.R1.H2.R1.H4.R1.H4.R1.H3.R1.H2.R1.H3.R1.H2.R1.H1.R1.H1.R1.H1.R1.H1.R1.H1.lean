import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s38245 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309861) (lf 7748461271151486107698) (lf 90117)) (node (lf 8191210140627507527822) (lf 136352327729216) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 516151) (lf 860285396503117862) (lf 516151) (lf 516151)) (node (lf 13282196222757368004680) (lf 765688907030675468) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5033385995) (lf 3293515) (lf 127550328700988) (lf 5033385995)) (node (lf 1053944579064430763) (lf 8265123224305089069100) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 128657491869899) (lf 14497079364) (lf 128657491869899) (lf 128657491869899)) (node (lf 17248952553) (lf 7748380189865518874644) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731940489) (lf 3383707) (lf 120960775520348) (lf 9731940489)) (node (lf 100617462112403) (lf 9298086860234290741312) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804116066455) (lf 6051162634893771505672) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058409375531192) (lf 8117513229723985657876) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1946378251) (lf 7379535384781250838556) (lf 1946378251) (lf 1946378251)) (node (lf 9076653868811560468630) (lf 801717705861644300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585337444088922204) (lf 891787497708158984) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8658034801) (lf 1044925280752042020) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483101701) (lf 3440943) (lf 8560181060790966075442) (lf 2483101701)) (node (lf 15101075617) (lf 117661569302606) (lf 15101075617) (lf 15101075617)) (node (lf 1153027620231119008) (lf 105014769516586) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925227) (lf 972878683977482252) (lf 1925227) (lf 1925227))) (node (node (lf 24740957921293) (lf 3375457) (lf 1044956066809086012) (lf 24740957921293)) (node (lf 11611234445) (lf 9150404814656219037748) (lf 11611234445) (lf 11611234445)) (node (lf 15101190345) (lf 1044943978019749958) (lf 15101190345) (lf 15101190345)) (node (lf 1126035163082014898) (lf 801722101559345172) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 12013707411) (lf 119856431841296) (lf 12013707411) (lf 12013707411)) (node (lf 33538661834789) (lf 123159664394326) (lf 33538661834789) (lf 33538661834789)) (node (lf 1794139) (lf 666607515668217864) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 6789167521225479897124) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 105564659515436) (lf 1286173) (lf 1286173)) (node (lf 1116998273120780468) (lf 76973062479884) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 876647) (lf 972886380290555912) (lf 876647) (lf 876647)) (node (lf 9482761497348356702400) (lf 91267250290726) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1543577607) (lf 3391803) (lf 101162318004280) (lf 1543577607)) (node (lf 1026919682631049348) (lf 6715425585324827770924) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 118211393151111) (lf 105015708975160) (lf 118211393151111) (lf 118211393151111)) (node (lf 110016824881924623630630956) (lf 76973062258700) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 774704907278172292) (lf 3309929) (lf 1044950569250865220) (lf 774704907278172292)) (node (lf 131403384971407) (lf 123157382692916) (lf 131403384971407) (lf 131403384971407)) (node (lf 6107619411) (lf 118761349439570) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 8117396136133673811988) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339626131) (lf 8265006115321614434320) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593337364) (lf 860268901815189512) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956933029675162) (lf 972867688592605192) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140754468946140) (lf 7305739405685070168100) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 121506572230797) (lf 113261375242286) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001260044443) (lf 909808494965243924) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852630117) (lf 990866692597579784) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 828755797172748330) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1140924423) (lf 3547567) (lf 945857084065988664) (lf 1140924423)) (node (lf 32438747504683) (lf 7379562415175108132908) (lf 32438747504683) (lf 32438747504683)) (node (lf 119310502125705) (lf 111063492804668) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943791) (lf 1044912086612508684) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706439) (lf 3309941) (lf 118760544305222) (lf 13892706439)) (node (lf 1080969475363537040) (lf 8265006138411358617658) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 6241689621) (lf 14496464959) (lf 6241689621) (lf 6241689621)) (node (lf 13872528070710259515448) (lf 118757188468756) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282159239) (lf 117658213859356) (lf 12282159239) (lf 12282159239)) (node (lf 65424633258023) (lf 990866691188293640) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218653) (lf 801715505026449416) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105583) (lf 90167738662948) (lf 2105583) (lf 2105583))) (node (node (lf 516123) (lf 1490998) (lf 516123) (lf 516123)) (node (lf 35738221977629) (lf 860285396368900132) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577798375) (lf 6789140486433576091660) (lf 16577798375) (lf 16577798375)) (node (lf 3375389) (lf 8560181056392919564330) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155659) (lf 3227943) (lf 118759201669170) (lf 155659)) (node (lf 6509830173) (lf 119860189937736) (lf 6509830173) (lf 6509830173)) (node (lf 1564855) (lf 91265841004582) (lf 1564855) (lf 1564855)) (node (lf 132506789404873) (lf 8560054939110678544396) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476770955) (lf 3457359) (lf 1044943972181000252) (lf 11476770955)) (node (lf 1417261) (lf 9298276000423524368428) (lf 1417261) (lf 1417261)) (node (lf 1053962173398212746) (lf 122610311200836) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1990771) (lf 6567806583544469602324) (lf 1990771) (lf 1990771))) (node (node (lf 10805715081) (lf 3539327) (lf 1044956067077619804) (lf 10805715081)) (node (lf 102816619585683) (lf 9298276011418640646208) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061472918) (lf 630578719186059272) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615675) (lf 990910675210174484) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107389979) (lf 7379562406379015110684) (lf 6107389979) (lf 6107389979)) (node (lf 4362543159) (lf 105012756250636) (lf 4362543159) (lf 4362543159)) (node (lf 1585337444088922144) (lf 990866690986704904) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8657969217) (lf 828753594928267302) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630618117) (lf 3162419) (lf 990910677223440434) (lf 4630618117)) (node (lf 1315106070263595045) (lf 138552827412566) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 56630151028807) (lf 1044940128319766570) (lf 56630151028807) (lf 56630151028807)) (node (lf 7181262891) (lf 76970377838604) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887652997286160605194) (lf 3490145) (lf 127551134302268) (lf 9887652997286160605194)) (node (lf 1433647) (lf 102266661453876) (lf 1433647) (lf 1433647)) (node (lf 15101190289) (lf 108859436351551) (lf 15101190289) (lf 15101190289)) (node (lf 8389566579) (lf 7748434233061047418900) (lf 8389566579) (lf 8389566579))) (node (node (lf 12013756563) (lf 6862963493724590800912) (lf 12013756563) (lf 12013756563)) (node (lf 64324987412517) (lf 131956428636256) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510733439179) (lf 7748299118475156291592) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926889558077) (lf 972870989006585892) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 33537319477261) (lf 117659287601196) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 860278798225293332) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 972888579313844232) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 118758396756006) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3178813) (lf 118759604387896) (lf 4765048839)) (node (lf 1324087980348203014) (lf 98967589650476) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1035945575462789254) (lf 909832140437930040) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13429788193594314358828) (lf 891789699818504204) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1140973575) (lf 3260781) (lf 127557845188676) (lf 1140973575)) (node (lf 11745468561) (lf 8855446060660679245876) (lf 11745468561) (lf 11745468561)) (node (lf 133055538446547) (lf 1044950575089516626) (lf 133055538446547) (lf 133055538446547)) (node (lf 16712130775) (lf 81368424349716) (lf 16712130775) (lf 16712130775))) (node (node (lf 98966516703378) (lf 123154966773776) (lf 98966516703378) (lf 98966516703378)) (node (lf 99517816152213) (lf 860280996443275272) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510321755) (lf 747672308961034248) (lf 6510321755) (lf 6510321755)) (node (lf 16980590812) (lf 90164517371940) (lf 16980590812) (lf 16980590812))) (node (node (lf 121506572181645) (lf 109963242962996) (lf 121506572181645) (lf 121506572181645)) (node (lf 1126004372998013082) (lf 118757188689940) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852564517) (lf 6051198665889813790732) (lf 7852564517) (lf 7852564517)) (node (lf 3326221) (lf 990885382684377130) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110510650499207) (lf 3260741) (lf 118759604715576) (lf 110510650499207)) (node (lf 10994736874783114616842) (lf 9150449846254446313516) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 128107668906121) (lf 120959097602108) (lf 128107668906121) (lf 128107668906121)) (node (lf 8855513644349823500462) (lf 6789140490831622602772) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9346855575561) (lf 3449251) (lf 1044953874362597450) (lf 9346855575561)) (node (lf 32439284441139) (lf 138550948364346) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003799) (lf 120959097733212) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775456473) (lf 81371645640724) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1543675913) (lf 138548935098396) (lf 1543675913) (lf 1543675913)) (node (lf 101717107957911) (lf 74774039224328) (lf 101717107957911) (lf 101717107957911)) (node (lf 1135030266232520860) (lf 801715508247674888) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056431) (lf 891802893958037540) (lf 2056431) (lf 2056431))) (node (node (lf 86441664369572614215221262) (lf 105565599039546) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723839311901) (lf 90166329376804) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911015) (lf 972867688861040652) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 945849388021465130) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 891810587452407858) (lf 1204357)) (node (lf 4362346513) (lf 138551887888456) (lf 4362346513) (lf 4362346513)) (node (lf 70922862567481) (lf 990896932522786854) (lf 70922862567481) (lf 70922862567481)) (node (lf 136904835899593) (lf 801717704049704972) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476885643) (lf 3408215) (lf 118761349333052) (lf 11476885643)) (node (lf 33538124898317) (lf 9297996778346138517550) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893198023) (lf 7248535620) (lf 13893198023) (lf 13893198023)) (node (lf 7986896947) (lf 7305676346494193844244) (lf 7986896947) (lf 7986896947))) (node (node (lf 3422724115) (lf 9297861653864642740240) (lf 3422724115) (lf 3422724115)) (node (lf 1089971177462849682) (lf 131954818023496) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 136903762043081) (lf 8117197971152999383048) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980599003) (lf 8560280123490093989908) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550643867) (lf 138548935098396) (lf 12550643867) (lf 12550643867)) (node (lf 8120639541) (lf 909804096918732812) (lf 8120639541) (lf 8120639541)) (node (lf 17248821469) (lf 909801896486141960) (lf 17248821469) (lf 17248821469)) (node (lf 17249050849) (lf 118758396362790) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9463472261) (lf 3309875) (lf 1044932977870307378) (lf 9463472261)) (node (lf 99517413499013) (lf 138553498501216) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504451858438) (lf 860288695843356722) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16846250155) (lf 76973062193164) (lf 16846250155) (lf 16846250155))) (node (node (lf 95118293049483) (lf 3195235) (lf 990900775847247940) (lf 95118293049483)) (node (lf 11142328850567594819598) (lf 8265006135112823734324) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16174882961) (lf 118760813355082) (lf 16174882961) (lf 16174882961)) (node (lf 8389566517) (lf 801722104780570644) (lf 8389566517) (lf 8389566517))) (node (node (lf 1946329107) (lf 8264916043329066860560) (lf 1946329107) (lf 1946329107)) (node (lf 64325524332597) (lf 138554572243056) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510733373595) (lf 666607518889443336) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329235005) (lf 6789203550022498926628) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569869) (lf 136350985551916) (lf 51131384569869) (lf 51131384569869)) (node (lf 32439015923739) (lf 860288693830090772) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990887) (lf 8117513223126915891208) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 801734196724121642) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3326269) (lf 101162854940728) (lf 13355786375)) (node (lf 100617059360903) (lf 100067101294636) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 118759604609080) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584210991) (lf 8117513225325939146764) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301985295) (lf 3375473) (lf 120953527566404) (lf 5301985295)) (node (lf 16174669969) (lf 8855301946572114755638) (lf 16174669969) (lf 16174669969)) (node (lf 1089990970954113170) (lf 115461539659858) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16577781975) (lf 118757188403220) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 9298239956233342550032) (lf 1237015) (lf 1237015)) (node (lf 101167217918100) (lf 105012487815176) (lf 101167217918100) (lf 101167217918100)) (node (lf 8389402717) (lf 765686708007419912) (lf 8389402717) (lf 8389402717)) (node (lf 1056879) (lf 90167201726500) (lf 1056879) (lf 1056879))) (node (node (lf 990878240020267148) (lf 119858847760436) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723839311931) (lf 1044940126843371540) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 666609714691473420) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 891806189405896746) (lf 3490065) (lf 3490065)))) (node (node (node (lf 109960357789828) (lf 3211591) (lf 1044936275868319800) (lf 109960357789828)) (node (lf 96218878664843) (lf 9150485875051465343020) (lf 96218878664843) (lf 96218878664843)) (node (lf 1486246157188972619) (lf 12818743356) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 13577380161132323242088) (lf 972867689397911572) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1224996691971784716) (lf 3187075) (lf 990910679370924114) (lf 1224996691971784716)) (node (lf 63225878470707) (lf 9298239979323086733370) (lf 63225878470707) (lf 63225878470707)) (node (lf 119311441748167) (lf 122610311397468) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956185273) (lf 891794097328144404) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330428900450144256008) (lf 9297933718055750565916) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 135802102669463) (lf 666609717040283660) (lf 135802102669463) (lf 135802102669463)) (node (lf 778331) (lf 7453313342881852227592) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 945846089486581796) (lf 2023615) (lf 2023615))) (node (node (lf 1564833) (lf 136351925076026) (lf 1564833) (lf 1564833)) (node (lf 68723570745373) (lf 118760074936356) (lf 68723570745373) (lf 68723570745373)) (node (lf 9076870068535266164902) (lf 738667312487628812) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440927) (lf 990885383758381098) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 80273610948740) (lf 3309867) (lf 990889780730953778) (lf 80273610948740)) (node (lf 12953329821) (lf 1835104) (lf 12953329821) (lf 12953329821)) (node (lf 11806492703664705568800) (lf 91267250511910) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1080992019110461640) (lf 828739301277106188) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1155085) (lf 3359067) (lf 120960775323708) (lf 1155085)) (node (lf 59927477723173) (lf 6863008549512073887796) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893165199) (lf 945864779774967878) (lf 13893165199) (lf 13893165199)) (node (lf 16577880243) (lf 8560054943508725055508) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570256915) (lf 102264245534736) (lf 5570256915) (lf 5570256915)) (node (lf 33538930286643) (lf 9298167929425630068808) (lf 33538930286643) (lf 33538930286643)) (node (lf 136354476007638) (lf 6124985639985762959368) (lf 136354476007638) (lf 136354476007638)) (node (lf 16846250203) (lf 1044916485195890708) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627467) (lf 95669054717996) (lf 12550627467) (lf 12550627467)) (node (lf 136902151184567) (lf 118756651819020) (lf 136902151184567) (lf 136902151184567)) (node (lf 141302345441441) (lf 1044909887320522760) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249018049) (lf 909818389160558630) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11074117765) (lf 3359031) (lf 945857082320977976) (lf 11074117765)) (node (lf 98967590576260) (lf 6641611587432091074604) (lf 98967590576260) (lf 98967590576260)) (node (lf 113812943986823) (lf 118760075051058) (lf 113812943986823) (lf 113812943986823)) (node (lf 62129722712109) (lf 945832893065232396) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 6346382602072256233604) (lf 3342691) (lf 1044946171204288580) (lf 6346382602072256233604)) (node (lf 11745419407) (lf 109963242962996) (lf 11745419407) (lf 11745419407)) (node (lf 131955221397648) (lf 111057922941002) (lf 131955221397648) (lf 131955221397648)) (node (lf 8121147479) (lf 7305739396888977145876) (lf 8121147479) (lf 8121147479))) (node (node (lf 237589) (lf 9297978747454954586128) (lf 237589) (lf 237589)) (node (lf 33538661720085) (lf 9298276029010826690656) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003407855771) (lf 6789140484234552836104) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658288700) (lf 972875387053162532) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663780156267462668) (lf 102266258800686) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558541550600218) (lf 105013293121556) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315726437) (lf 118756383490056) (lf 7315726437) (lf 7315726437)) (node (lf 3383707) (lf 828755794488393770) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 891813889074315320) (lf 13355901063)) (node (lf 126455515504774) (lf 7084387488397454164012) (lf 126455515504774) (lf 126455515504774)) (node (lf 14564270279) (lf 105015709433912) (lf 14564270279) (lf 14564270279)) (node (lf 16175194343) (lf 118756651991052) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892722831) (lf 3506545) (lf 7785513028) (lf 13892722831)) (node (lf 16174817425) (lf 117659958689846) (lf 16174817425) (lf 16174817425)) (node (lf 7852417093) (lf 127557845901416) (lf 7852417093) (lf 7852417093)) (node (lf 66528440393833) (lf 81371645575188) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 712727) (lf 102265050841116) (lf 712727) (lf 712727)) (node (lf 31339772796967) (lf 945860934235734024) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492374438441861148) (lf 765686710691774472) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 909407) (lf 118758262210596) (lf 909407) (lf 909407))) (node (node (lf 270351) (lf 138550545711156) (lf 270351) (lf 270351)) (node (lf 33539064438813) (lf 105013293514772) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047274535) (lf 8559955859918876213260) (lf 7047274535) (lf 7047274535)) (node (lf 3473689) (lf 990885382684442666) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1812045835) (lf 3424585) (lf 111055641018428) (lf 1812045835)) (node (lf 129204227498123) (lf 123156845821996) (lf 129204227498123) (lf 129204227498123)) (node (lf 12175328519692063694858) (lf 111063492804676) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1657395039200706664) (lf 6789149498030877360148) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9731956873) (lf 3416479) (lf 990907374527807570) (lf 9731956873)) (node (lf 11289920815357227335731) (lf 123158187999296) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 119311441649815) (lf 127551134302303) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315186360) (lf 8560199058696801173524) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1261038684136980488) (lf 7379508363183486566428) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 7010591510958326464662) (lf 747674510333100044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 8560117987306438590472) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 118758262603812) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826971) (lf 113262583201856) (lf 1826971) (lf 1826971)) (node (lf 95509714830349899516968988) (lf 105014367191076) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 66528037642341) (lf 747674511205515276) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178789) (lf 93466273873962) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 972878686527619122) (lf 155653)) (node (lf 270365) (lf 138551351017536) (lf 270365) (lf 270365)) (node (lf 516143) (lf 860288695038050342) (lf 516143) (lf 516143)) (node (lf 13282196226605860044872) (lf 7305676342096147333132) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 5033517067) (lf 3342667) (lf 7248314428) (lf 5033517067)) (node (lf 1053937981860438154) (lf 9150593961442522431532) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119860593516682) (lf 14496292932) (lf 119860593516682) (lf 119860593516682)) (node (lf 17248952553) (lf 8560036929110215540756) (lf 17248952553) (lf 17248952553))) (node (node (lf 10805715085) (lf 3408255) (lf 127557845221480) (lf 10805715085)) (node (lf 133602945179827) (lf 8855446067257749012544) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798002144061571270) (lf 6272523563778688778248) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 8560235087493820203028) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 7600896313666168111132) (lf 3959660571) (lf 3959660571)) (node (lf 1515577) (lf 860288693293219852) (lf 1515577) (lf 1515577)) (node (lf 1585320401457348640) (lf 909801896486076424) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8658034785) (lf 90167738990628) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630585349) (lf 3457327) (lf 891810590539431986) (lf 4630585349)) (node (lf 1008911880453062800) (lf 123159127523406) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1459221259681832964) (lf 93464864260138) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 7315742795) (lf 8560117989505461846028) (lf 7315742795) (lf 7315742795))) (node (node (lf 80999653353768227677749252) (lf 3408225) (lf 120953527566396) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 9297978767246163886132) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174932169) (lf 1044943972181205062) (lf 16174932169) (lf 16174932169)) (node (lf 68727597867123) (lf 801722102096216084) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161191059) (lf 123154966773776) (lf 14161191059) (lf 14161191059)) (node (lf 33538661834773) (lf 138552827412566) (lf 33538661834773) (lf 33538661834773)) (node (lf 67626072694811) (lf 666607516205088776) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732084845) (lf 765702100633337892) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 15944730714125) (lf 109962706092076) (lf 15944730714125) (lf 15944730714125)) (node (lf 136351858475188) (lf 105012756643852) (lf 136351858475188) (lf 136351858475188)) (node (lf 942183) (lf 8117459179931387346952) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 972886382303821862) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3440955) (lf 101162854875192) (lf 2617319431)) (node (lf 1368103) (lf 6862999537914772619308) (lf 1368103) (lf 1368103)) (node (lf 1035945575865450695) (lf 105015709040696) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 13429734148749317144620) (lf 76973599129612) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 774704907479523460) (lf 3342697) (lf 115455969345604) (lf 774704907479523460)) (node (lf 131403384938639) (lf 138550545711156) (lf 131403384938639) (lf 131403384938639)) (node (lf 7718232147) (lf 990907379560972370) (lf 7718232147) (lf 7718232147)) (node (lf 7986667575) (lf 8560117993903508357140) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626117) (lf 9298023783451228373008) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593222676) (lf 666607518017028104) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9224371956933029609626) (lf 8560027915313891016712) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17181942010) (lf 972878685588095012) (lf 17181942010) (lf 17181942010))) (node (node (lf 88521223348365) (lf 100067638165556) (lf 88521223348365) (lf 88521223348365)) (node (lf 855786745484361882) (lf 945860935041040404) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315693637) (lf 1044909887589253128) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 828755797709619242) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1140924421) (lf 3178821) (lf 945857084602859576) (lf 1140924421)) (node (lf 58827831894059) (lf 105564659515436) (lf 58827831894059) (lf 58827831894059)) (node (lf 15638143177) (lf 115455096930364) (lf 15638143177) (lf 15638143177)) (node (lf 16040911055) (lf 1044912087149379596) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892968591) (lf 3252619) (lf 8560280150977884684358) (lf 13892968591)) (node (lf 131954281660560) (lf 9298023806540972556346) (lf 131954281660560) (lf 131954281660560)) (node (lf 7852498965) (lf 14497079412) (lf 7852498965) (lf 7852498965)) (node (lf 13872496543863466164280) (lf 990873288056537108) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429642887) (lf 123155772080156) (lf 14429642887) (lf 14429642887)) (node (lf 93696104730989123407855638) (lf 1044940126038065160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553499295962) (lf 7305712368694143107080) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105567) (lf 972886382169604132) (lf 2105567) (lf 2105567))) (node (node (lf 188431) (lf 123157516910646) (lf 188431) (lf 188431)) (node (lf 68723839311925) (lf 860288694903832612) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638257863) (lf 738667308729532428) (lf 15638257863) (lf 15638257863)) (node (lf 3391773) (lf 891806191956049962) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1161938600137375748) (lf 3260711) (lf 1044932977064640562) (lf 1161938600137375748)) (node (lf 270353) (lf 123158724870216) (lf 270353) (lf 270353)) (node (lf 1564847) (lf 891817740720455718) (lf 1564847) (lf 1564847)) (node (lf 136904835915977) (lf 765688909715030028) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624254603) (lf 3490127) (lf 108859436351548) (lf 13624254603)) (node (lf 33538124898341) (lf 6715425586424339398702) (lf 33538124898341) (lf 33538124898341)) (node (lf 1695823) (lf 127556167467076) (lf 1695823) (lf 1695823)) (node (lf 7986913395) (lf 6789167512429386874900) (lf 7986913395) (lf 7986913395))) (node (node (lf 1187977) (lf 85771570872336) (lf 1044956067614490716) (lf 1187977)) (node (lf 133603213631667) (lf 113263120072776) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 7305541231908302716936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 1044953870738718740) (lf 8255135803) (lf 8255135803))) (node (node (lf 85232590957988797898440714) (lf 9298023790048298139676) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 66524816023607) (lf 76972189843468) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101305049) (lf 1044909887320457224) (lf 15101305049) (lf 15101305049)) (node (lf 8657838145) (lf 972878685722312742) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483200005) (lf 3195187) (lf 118759202062386) (lf 2483200005)) (node (lf 1315106069726666756) (lf 123159932829786) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12027736550504854519879) (lf 105014769844266) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16040943819) (lf 118756651532300) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887652997285959254020) (lf 3514795) (lf 7785513020) (lf 9887652997285959254020)) (node (lf 25841409253391) (lf 9297996781644673400884) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174932113) (lf 108864469893190) (lf 16174932113) (lf 16174932113)) (node (lf 8389599349) (lf 972875385979420692) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161240211) (lf 7084324422609508073488) (lf 14161240211) (lf 14161240211)) (node (lf 64324987412501) (lf 136354475212896) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003542139091) (lf 972858892499451912) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889492541) (lf 8117333094534983532580) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 33537050976269) (lf 119858310889516) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064487979) (lf 860280997248581652) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 8560199052099731406856) (lf 1925349) (lf 1925349)) (node (lf 3227907) (lf 118758396821542) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3244349) (lf 990893079265837112) (lf 9597689991)) (node (lf 1324114368627269638) (lf 8264952087519248678956) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1035945575865442438) (lf 945860937456959544) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7584211051) (lf 972888579582279692) (lf 7584211051) (lf 7584211051))) (node (node (lf 3154255887) (lf 3309933) (lf 14496399428) (lf 3154255887)) (node (lf 16174669997) (lf 7084387493895012302902) (lf 16174669997) (lf 16174669997)) (node (lf 119861130453138) (lf 1044950569250971730) (lf 119861130453138) (lf 119861130453138)) (node (lf 16712130743) (lf 891794094777925652) (lf 16712130743) (lf 16712130743))) (node (node (lf 98966046916740) (lf 136349106503696) (lf 98966046916740) (lf 98966046916740)) (node (lf 101716973625493) (lf 860285394489851912) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332555816989) (lf 8560036922513145774088) (lf 53332555816989) (lf 53332555816989)) (node (lf 17181941980) (lf 118758262145060) (lf 17181941980) (lf 17181941980))) (node (node (lf 720662262378037388) (lf 1474612) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738222026805) (lf 990896931314827284) (lf 35738222026805) (lf 35738222026805)) (node (lf 6778560549) (lf 6272559594774731063308) (lf 6778560549) (lf 6778560549)) (node (lf 3375377) (lf 1044928579018129450) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79174032212100) (lf 3293509) (lf 118759604781112) (lf 79174032212100)) (node (lf 10994736881380184383498) (lf 9298023798844391161900) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1044953874296258696) (lf 120952655151164) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1974385) (lf 738671706776043540) (lf 1974385) (lf 1974385))) (node (node (lf 18143082815497) (lf 3473785) (lf 118760812740682) (lf 18143082815497)) (node (lf 63225610018867) (lf 8265123232001670463546) (lf 63225610018867) (lf 63225610018867)) (node (lf 12617996332616565440534) (lf 120953527591004) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905775456441) (lf 972886381095862292) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3825393673) (lf 6641602571436743295004) (lf 3825393673) (lf 3825393673)) (node (lf 135802102669491) (lf 105012488208392) (lf 135802102669491) (lf 135802102669491)) (node (lf 138553297944732) (lf 828737102253850632) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056415) (lf 972888581192892452) (lf 2056415) (lf 2056415))) (node (node (lf 1319067) (lf 109963645616186) (lf 1319067) (lf 1319067)) (node (lf 33538661785629) (lf 891817740586237988) (lf 33538661785629) (lf 33538661785629)) (node (lf 16577781959) (lf 8117306059743079727116) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 990910676686569514) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3195179) (lf 909824986230325298) (lf 1138823)) (node (lf 6509830161) (lf 1687630) (lf 6509830161) (lf 6509830161)) (node (lf 11806208975238779568160) (lf 1044940128051331110) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136905372803273) (lf 972875385442549772) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624369291) (lf 3424599) (lf 990907372917112892) (lf 13624369291)) (node (lf 59927477723179) (lf 7600923345159537033262) (lf 59927477723179) (lf 59927477723179)) (node (lf 16040714443) (lf 12818743364) (lf 16040714443) (lf 16040714443)) (node (lf 8255332403) (lf 7453250299084138692628) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570207763) (lf 94567664025616) (lf 5570207763) (lf 5570207763)) (node (lf 1089973376486105234) (lf 136352864600136) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 136904298930377) (lf 8559919828922833928200) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980598971) (lf 990873289130475540) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698127515) (lf 9150593952646429409308) (lf 14698127515) (lf 14698127515)) (node (lf 8120705081) (lf 945860934504169484) (lf 8120705081) (lf 8120705081)) (node (lf 15101304993) (lf 945830694041976840) (lf 15101304993) (lf 15101304993)) (node (lf 17249050817) (lf 1044926379994873894) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000343173) (lf 3326259) (lf 97864320385074) (lf 10000343173)) (node (lf 125906229502117) (lf 136355548954736) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504854511622) (lf 105015306387506) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15772246187) (lf 76973599064076) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321394720901) (lf 3228003) (lf 108858899480644) (lf 86321394720901)) (node (lf 11745452199) (lf 8855301945472603127860) (lf 11745452199) (lf 11745452199)) (node (lf 16175079569) (lf 118760812568650) (lf 16175079569) (lf 16175079569)) (node (lf 112434676557187077582389300) (lf 801722105317441556) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 172051) (lf 9297933711458680799248) (lf 172051) (lf 172051)) (node (lf 31339638464533) (lf 138555109113976) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003542139035) (lf 666607519426314248) (lf 138003542139035) (lf 138003542139035)) (node (lf 68726792364093) (lf 801730897652367396) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127537679366701088780) (lf 138550008840236) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 67623924949035) (lf 81368088805396) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990891) (lf 945830696323792904) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 801734199408476202) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 972886383511781432) (lf 11208351879)) (node (lf 127005875364007) (lf 8264961094718503436332) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 122610043519032) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927727) (lf 945832895347048460) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956875) (lf 3441009) (lf 120954064437316) (lf 9731956875)) (node (lf 12953428113) (lf 9150449851752004452406) (lf 12953428113) (lf 12953428113)) (node (lf 6241804357) (lf 115456506323026) (lf 6241804357) (lf 6241804357)) (node (lf 16577781943) (lf 990873288056471572) (lf 16577781943) (lf 16577781943))) (node (node (lf 188435) (lf 94568469331996) (lf 188435) (lf 188435)) (node (lf 99517749035156) (lf 74773166587912) (lf 99517749035156) (lf 99517749035156)) (node (lf 6510321693) (lf 7305676339897124077576) (lf 6510321693) (lf 6510321693)) (node (lf 1007735) (lf 90167738597412) (lf 1007735) (lf 1007735))) (node (node (lf 990879889489035404) (lf 123157382692916) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 33539064504365) (lf 105013293449236) (lf 33539064504365) (lf 33539064504365)) (node (lf 7449944167) (lf 666609715228344332) (lf 7449944167) (lf 7449944167)) (node (lf 3522833) (lf 909820588183814186) (lf 3522833) (lf 3522833)))) (node (node (node (lf 109960827576454) (lf 3227975) (lf 1044936276405190712) (lf 109960827576454)) (node (lf 129204361732267) (lf 9298059827641410191404) (lf 129204361732267) (lf 129204361732267)) (node (lf 1486237360290619402) (lf 7785406524) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1657386792662171752) (lf 738671710534139924) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224996691971784712) (lf 3219847) (lf 118761349546066) (lf 1224996691971784712)) (node (lf 63225610002451) (lf 9298276008120105762874) (lf 63225610002451) (lf 63225610002451)) (node (lf 135804250415315) (lf 127556167499880) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303956054201) (lf 891794097865015316) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1261025489326342152) (lf 6715425576528734748700) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 100617327796375) (lf 860277698176778252) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 7748461248061741924360) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 990910676283916324) (lf 1958111) (lf 1958111))) (node (node (lf 1269911) (lf 138550948364346) (lf 1269911) (lf 1269911)) (node (lf 95507501207548606221221916) (lf 990896932388569124) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1908841) (lf 747674507984289804) (lf 1908841) (lf 1908841)) (node (lf 3473695) (lf 990885384295252010) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1089541) (lf 3326251) (lf 1044932977064706098) (lf 1089541)) (node (lf 15100813469) (lf 1966192) (lf 15100813469) (lf 15100813469)) (node (lf 12953526433) (lf 860285396771553322) (lf 12953526433) (lf 12953526433)) (node (lf 1117020816129425608) (lf 828739301813977100) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 15944059559947) (lf 3391835) (lf 127557845188668) (lf 15944059559947)) (node (lf 59926403915789) (lf 7084369478396991160372) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714383) (lf 118760544919622) (lf 16040714383) (lf 16040714383)) (node (lf 16846315731) (lf 765693307761541140) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 105562780467216) (lf 5570453523) (lf 5570453523)) (node (lf 31339638579237) (lf 119860592590926) (lf 31339638579237) (lf 31339638579237)) (node (lf 136354006221000) (lf 6272559592575707807752) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846250171) (lf 81371645968404) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111115) (lf 98967589650476) (lf 14698111115) (lf 14698111115)) (node (lf 136902151184565) (lf 990868890211549196) (lf 136902151184565) (lf 136902151184565)) (node (lf 9445746397716005191840) (lf 74774039003144) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17248952545) (lf 945847186716393510) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11074183301) (lf 3424567) (lf 118759604322360) (lf 11074183301)) (node (lf 125356406571173) (lf 6715398563727063498796) (lf 125356406571173) (lf 125356406571173)) (node (lf 127008023060679) (lf 1044940128856637490) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930661) (lf 118756651597836) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 702640716170477700) (lf 3178857) (lf 111057922768964) (lf 702640716170477700)) (node (lf 16040452263) (lf 8265042163909842763828) (lf 16040452263) (lf 16040452263)) (node (lf 131956429406352) (lf 111063493148746) (lf 131956429406352) (lf 131956429406352)) (node (lf 8121147447) (lf 7453313349478921994260) (lf 8121147447) (lf 8121147447))) (node (node (lf 172037) (lf 7084387473004291375120) (lf 172037) (lf 172037)) (node (lf 64325524299813) (lf 9298276037806919712880) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003407790235) (lf 738665109706276872) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672121417788) (lf 801730901410463780) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736230924) (lf 105564793733166) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 102816351084699) (lf 81370236354580) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852597349) (lf 118756383555592) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 7453313361573549899818) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3473729) (lf 972888582535069752) (lf 13356032135)) (node (lf 126456052375686) (lf 7379535393577343860780) (lf 126456052375686) (lf 126456052375686)) (node (lf 15638012103) (lf 12818350140) (lf 15638012103) (lf 15638012103)) (node (lf 16175194319) (lf 8560280119092047478796) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222795) (lf 3539313) (lf 972892981521170502) (lf 11745222795)) (node (lf 105564794618000) (lf 123157516910646) (lf 105564794618000) (lf 105564794618000)) (node (lf 5570600981) (lf 127557845188703) (lf 5570600981) (lf 5570600981)) (node (lf 70926621122665) (lf 891794094777991188) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838921751) (lf 105563585773596) (lf 5838921751) (lf 5838921751)) (node (lf 31339772698647) (lf 945830694914506760) (lf 31339772698647) (lf 31339772698647)) (node (lf 139103322218715) (lf 765686711228645384) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457138689183988937637950) (lf 990882084149559332) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778273) (lf 102266795671606) (lf 778273) (lf 778273)) (node (lf 68723570860077) (lf 81371645861908) (lf 68723570860077) (lf 68723570860077)) (node (lf 7986798631) (lf 666609717912698892) (lf 7986798631) (lf 7986798631)) (node (lf 3490073) (lf 1044928579018194986) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2885787659) (lf 3162443) (lf 115454224400444) (lf 2885787659)) (node (lf 102816082649227) (lf 131952938975276) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410416439435) (lf 111057050353732) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194345) (lf 747678906030800916) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187983) (lf 3506557) (lf 1044950570056351826) (lf 1187983)) (node (lf 11289920813158069854226) (lf 131954281152576) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 135804250415255) (lf 12818743404) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153058410315055288) (lf 909808495837659156) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1261038684136964104) (lf 9297969746852769595420) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 9076653869361651925158) (lf 860280996711710732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 828737105475076104) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 8560280132286187012132) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237135) (lf 117660629778496) (lf 1237135) (lf 1237135)) (node (lf 1564735) (lf 105014367256612) (lf 1564735) (lf 1564735)) (node (lf 66528037642313) (lf 747674511742386188) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195173) (lf 828760191998033970) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90119) (lf 3162407) (lf 828760195756130354) (lf 90119)) (node (lf 2214830097) (lf 1638472) (lf 2214830097) (lf 2214830097)) (node (lf 1581247) (lf 105014501015590) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860028488) (lf 972870987395973132) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 9597722763) (lf 3359055) (lf 7785185340) (lf 9597722763)) (node (lf 1053944578930204810) (lf 9298167914032467279916) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 128656686538890) (lf 120959097602116) (lf 128656686538890) (lf 128656686538890)) (node (lf 1974505) (lf 747678909252026388) (lf 1974505) (lf 1974505))) (node (node (lf 10805715085) (lf 3441023) (lf 127557845287016) (lf 10805715085)) (node (lf 102816485367955) (lf 9298167925027583557696) (lf 102816485367955) (lf 102816485367955)) (node (lf 8191327264458147414166) (lf 6789032397843495747592) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615731) (lf 945837292856688660) (lf 8389615731) (lf 8389615731))) (node (node (lf 6107144219) (lf 9150422815860589019164) (lf 6107144219) (lf 6107144219)) (node (lf 3825655861) (lf 105012756185100) (lf 3825655861) (lf 3825655861)) (node (lf 12987084341976450695200) (lf 945830694041911304) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034753) (lf 765703200144965670) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409392645) (lf 3506479) (lf 909824989048946738) (lf 1409392645)) (node (lf 1351717) (lf 138552290541646) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 891817740988891178) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 828739304498331660) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887580933094851559428) (lf 3440993) (lf 120954064437308) (lf 9887580933094851559428)) (node (lf 11611185293) (lf 7084387492795500675124) (lf 11611185293) (lf 11611185293)) (node (lf 13893181585) (lf 108864469827654) (lf 13893181585) (lf 13893181585)) (node (lf 8121131123) (lf 7305712375291212873748) (lf 8121131123) (lf 8121131123))) (node (node (lf 12013723795) (lf 136349106503696) (lf 12013723795) (lf 12013723795)) (node (lf 64325524299827) (lf 123159932829786) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825608357357961242) (lf 7305577260705321746440) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732019261) (lf 765702101170208804) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 33537051025421) (lf 1409068) (lf 33537051025421) (lf 33537051025421)) (node (lf 136352328261814) (lf 76973599350796) (lf 136352328261814) (lf 136352328261814)) (node (lf 942187) (lf 891787500258377736) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 945847188998209574) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 891813885987291192) (lf 4764803079)) (node (lf 30239724199943) (lf 7084360466799689891884) (lf 30239724199943) (lf 30239724199943)) (node (lf 963883583378350214) (lf 101161445654584) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 13429788193594314407980) (lf 8560181039900245147660) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1171471) (lf 3178861) (lf 115456506216516) (lf 1171471)) (node (lf 8781505959233624260750) (lf 9298086853637220974644) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 63228026183699) (lf 990907373118521426) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130803) (lf 828743702544842772) (lf 16712130803) (lf 16712130803))) (node (node (lf 810733704834072708) (lf 109960827043856) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973740197) (lf 860277697908342792) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956382669815962) (lf 738665112927502344) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140754468946140) (lf 828752498637864996) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 121506840682645) (lf 102266661453876) (lf 121506840682645) (lf 121506840682645)) (node (lf 1126004372998078634) (lf 945837291984273428) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315693605) (lf 1044909888126124040) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 93463052255274) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4899086345) (lf 3195205) (lf 990910677626093624) (lf 4899086345)) (node (lf 10994520702001000833034) (lf 8265006130714777223212) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14564270217) (lf 14497079356) (lf 14564270217) (lf 14564270217)) (node (lf 16040911023) (lf 76973599457292) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842263877932630150) (lf 3375481) (lf 1044943972449714246) (lf 7600842263877932630150)) (node (lf 131954281644176) (lf 9298059835337991585850) (lf 131954281644176) (lf 131954281644176)) (node (lf 7852302357) (lf 14496464991) (lf 7852302357) (lf 7852302357)) (node (lf 13872528070710259417144) (lf 1044916484390289428) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429905047) (lf 131951865233436) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407757334) (lf 1044909887320743944) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123160135155868) (lf 972875385174114312) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105535) (lf 8560181053094384680996) (lf 2105535) (lf 2105535))) (node (node (lf 778263) (lf 136351656640566) (lf 778263) (lf 778263)) (node (lf 35738221912093) (lf 105014366797860) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638257831) (lf 738667309266403340) (lf 15638257831) (lf 15638257831)) (node (lf 3440925) (lf 891806192492920874) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 97863783120946) (lf 1106053)) (node (lf 532513) (lf 131954818023496) (lf 532513) (lf 532513)) (node (lf 1581121) (lf 945860936248999974) (lf 1581121) (lf 1581121)) (node (lf 136905372803301) (lf 765688910251900940) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476787339) (lf 3539279) (lf 1044946171204288572) (lf 11476787339)) (node (lf 24741897609229) (lf 8264952088618760306734) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322920488879339945998) (lf 127550328922180) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679251) (lf 765693304540315668) (lf 7852679251) (lf 7852679251))) (node (node (lf 1319057) (lf 7084252365015470014480) (lf 120954064568412) (lf 1319057)) (node (lf 837769598330101906) (lf 117661166649416) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 123709622509769) (lf 7748263089678137262088) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980599027) (lf 118757188796436) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361555) (lf 109961632350236) (lf 10537361555) (lf 10537361555)) (node (lf 8120639543) (lf 891789698409218060) (lf 8120639543) (lf 8120639543)) (node (lf 141302345474265) (lf 74774038937608) (lf 141302345474265) (lf 141302345474265)) (node (lf 17249050873) (lf 828753598149492774) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630683653) (lf 3227955) (lf 118759202127922) (lf 4630683653)) (node (lf 1315106070263537668) (lf 131956428636256) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12027664488512367419398) (lf 105014769909802) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16040943787) (lf 990868890009960460) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887652997286160605188) (lf 3539297) (lf 945864778902454340) (lf 9887652997286160605188)) (node (lf 61026049810471) (lf 7379562419573154644020) (lf 61026049810471) (lf 61026049810471)) (node (lf 16175079625) (lf 108859436556358) (lf 16175079625) (lf 16175079625)) (node (lf 68727597867061) (lf 8117369114535909539860) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161436819) (lf 7379472327789397770256) (lf 14161436819) (lf 14161436819)) (node (lf 33538930286629) (lf 138553498501216) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510733439131) (lf 8117233999950018412552) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366109) (lf 8560054952304818077732) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237020685) (lf 123156845821996) (lf 51129237020685) (lf 51129237020685)) (node (lf 67624059232307) (lf 765693306889125908) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990885) (lf 909801899304763400) (lf 1990885) (lf 1990885)) (node (lf 3252619) (lf 990883184735125542) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134560903) (lf 3277117) (lf 1044936275599589432) (lf 10134560903)) (node (lf 1324114369164140550) (lf 9297969755648862617644) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1646665) (lf 118759604346936) (lf 1646665) (lf 1646665)) (node (lf 7584211047) (lf 909804098328018956) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301739535) (lf 3342701) (lf 14496464964) (lf 5301739535)) (node (lf 12953444497) (lf 102266795671606) (lf 12953444497) (lf 12953444497)) (node (lf 133055269986450) (lf 115461539594322) (lf 133055269986450) (lf 133055269986450)) (node (lf 16577880279) (lf 909808493555843092) (lf 16577880279) (lf 16577880279))) (node (node (lf 810733704834072708) (lf 138548129792016) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 828761849185206420) (lf 860288693024784392) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8389369947) (lf 6789167505832317108232) (lf 8389369947) (lf 8389369947)) (node (lf 1056891) (lf 990882084149493796) (lf 1056891) (lf 1056891))) (node (node (lf 990879889489084564) (lf 113261777895476) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738222026797) (lf 990873288258060308) (lf 35738222026797) (lf 35738222026797)) (node (lf 15638241445) (lf 6567707499954620760076) (lf 15638241445) (lf 15638241445)) (node (lf 3440913) (lf 93465736609834) (lf 3440913) (lf 3440913)))) (node (node (node (lf 900799099506311300) (lf 3342661) (lf 990893080339775544) (lf 900799099506311300)) (node (lf 10994736881380318601226) (lf 109962706092076) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1663051) (lf 127556167467068) (lf 1663051) (lf 1663051)) (node (lf 62129856946281) (lf 738671707312914452) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035172900632860393480) (lf 3506553) (lf 8560280153176907939914) (lf 10035172900632860393480)) (node (lf 63225878454323) (lf 9150566947541339553850) (lf 63225878454323) (lf 63225878454323)) (node (lf 12618104422856248672278) (lf 120959097798748) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775325369) (lf 8117459186528457113620) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214764553) (lf 7379472334386467536924) (lf 2214764553) (lf 2214764553)) (node (lf 101717107859607) (lf 74774576095240) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553499295900) (lf 828737102790721544) (lf 138553499295900) (lf 138553499295900)) (node (lf 2056383) (lf 972892979239469092) (lf 2056383) (lf 2056383))) (node (node (lf 1319063) (lf 1523770) (lf 1319063) (lf 1319063)) (node (lf 68723570810925) (lf 909832139095752740) (lf 68723570810925) (lf 68723570810925)) (node (lf 16577781927) (lf 8560027917512914272268) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 118758665191466) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 945853783786160178) (lf 1204359)) (node (lf 6510092321) (lf 1753174) (lf 6510092321) (lf 6510092321)) (node (lf 96718788228421268288241696) (lf 105014501408806) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9150666052579048063176) (lf 801717706734059532) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624500363) (lf 3473751) (lf 1044950569250865212) (lf 13624500363)) (node (lf 59926403964941) (lf 8265069182209072152622) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893197967) (lf 7785406532) (lf 13893197967) (lf 13893197967)) (node (lf 7718199347) (lf 972870987932844052) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422740499) (lf 98965710602256) (lf 3422740499) (lf 3422740499)) (node (lf 1089973376620322962) (lf 138551887888456) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1117015867454570696) (lf 630578721870413832) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846315739) (lf 990873289667346452) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627475) (lf 9298239962830412316700) (lf 12550627475) (lf 12550627475)) (node (lf 106115288719541) (lf 945832893937762316) (lf 106115288719541) (lf 106115288719541)) (node (lf 17248821465) (lf 118756383162376) (lf 17248821465) (lf 17248821465)) (node (lf 17249018097) (lf 91266713354278) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11074084997) (lf 3424565) (lf 101159633649720) (lf 11074084997)) (node (lf 125905692565637) (lf 138554572243056) (lf 125905692565637) (lf 125905692565637)) (node (lf 118211393167559) (lf 97862910771250) (lf 118211393167559) (lf 118211393167559)) (node (lf 1126030764498567338) (lf 891789696731480076) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 95118293082253) (lf 3260771) (lf 108859436351556) (lf 95118293082253)) (node (lf 11745452175) (lf 9150449850652492824628) (lf 11745452175) (lf 11745452175)) (node (lf 131956429406408) (lf 990902975072010314) (lf 131956429406408) (lf 131956429406408)) (node (lf 8121147507) (lf 828743699323617300) (lf 8121147507) (lf 8121147507))) (node (node (lf 1946329107) (lf 95667175669776) (lf 1946329107) (lf 1946329107)) (node (lf 64325255864357) (lf 8265105228598277226574) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003407855819) (lf 6272631650169745866760) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419804) (lf 801730898189238308) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736280084) (lf 98967723868206) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 67623924883483) (lf 105013293056020) (lf 67623924883483) (lf 67623924883483)) (node (lf 133056612319460) (lf 990910674404868104) (lf 133056612319460) (lf 133056612319460)) (node (lf 3326211) (lf 801734199945347114) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 8560181064089500958776) (lf 13355835527)) (node (lf 100067236438150) (lf 9150404810258172526636) (lf 100067236438150) (lf 100067236438150)) (node (lf 57729259970569) (lf 990896933730746424) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449731119) (lf 1044953870201847820) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956871) (lf 3457393) (lf 127550597431364) (lf 9731956871)) (node (lf 16174817453) (lf 109963377180726) (lf 16174817453) (lf 16174817453)) (node (lf 7852499027) (lf 120960776134748) (lf 7852499027) (lf 7852499027)) (node (lf 16577650871) (lf 1044916484390223892) (lf 16577650871) (lf 16577650871))) (node (node (lf 188423) (lf 98966515908636) (lf 188423) (lf 188423)) (node (lf 101167217803412) (lf 891817738707189768) (lf 101167217803412) (lf 101167217803412)) (node (lf 68725987057693) (lf 972870987127537672) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007727) (lf 891802890871013412) (lf 1007727) (lf 1007727))) (node (node (lf 270363) (lf 131953475846196) (lf 270363) (lf 270363)) (node (lf 33539064504349) (lf 81371108990996) (lf 33539064504349) (lf 33539064504349)) (node (lf 7986815079) (lf 7748299120674179547148) (lf 7986815079) (lf 7986815079)) (node (lf 3375385) (lf 945849385739649066) (lf 3375385) (lf 3375385)))) (node (node (node (lf 109960827576452) (lf 3293511) (lf 101162855268408) (lf 109960827576452)) (node (lf 102815948431499) (lf 113261241024556) (lf 102815948431499) (lf 102815948431499)) (node (lf 1486246156383641610) (lf 108864469516356) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1657395039200723052) (lf 6272640663966070390804) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224996691971768328) (lf 3375485) (lf 118761349611602) (lf 1224996691971768328)) (node (lf 63225878437907) (lf 109964048269376) (lf 63225878437907) (lf 63225878437907)) (node (lf 119311441748119) (lf 127550597431391) (lf 119311441748119) (lf 119311441748119)) (node (lf 136904835801273) (lf 972888580119150612) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1261038684136980500) (lf 6862999529118679597084) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 135801968418983) (lf 738667311078342668) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 972878683709046792) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 1044953871812460580) (lf 1958079) (lf 1958079))) (node (node (lf 1269903) (lf 109964048269376) (lf 1269903) (lf 1269903)) (node (lf 95509714830349899919687724) (lf 990882084351082532) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 66528037642343) (lf 747674508521160716) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490079) (lf 1044928579286925354) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 872488965) (lf 3359023) (lf 97863783186482) (lf 872488965)) (node (lf 12953329809) (lf 2031736) (lf 12953329809) (lf 12953329809)) (node (lf 17248559289) (lf 860288695306485802) (lf 17248559289) (lf 17248559289)) (node (lf 1117024664621465800) (lf 7305739392490930634764) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 24740152582155) (lf 3178845) (lf 14496399420) (lf 24740152582155)) (node (lf 59927477723149) (lf 8264961099116549947444) (lf 59927477723149) (lf 59927477723149)) (node (lf 113813078204559) (lf 118760544133190) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 765693308298412052) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 109960827043856) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579221) (lf 136353267253326) (lf 31339638579221) (lf 31339638579221)) (node (lf 1117015867454570696) (lf 6567707497755597504520) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846119099) (lf 747687702123823140) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698373275) (lf 100067101294636) (lf 14698373275) (lf 14698373275)) (node (lf 105565532897460) (lf 1044940126306500620) (lf 105565532897460) (lf 105565532897460)) (node (lf 843877) (lf 74774575874056) (lf 843877) (lf 843877)) (node (lf 17248952513) (lf 118758396428326) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 738671712145571973) (lf 3473719) (lf 990893079265771576) (lf 738671712145571973)) (node (lf 125355869642884) (lf 7084333445201925619756) (lf 125355869642884) (lf 125355869642884)) (node (lf 118210990497927) (lf 105015306715186) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930605) (lf 990868890010025996) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 774698310208405636) (lf 3211625) (lf 118761349333060) (lf 774698310208405636)) (node (lf 96218744414351) (lf 9298059832039456702516) (lf 96218744414351) (lf 96218744414351)) (node (lf 1080987069697294480) (lf 111058459811914) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7986896983) (lf 7748461254658811691028) (lf 7986896983) (lf 7986896983))) (node (node (lf 434197) (lf 7600896307069098344464) (lf 434197) (lf 434197)) (node (lf 64325524299797) (lf 105014367084580) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029675210) (lf 738665110243147784) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852565098911132447113276) (lf 828752495416639524) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 86322065875085) (lf 109962840309806) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001260109995) (lf 891794096455729172) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258181) (lf 8560280116893024223240) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 7748461266753439596586) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3506497) (lf 972892980581646392) (lf 7305658333200028598407)) (node (lf 1035927981531652230) (lf 102266124582956) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490512009) (lf 6375899196) (lf 13490512009) (lf 13490512009)) (node (lf 16175194287) (lf 990868891083964428) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706443) (lf 3178869) (lf 1044953874094161990) (lf 13892706443)) (node (lf 131954281660588) (lf 9298239977124063477814) (lf 131954281660588) (lf 131954281660588)) (node (lf 7852417045) (lf 14497079404) (lf 7852417045) (lf 7852417045)) (node (lf 66528306077753) (lf 909808493555908628) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 109961632350236) (lf 12282159251) (lf 12282159251)) (node (lf 65424767508519) (lf 118760074706952) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709890977949) (lf 6789203534629336137736) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105595) (lf 1044925280483311652) (lf 2105595) (lf 2105595))) (node (node (lf 221207) (lf 105565330604086) (lf 221207) (lf 221207)) (node (lf 68723570860061) (lf 860278799299035172) (lf 68723570860061) (lf 68723570860061)) (node (lf 6912794663) (lf 666609718449569804) (lf 6912794663) (lf 6912794663)) (node (lf 3244315) (lf 93465736675370) (lf 3244315) (lf 3244315)))) (node (node (node (lf 5033271307) (lf 3195211) (lf 14496071740) (lf 5033271307)) (node (lf 129205167055019) (lf 136350985551916) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206509461643) (lf 115461539381316) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194345) (lf 747678906567671828) (lf 16175194345) (lf 16175194345))) (node (node (lf 88520417976457) (lf 3539325) (lf 115456506429522) (lf 88520417976457)) (node (lf 11289920815357093109778) (lf 136352327729216) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 118211661586583) (lf 7785513055) (lf 118211661586583) (lf 118211661586583)) (node (lf 1121531562716496056) (lf 909808496374530068) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1269787) (lf 6863008536317934354460) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 765688908842614796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827023) (lf 828737106011947016) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 990882085223497764) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564823) (lf 123158187999296) (lf 1564823) (lf 1564823)) (node (lf 532543) (lf 90167738884132) (lf 532543) (lf 532543)) (node (lf 13282196226605860044900) (lf 6789167508031340363788) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227941) (lf 828760192534904882) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155655) (lf 3211559) (lf 97861098766386) (lf 155655)) (node (lf 4362346525) (lf 113263120072776) (lf 4362346525) (lf 4362346525)) (node (lf 1564859) (lf 105014501081126) (lf 1564859) (lf 1564859)) (node (lf 136905372803303) (lf 8117333081340843999244) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10403029131) (lf 3440975) (lf 118760543928380) (lf 10403029131)) (node (lf 1053944579064422538) (lf 9298239971626505338924) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 128657491845258) (lf 120952655151172) (lf 128657491845258) (lf 128657491845258)) (node (lf 2105585) (lf 747678909788897300) (lf 2105585) (lf 2105585))) (node (node (lf 1187981) (lf 3506559) (lf 14496465004) (lf 1187981)) (node (lf 133603213615283) (lf 9298239982621621616704) (lf 133603213615283) (lf 133603213615283)) (node (lf 9076798002144061571222) (lf 630578718649188360) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615707) (lf 945837293393559572) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959644179) (lf 9297996768450533867548) (lf 3959644179) (lf 3959644179)) (node (lf 66524279136309) (lf 76972189777932) (lf 66524279136309) (lf 66524279136309)) (node (lf 12987084341976450695200) (lf 118756383096840) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 801732000922091558) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483134469) (lf 3522863) (lf 945853786067976242) (lf 2483134469)) (node (lf 1315079681447600132) (lf 123159664394326) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 47834058006599) (lf 118760074985514) (lf 47834058006599) (lf 47834058006599)) (node (lf 8255266859) (lf 828739305035202572) (lf 8255266859) (lf 8255266859))) (node (node (lf 9887652990688889487364) (lf 3473761) (lf 127550597431356) (lf 9887652990688889487364)) (node (lf 95119165653132) (lf 7379535397975390371892) (lf 95119165653132) (lf 95119165653132)) (node (lf 16175079631) (lf 108858899685446) (lf 16175079631) (lf 16175079631)) (node (lf 66528306159669) (lf 7453286327881157722132) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14161207443) (lf 138548129792016) (lf 14161207443) (lf 14161207443)) (node (lf 29140480991253) (lf 138553095848026) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357895706) (lf 7453151213295266594824) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889558125) (lf 7305676355290286866468) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 33537319477269) (lf 113261241024556) (lf 33537319477269) (lf 33537319477269)) (node (lf 136352328261812) (lf 860277698713649172) (lf 136352328261812) (lf 136352328261812)) (node (lf 1594336947366314084) (lf 891787500795248648) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3195139) (lf 1044953871946678310) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3522875) (lf 945857082321043512) (lf 2617434119)) (node (lf 56628540203047) (lf 7379508371979579588652) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035941177416278150) (lf 891817741928415288) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13429788191944845590572) (lf 891789699281633292) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1140973579) (lf 3244397) (lf 120960775323716) (lf 1140973579)) (node (lf 12953444525) (lf 9298122882434240004148) (lf 12953444525) (lf 12953444525)) (node (lf 133605361377491) (lf 1004423677276291154) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 828743703081713684) (lf 16712130791) (lf 16712130791))) (node (node (lf 85771907383428) (lf 113259361976336) (lf 85771907383428) (lf 85771907383428)) (node (lf 101716973740181) (lf 860278797419986952) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810525) (lf 738665113464373256) (lf 1810525) (lf 1810525)) (node (lf 140754468946140) (lf 828752499174735908) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 121506840682637) (lf 105565196386356) (lf 121506840682637) (lf 121506840682637)) (node (lf 1126004372998078618) (lf 118760074805268) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852564549) (lf 74774576201736) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 118758664798250) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205138888510980100) (lf 3227973) (lf 1044953873154637880) (lf 9740205138888510980100)) (node (lf 10994736881380318609451) (lf 8855301941074556616748) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 15638012041) (lf 14496292924) (lf 15638012041) (lf 15638012041)) (node (lf 16040714415) (lf 6567779561946705330196) (lf 16040714415) (lf 16040714415))) (node (node (lf 1187857) (lf 3424633) (lf 1044943972986585158) (lf 1187857)) (node (lf 1466419) (lf 123157785346106) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1044956066809110620) (lf 1761367) (lf 1761367)) (node (lf 13872528070710125199416) (lf 81371108769812) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 963870385950048390) (lf 136349911810076) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107957927) (lf 105012488142856) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135030266232520860) (lf 8560090965708674318344) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056439) (lf 891802893421166628) (lf 2056439) (lf 2056439))) (node (node (lf 778255) (lf 138550679928886) (lf 778255) (lf 778255)) (node (lf 68723839311917) (lf 105014366863396) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040911047) (lf 7305649320498383061004) (lf 16040911047) (lf 16040911047)) (node (lf 3473693) (lf 909820591002435626) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 97864319991858) (lf 1138821)) (node (lf 794657) (lf 136352864600136) (lf 794657) (lf 794657)) (node (lf 35738222010401) (lf 118760074952742) (lf 35738222010401) (lf 35738222010401)) (node (lf 132506789388489) (lf 801717703512834060) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624270987) (lf 3359063) (lf 111058459639868) (lf 13624270987)) (node (lf 59926403964965) (lf 9297978763947629002798) (lf 59926403964965) (lf 59926403964965)) (node (lf 12322920488879339913230) (lf 12818677828) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679219) (lf 765693305077186580) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 85771570872336) (lf 127551134335080) (lf 1204243)) (node (lf 1089973376620331187) (lf 123158724870216) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 136904298930391) (lf 972854494452875272) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980599019) (lf 118757188861972) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361547) (lf 9298059818845317169180) (lf 10537361547) (lf 10537361547)) (node (lf 4362543157) (lf 909832137485139980) (lf 4362543157) (lf 4362543157)) (node (lf 123709890961569) (lf 74774575808520) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249050865) (lf 91264028999718) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630814725) (lf 3277107) (lf 990889782341763122) (lf 4630814725)) (node (lf 10773348927599370608644) (lf 136354475212896) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12027736546106405347334) (lf 93466273767466) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16846250187) (lf 1044912086343712780) (lf 16846250187) (lf 16846250187))) (node (node (lf 86321394720907) (lf 3162467) (lf 118760543928388) (lf 86321394720907)) (node (lf 11142328850567594852366) (lf 105565196386356) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101141137) (lf 945866978798223434) (lf 15101141137) (lf 15101141137)) (node (lf 8121131061) (lf 8560090972305744085012) (lf 8121131061) (lf 8121131061))) (node (node (lf 1220629) (lf 94567664025616) (lf 1220629) (lf 1220629)) (node (lf 33538930286613) (lf 136355548954736) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003542139083) (lf 8559955857719852957704) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366077) (lf 765702103854563364) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569877) (lf 131952938975276) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064422427) (lf 860285395295158292) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925351) (lf 972892977360420872) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 801734196187250730) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3309885) (lf 101162318069816) (lf 11208302727)) (node (lf 10847144912193109417990) (lf 7084369473998944649260) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259987013) (lf 118760075100216) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584211023) (lf 972892977628856332) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154239499) (lf 3285391) (lf 1044956066809086020) (lf 3154239499)) (node (lf 16174817455) (lf 9297996782744185028662) (lf 16174817455) (lf 16174817455)) (node (lf 133055538421906) (lf 115455969452114) (lf 133055538421906) (lf 133055538421906)) (node (lf 16577880247) (lf 945837291111677972) (lf 16577880247) (lf 16577880247))) (node (node (lf 98966516703364) (lf 9298167898639304491024) (lf 98966516703364) (lf 98966516703364)) (node (lf 101167217918116) (lf 105012487749640) (lf 101167217918116) (lf 101167217918116)) (node (lf 68725718605853) (lf 765686707470549000) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 1044925280483246116) (lf 1056887) (lf 1056887))) (node (node (lf 990879889489084556) (lf 117659824472116) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738222026781) (lf 1004423673115541524) (lf 35738222026781) (lf 35738222026781)) (node (lf 15571132580) (lf 6789068428839538032652) (lf 15571132580) (lf 15571132580)) (node (lf 3457297) (lf 93466273480746) (lf 3457297) (lf 3457297)))) (node (node (node (lf 900799099506311300) (lf 3162439) (lf 990893080876646456) (lf 900799099506311300)) (node (lf 102816082665643) (lf 8265042159511796252716) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829174300683) (lf 12818677820) (lf 58829174300683) (lf 58829174300683)) (node (lf 70926084186217) (lf 7748371182666264117268) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1224988445433233416) (lf 3539321) (lf 111058459918410) (lf 1224988445433233416)) (node (lf 32439284424723) (lf 9298167921729048674362) (lf 32439284424723) (lf 32439284424723)) (node (lf 12618104422856248573974) (lf 120954064461916) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141303956185305) (lf 8560181044298291658772) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3825377289) (lf 94568469331996) (lf 3825377289) (lf 3825377289)) (node (lf 135802102669479) (lf 860268902083624972) (lf 135802102669479) (lf 135802102669479)) (node (lf 794719) (lf 7305739390291907379208) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 8117513238520078680100) (lf 2023663) (lf 2023663))) (node (node (lf 1319055) (lf 123157785346106) (lf 1319055) (lf 1319055)) (node (lf 68723570810909) (lf 945860936114782244) (lf 68723570810909) (lf 68723570810909)) (node (lf 15503777959) (lf 738667311950757900) (lf 15503777959) (lf 15503777959)) (node (lf 3408159) (lf 118758665257002) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204363) (lf 3260715) (lf 118759201734706) (lf 1204363)) (node (lf 10805813393) (lf 1785946) (lf 10805813393) (lf 10805813393)) (node (lf 11806492703664705601568) (lf 105014501474342) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1117024664621465828) (lf 801717707270930444) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7453250302387237781643) (lf 3490135) (lf 115456506216508) (lf 7453250302387237781643)) (node (lf 33538124849165) (lf 9150512897748741242926) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040714439) (lf 909835982755938374) (lf 16040714439) (lf 16040714439)) (node (lf 16577880275) (lf 8117333085738890510356) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422773267) (lf 100065222246416) (lf 3422773267) (lf 3422773267)) (node (lf 1482805) (lf 8265123239698251857992) (lf 1482805) (lf 1482805)) (node (lf 123159866687688) (lf 630578722407284744) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846315707) (lf 1044916484659019796) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111123) (lf 9298275991627431346204) (lf 14698111123) (lf 14698111123)) (node (lf 136901614297269) (lf 118760074739724) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101272225) (lf 990866690986770440) (lf 15101272225) (lf 15101272225)) (node (lf 17249018081) (lf 91267250225190) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10000375941) (lf 3522869) (lf 891813885987225656) (lf 10000375941)) (node (lf 125906229436549) (lf 138555109113976) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007486189767) (lf 891817741525762098) (lf 127007486189767) (lf 127007486189767)) (node (lf 68727060930667) (lf 909804095509397516) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 95118293049477) (lf 3309923) (lf 118760812396612) (lf 95118293049477)) (node (lf 16040452267) (lf 9298023803242437673012) (lf 16040452267) (lf 16040452267)) (node (lf 123159128375440) (lf 1044946177043005514) (lf 123159128375440) (lf 123159128375440)) (node (lf 8121147495) (lf 828743699860488212) (lf 8121147495) (lf 8121147495))) (node (node (lf 3557007381) (lf 9297969740255699828752) (lf 3557007381) (lf 3557007381)) (node (lf 64325255864341) (lf 9150666047623862812768) (lf 64325255864341) (lf 64325255864341)) (node (lf 120410684874907) (lf 6567779555349635563528) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419772) (lf 7305712384087305895972) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736280076) (lf 100067235512366) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 94905178124558541550665754) (lf 81370236289044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 1044953869933412360) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 828755793951522858) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 891813888537444408) (lf 11208417415)) (node (lf 126456052433063) (lf 9297978762848117375020) (lf 126456052433063) (lf 126456052433063)) (node (lf 1477220814650114056) (lf 105015709368376) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16175194347) (lf 118756651925516) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745239183) (lf 3482023) (lf 127551134302276) (lf 11745239183)) (node (lf 16174653585) (lf 7896107283534492270646) (lf 16174653585) (lf 16174653585)) (node (lf 6241804309) (lf 120960775348316) (lf 6241804309) (lf 6241804309)) (node (lf 2039929) (lf 81371108704276) (lf 2039929) (lf 2039929))) (node (node (lf 450583) (lf 100066027552796) (lf 450583) (lf 450583)) (node (lf 1499191) (lf 909832137216704520) (lf 1499191) (lf 1499191)) (node (lf 8389369885) (lf 8560054936911655288840) (lf 8389369885) (lf 8389369885)) (node (lf 974959) (lf 945846087204765732) (lf 974959) (lf 974959))) (node (node (lf 270359) (lf 136351522422836) (lf 270359) (lf 270359)) (node (lf 68723570860085) (lf 81371645599764) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274567) (lf 972858892767887372) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 118758664863786) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1138699) (lf 3342663) (lf 108856349327420) (lf 1138699)) (node (lf 129205167038635) (lf 117659287601196) (lf 129205167038635) (lf 129205167038635)) (node (lf 1486246157188947978) (lf 108858027065412) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 1657395039200723048) (lf 6567788569145960087572) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956877) (lf 3391869) (lf 8560280157574954451026) (lf 9731956877)) (node (lf 11289668611578937106450) (lf 9298059838636526469184) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 135804250415303) (lf 127556167565416) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315186392) (lf 8117477200926966628372) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1261038683465875464) (lf 7084360458003596869660) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 135801968320663) (lf 860278797688422412) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843423) (lf 8117396129536604045320) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 118758262538276) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564827) (lf 1572928) (lf 1564827) (lf 1564827)) (node (lf 95509714816837451367415836) (lf 1044940127917113380) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 66527500755017) (lf 972868788372684812) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522847) (lf 1044928579823796266) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1409359877) (lf 3408175) (lf 97864320057394) (lf 1409359877)) (node (lf 15100813457) (lf 2064508) (lf 15100813457) (lf 15100813457)) (node (lf 17248559265) (lf 105014769451050) (lf 17248559265) (lf 17248559265)) (node (lf 1117024664621449416) (lf 7748461250260765179916) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 15944059559941) (lf 3318163) (lf 14496464956) (lf 15944059559941)) (node (lf 11611234469) (lf 8855256909476329340980) (lf 11611234469) (lf 11611234469)) (node (lf 8781650092016033906830) (lf 990900776048754758) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 6789203541226405904404) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 1179664) (lf 10403094675) (lf 10403094675)) (node (lf 64325255864371) (lf 138552290541646) (lf 64325255864371) (lf 64325255864371)) (node (lf 136354476007624) (lf 6789068426640514777096) (lf 136354476007624) (lf 136354476007624)) (node (lf 9298289549712696230074) (lf 972868789983297572) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8043618171440365453450) (lf 102266124582956) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1116998273120780468) (lf 105012756578316) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 876645) (lf 7453376393276635529224) (lf 876645) (lf 876645)) (node (lf 17248821441) (lf 91266713419814) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1105927) (lf 3359035) (lf 1044936275599523896) (lf 1105927)) (node (lf 125356406513796) (lf 95669054717996) (lf 125356406513796) (lf 125356406513796)) (node (lf 127008023109831) (lf 105015306780722) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314408036) (lf 1044912086343778316) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 774704907479523466) (lf 3228009) (lf 990907372917112900) (lf 774704907479523466)) (node (lf 131403384971431) (lf 119858847760436) (lf 131403384971431) (lf 131403384971431)) (node (lf 131956429357200) (lf 118761350226002) (lf 131956429357200) (lf 131956429357200)) (node (lf 7986896951) (lf 972878684514353172) (lf 7986896951) (lf 7986896951))) (node (node (lf 3557007381) (lf 9297996761853464100880) (lf 3557007381) (lf 3557007381)) (node (lf 64324987297813) (lf 12818571332) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191345281055680184474) (lf 7305649318299359805448) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792886373586534460) (lf 828752495953510436) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572230805) (lf 1425454) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001260109979) (lf 909832138022010900) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258149) (lf 990866692060708872) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 972878685990748202) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3522881) (lf 8117513249515194957880) (lf 1122313)) (node (lf 1400875) (lf 9297996777246626889772) (lf 1400875) (lf 1400875)) (node (lf 128107668906183) (lf 108864469516348) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943823) (lf 990868891620835340) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222791) (lf 3277173) (lf 118760544239686) (lf 11745222791)) (node (lf 131953073684624) (lf 7379562422871689527354) (lf 131953073684624) (lf 131953073684624)) (node (lf 7852499013) (lf 14496399455) (lf 7852499013) (lf 7852499013)) (node (lf 13872528070710259515496) (lf 945837291111743508) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429642899) (lf 1277980) (lf 14429642899) (lf 14429642899)) (node (lf 30239992635415) (lf 118756383383560) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053766813) (lf 801715504489578504) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105591) (lf 90167201792036) (lf 2105591) (lf 2105591))) (node (node (lf 221199) (lf 109963377180726) (lf 221199) (lf 221199)) (node (lf 35738221977645) (lf 860280998322323492) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040927463) (lf 6272631652368769122316) (lf 16040927463) (lf 16040927463)) (node (lf 3277083) (lf 93466273546282) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2885902347) (lf 3244363) (lf 120952453627964) (lf 2885902347)) (node (lf 837765199746654346) (lf 138550008840236) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 129207314768011) (lf 115455096930372) (lf 129207314768011) (lf 129207314768011)) (node (lf 1974511) (lf 7453232284685629177876) (lf 1974511) (lf 1974511))) (node (node (lf 9731940489) (lf 3359103) (lf 120960775454812) (lf 9731940489)) (node (lf 102816619602099) (lf 138551351017536) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804116164759) (lf 5460866824533992112136) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854497302006923448) (lf 972892978165727252) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1946378259) (lf 7084387479601361141788) (lf 1946378259) (lf 1946378259)) (node (lf 9076653869361651826838) (lf 860285394758287372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 74771354583048) (lf 1843297) (lf 1843297)) (node (lf 8658067521) (lf 990882085760368676) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564815) (lf 131954281152576) (lf 1564815) (lf 1564815)) (node (lf 516155) (lf 860280998456541222) (lf 516155) (lf 516155)) (node (lf 13282160193960349040712) (lf 765688906493804556) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3260709) (lf 7305739413381651562546) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p38245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21a43d788df10ce1eb446388650f5222f4311906b189a31443dc91b10d4a168c2fa86b3062e46b2352c0fd1aea46fc43d905b20d2412422a906b0b6e108c43287a9117a218c3d288af23d61a9430051ad8b6e03f46ba91bf2092115483491ad20d613948d98ebea36341a48d8906a8f7316dc2ff86050c7e17542e986db0e5a1c8c3ad88ff0f7222842c08a1b238f28142568a18a37f008c824487b90f641228ded1df0ff946ce01d8238a35b0a2414f91e30c4a3efa8d0c88f12021f5243dd06b10f64682832c4e509be136475f906520ba048c8de51a18b56137c26c91c7090d21ee07e8d7520d616dc8248455234241a443387ad118e022c71080951f7e46fc8358625236503f6824906b01fa137c83240fda0d603f400b887b237a416a8ccd17510c521ee07e906b235a1a3482e85a500ee005c2db85ad2332468443187a510f611dc29084cea36716dc8d951ada35a41a28dec5ad09b246f28d6c0fd00ee41ac2db91d71e8641248cc91a110c6219c3d287ad115e47cc3e2905b012a022c7df8e210c4a00a414a80a70b4e039c2eb91ad08ba414a8f9c62301fa01dc00985b710f622bc23a848b23e2414c2eb85a6a3e316a422e8446a3df169c8f6c8c511e222ba07ec0fd209147ae31185a6a3cf009c14d822ea3cb188c32151db824200628eac03123c903f683580fd0066139475f40fd81fa41ac8ea8018a3b30cec145822ea3ab139475f84d9024641728dac625052a190a8aec72f0c892046085806a900b040403540fda0d240ec8ea8fbf01fa014482985d7009e3e2c026804b007e00540068c4f18a620147a19049005200b47108ebf054a46d2402c2930c4a000483585b70b5a0cec11487f90f4a20144088829049a09ac8ae835707520c5480151d5a3aa03f4026804b001a313c6299049005200b47108ebf054646d607f886f817206f40e1820081fb0134025800d0b56313c62991d923b63d0c8f38fbf10de3884151828501fa08040c880ff00e903f600680fd017921be824906900a2414c22785d7007e16dc21188630f4a21bc217848b236a47a614e903aa36b41a483585ab236a188c242905aa36b16dc8da9068a3cf4124834862500a2414c227906b0b6e40ec149872f23c5479608080bca3c7108c32391e190ce477e47188c6a3bb19ac16f51dba0d616dc8e2822ca3b30144829803f002a41243fc87a510de175c83585ad089e10c427384d9099a41728ebc22523ab17cc2e751d390021ece3d9886b084546de8db8810a3a33d0c83491cf853240ea8e6c28f045546662269198a39721ac3d9880104554726022842ea34700c48d151c7a0ca14a482e51c5867640ea8e0c6d502ca0df28dfc29520d146668cc91bf20b546668e09198a387042c03751c18052008c8e05199a33241aa8d5c7f9045546662d6801709ca137c26c8ebf20ca417426791ab20a611448cc91c19aea469471051ab8b5a005c267819b099a16a4009800f189e314c22384fd01ba08040e28146a333148403b844f08a2419c6ba91a90b9a039c7a190692356188c053919908ed46fe2d6801720d6137c26c9065237b41748ddc529099d46e643d91b791e2218a8d6c013001e17348339049236e11548d651b7a0d21894824906b236b108c43387ad118e46ce32391b18e5e40ea8d7c491088d46b60378d74a3570a3c14d8fbf011238828d4c013001e01ba8d3c87b11e21fe28d2c013001e468e080806ca343139475f8017001e108c26f802920ca38848cfc1c9028d46762e4833f045d466e36a81650a0d466643d88f10f85465e37291958fb622ac476446988d201ca0a7c5cd047505260a78011029101d604480b880e701d400680728c2b118c30a91938dd21bbc3bb51918bca463e1b6864980ae096a322c6490b3e19128c6d1810289462e3118646a31318cc04a8484a30f0a9472051858006203a8c1c08905660a0a8c0c11f023a08028bfc60122df45bc402517d8afa199c24f511585263caa3a5c1bd038602c4100811d22291d263a4875d0e95445605d8019037a070c88a480f8d1e0bea3dbc7b7101d45ee4068875913e21d28a7d14f102145e648088d0a2ef23c443d51758f4a21ba8b9c12102954576001832522b945c6437916f91e222ea8b6c8f1102145ae1498f48a2d3005c0a651678c4a09a28b2c5d7085d458e3d488bca2c3048c0a3515f802e051a8aec3ab22b71a3c17e482f8f5e20ba438c7a910e145661a582389057173411e4807900e23cc415515788b618628aac8811031454e323915190f6453e47888c4a29b1dec33b514b91e6201a8a4c6850c31451e00e8de491031ecc4405145900e23cc40951438f021b828a0c8f1100944fe416881591c6205289ec5d90c0144ee091814ca27303d489bc8a70f9f235c3e7513582be058c00c513382c2057400c51318e22064c2a0512f819603ca896c05b04b544ae1fe8416a253023415a8286a24f0d1c892c12106212b4e1c8838f070a2b4a891c1ed03e6073a890c18f0326121a88fc7650ec606fc0e28200a23707bc0fa81cea233137c26990629b43113c22a8da09e633cc488c911b1ea60c6c8074f319e620cc418c832d1e7544763b2875d03220f1a88dc31f066a3cca88cd1191e63446c192833b1e61446e7a383212009446679e8ffb0652410a88bc053222b015c1005113806e0532888c2150829) (ReplayFast.packedGroup 6 0x209a3e9c8610fa507a645581e88fd322ac3f448539156222a3e8c8ab0fa11f6e45587da8017214c005485190a62142401c85310051f2642987c88f83214c3e0483390a620ca3d8c89f0f611f1e44f87c691ab235c46a488991ae2222411c8d7104520d64748834912723a4449487991d221e2467c8f911ed226e47c889a908323e442048b1920222c23eec9010fb922664808898911f240444748859202221241fc901107d20e648088388f6b233c3da48b9919e237a426c8cf1099062e471818a90ff238c43f484b91c6212a3e2c8e30f891fd647887f48f4723c43d1475b92121d6a45bc9030eb522d6483875a916724143ad48b191fe1d6a2d3c8b50b4d22be45985a68fef22c42d347f5915e169a3f9c8b90b4d1fc645b85a683d31fd40f447ed8fe607a23f1c7f703d11f7e3f881e88fbb1fb40f4418b8fba062a3dac7df0315002e3da800a8f631ec400547ab8f56002a3d3c7a700151e8e3d1800a8b0f08242b78587114623e43f18183036a23dc38487391142240441f832b076d1ee62e087b8876f0ffc1db43b987fe0ee2292c5710a4913b62b984ec89d715cc27544ef8ae613ba247c575091d4ad62b785848b0315bc2c045838ade160a94dc21525354a3e203928e884310142105259880e4962915c21324554ace3c591bea47318a491c51e78b8a479a8f8c05123e146c61ff91b0a263157c898515980764562162c40b0589127e2be849e8a7b15e429e437b88120dea1bfc40906fd0e062048380878b101c1e243c3880e0f0a285c57b0a1514262bd85088a0f15ec283437988120de21bec40906f9140e2bd85028a0b15ec282459b8aee166a2a2c5790a8915062bc85408a7f15e429f45438af2150a8cdc57b2335470620491c0828b00cc9328144a56305d4957c8a50faf23a43eb520d8bde48323f7c7ef03d14ab62a89292912f22ac44b483b91d220ea955c26f07854aa60c881caa54f095412b800d1f4316a411f4e819d023e82952c2b52547023414152a18396064c2b1529f8bda179437c42c38eee0b0c100529d80b617bc22540db81be036c00c529b8ade1e2c2c24eff9dfe137426c8ee09dff3bfc27290bc9f3727d41c489de9d034a6c74084e51f354a6e26e84d91cf9497e01a925f0b5208f294cc5e51056003412d5297830606d285fc4dd217d4a5627284dd2181066e0cd80d304011fae43087eaa5270854939529183121c2c2608524a51f1c4c1e245898ade1622946c5e50c354a2e159829f04b24a26009827e8caf196432b85b4a50f2294473c8e911cd4a162b782090aa61612941c393071a277293fc0b503a1344693f8d11035e06c467f4d119a5a06ac68852818bca185a93fcd211a0e06b46c4527d809e49ee019806aa1f30acc14050d39e2a434c26d90f8a4ef1a7c93b5279831e02c40e54fa58f1e1d0a7d0ce871f4a136c7d050979db2425c26d9084a4ef04b4266527588d6124422552738ade1e2c2c291ed225549c601b82a100e90f1e20383c6a4df00d4936c04f00d5206e429881aa4d728041c489e4a4d3048c26752678066051c932c01500d5498e18a801904f649860cc83c8a4bf013c12d525d8bda17a43bb525b8246133292cc713078d41963c7906488431e4c210525791821efe44f87bea4ab00cc03852538bc6111a8bcc5e504ad20768bc881c8bb7032c15843618bb61a441b085a7049a1edc45c43c9880e0f22928c4070e260f22927c191039d493631980950509492e3bc86ad0e7149262de8600a48f199433085b4a48b01ec1355243928a26340508a6ca48349048648453215d490622a845121b92b4e710816f1bad2ad68b687c295432b4c55a8a9b07262a8255ac389071a2ad291fc03b028948f63b3875d0dfd48ee3bd8738a473020c135486b913e21aa91bc6830cfa1dda91ac039047136c66d88dc109b2365a919c5af0b621c7a896c5ef225948c6202879f04421082917c6510806032c15744178efa0ff410a83e7082d48b63bf8414a45715bc3c385868e9702d4058874b00a60062914c5c100421ee2913c5c10e5e191a912c5c50c4a01ec8f38269244745b43fc522181861e343bb521f8dd61bc43bb521d858a023c0718484a437020c134482991e220a290cca790c7a2cb290bc34b242b00ec11f5213a42617242e290d8a4273d7c2e08f6086c710041b147ad8f5a21928dfc3fd237d48460118422a41f0154071844aa41b016c15d8258a4171734904c2a32389481e0458482a40b2154901c901103906ce2b785870366480645191ff91f21f8a061c70f0e1a16d205fc0bf001e030a8fec08b090947ee2028420a3f31c442af8746a3ef194433b51f58116121a8f9c55f0e9147b642e88a9915622a28f5c5cd23af0a948e2c039047946fe10a8418a3631c2c0c483b6a35b101c38d90658cae1dda628c579080e1c743bb41d38d3e04b418841d183a207ac0e948f38b4e47b432348c78b7e08b245ec5dd009210c243dc22b0f7b019c3fd87ad91e61ef207ec5b701fa419c2e68f4320d241ac824802f0f5a40ec3dcc33b053208ba3d6d03b0ffa1eb446380fd20ce41242e68f4320d641a42db872f0532191c832862320b51ebe7a191c520d503f62f980fd0b9d1ea61d4840d07e91e9608380bc8e0347a471046fd8e261dda352c7010ebe1bf207ec0fd1aea412422a91bf10f6416c2db90690846)) (q (ReplayFast.packedGroup 6 0x13945d453f9880e1024187830d0b5a004411f53ef982e101c2048405271600ec9f78c01047e0c7c2e68c0327db4fb41cf53eb881210141ce93eaa69f039c9a753eba7d610149f98c02a7ef102c202810b27eb1a1417153f38712271a9f8c409080a0e729f7cc170812101401d823f0b9a304c9f689d7073e1b7460153ed8eca10243b88405073a1be29f4c31b27d14fae9f38c010812101460b831f27d30e7460153e7880e1024187830d271616b40088ba9047e305c19f8bdca7cb1024205804f04a94f8e3288674a5fb0ffc38488b0957b1e24553c21125f925e64bc8abd07ba2a9a34cc69d0d314f86384873aa66f034499b53df841e05d43eb88a50b114f760ce871d0a814ae63be92b8a7b71e5c37d40d381a6035400c53d98f2e4f42971d2e308314f5e0c193d58e120eda9e9c6d307014f4610d859aa6a3084c9a853cf842616221b2c6c302b60d929e6c1590d7213b2421c83b10854f2e40187f2a7930b9c1a953c7a2660064180837ca78b193c33a53c391aa1f9a9e0d21916514efe2fd8a2ca77b17ec51b53bb82ca142a9dcc6b90dc14ede0c681caa76b04ac0938200a767073c927818f05094ec6233861c95b3055c0ac8ad8a62b1e0c1079314a75f1c1c2a6923aa75b08341f1877f071e10529d5c407032208029d4c19107914d260329348a70b056c9c253a7862e4e2c798536da6da108a9d2d205055d4b6e10a92daa7471c2c0c4883f07714e860c89258a73f084491787892406215420c461f83ea4a941e4461d8c3a16a430f4905819a0814482939da26e03c29cdc26f07914d0e9a180f0a733084c98680f2a72f010c126539580ca05e29c9c20912091f963f281baa6fb4df40da53918ece1b3c36a925b0a814e3e019806ca71b222445351b185d246c247ec20f257120de41b88fca7170484186538982ca142295cd2b525721ce254bc0cd01962a5a95dc77d25754e1e0c881cca70b1b0c1b153838d6204fc78a531ba636221a446c7e311194e060ad86c323b14dfe189837ca57f03cc95f81b4a6fb1fa442247df8fae1f7a3f7c7ef03694b9631e92e4a6f7010c2ec921aa6f300dc05c45878aaa161a9bbd1630fed2206247848d0bae220423b5375814e4dce3e4886ca6e309ac021936f8f6220629b6c60126d7458c4325335880e4cd29b4d09f1da2139483e5367a44a01aa9b2d2b925694d8e3eb885908314d860c9855d039d4d7e11c823b001e4d762d58282a6b71c3c14253599136228a9abd2e325654d5689581b726a71fa442e5351819a03c29a7c66b05c54d362e6861aa63f060c98f534b831a063c00c531f87ba4c7a9a4c15702f14d1e0c981cea68b08041b982c4a6871f3c3f6525183224942997c6510196228445392030f9e2354917932f01e14d063af87670e8d4cfe323933d8f92233299dc12302954ce63668776a66f195424653358e2e0f1c34cc6990eed4cce32a82aea6630864927532f852a19d2996c6012657458c3fd488191021fc2994c02901554c9e3188286a64b1c6c1e453238e22156c3a3519d819619448ce52f387d24bca329c3dd0ca54c863b782c4a4e70fa4939531f8e120ee298ec77f22561cec4678856a637224c277531980ca03ca965d2cb0ce94c5e1098065262b16249578178a6271f5c3e65311900621b2987c06501ea4c3689b8588a617480c3e55309882a4b240bc5307a2660dfa982c0d1091d4c0e2aa92d6a4e7081c2aa9272a6031c742a252d78412028491592d7114e077c3e780f08d831b0c0ad84ee8ca71c240c183ff0aaa1df4104856f1142228c41f91ff119e0ee41db81b5036e1cec39c88ff00f6189434781110c8623148b688290fea09a417d86c10ca622c296ac64f25a94bfe01b80baa5fb44ac97180f08fcb1f943eb81748fdf47fc3f747eb8fd623f297dc1890e160ee297cce0505363fb297bc1b7257e03c297ac5e504b14bce3bf912aa5e3064c2a152ef8bde1122976c5c525d70a6c8f392e9a37a191a96bc20925ad4b963bd92e524551d4690182ae8cf304e40da46738cf21d4433952e59146229c46788d525c94b9e3c4912aa5cb1cec3aa8674a5c71f4442e52e1842a4b7e3c5912b25bb21744548588a5b71e2c89552d9806a08fa96bd22b240206da96ac0cd09194b4e3e780f2a5a3235433b52cf8116030246dc85f11b54b3601a9282a5974b1c2c452c98fb62172963c8a911b14b163e980f2a587042c03952c18caa0ac295fc7cf0fcd4af63838524a5774ad439d92b9919e228a95bd22b226e03ca955c81b0fe54a4601d92838b9a08fa935c15902e948b645888a0a44b012c0268200a4371ec43f85139a27248aa8ecc1e91169467607886750fa71f4c46d5111806202e4832c01300d5242606680f2920f00d411c49058efa155495a4847908e22b2481c12d0d3e0c4a480c00d002a053247fc7390b821cea3a5c0370e950b0e20582c290df00dc43741b3841206ca43dc02110f516163c1858491f3101c955419b8af2066a47bc571252123c638790648bb7100c2ed48e9a50649aa471c3fd2459237e14d922491af18a490d48ab8056467244fc5c923b110661fe8418855f100c157488b842244ba1b2c40106c90ac620182b090c30ff4888441587fa1052209c3fd0825149e2b88526891b15d424647e390c21f8a42fc86110bd211e4308846906f218441b482790c2) (q (ReplayFast.packedGroup 6 0xa2c62d544b880e1024a21c12106295106080943d8066119403653f382b24ee49f6d19502e94d3e0d0856ca3a714a42644c81a7e6270a61ec02f28b608b260dc02908464dcca034acd801a00540a542ed881210149f642e185da0b8418b9455159a306c5fb83291875306e18b94550812101460d8be1063e4fb45f14c1b862e515466c840908160ca460d8c36959b2f9c1948c3285c33364205840505c231d46458be70bae4f945a8804508a6008411688010ff61efc8b18067269e17fa170c2ed19b230f4347945105c22fac5668455289650f2566ccd9194a2b3464094410c4a511c61242e1a8a2474c5fc82e12885516e3fd916327f5474ea28844f0bae1a3c20384090816474c9f28b45008a008c12a8257002616bc1438bdf0c4a0bcc3f88bed289f21d4a278484a8a333646508bf719e64f945b1845128a22e74a2591e6987b30f4a2c8c3a987b30f4a2cc4070812102ca2c8254a3a700bc22791cda3a608b2176c4070812102c1768cf7187a4734a2cc015062a515e2d88256a39b10242058254987b3364204840b186630dc5f08c1b987a0954a2b85af005e101c2058013009e0a1c5a58c1b289a4732a2bc4090816095aa2ac4070812102c17ac30f061a16c400a825c85db3364203840908160bd46458ca117ee33cc9f28b6308a251445ce921110c621b440191e705da095412b80130b5e174414387f50c4a30a2a28ccd919421144022802f0812102ca288cb704ae101c20585af0ba20bcc614945381120a1aa28ccd919421144022802f288e30a41478cd919421024205825728a221dc401822f064231b2a28c5af0ba247f4a27c48b085d2cf603d80a6912f162c25f42f5912e0bd459e93e516a12cf659e9443a7ca2d9a59ecacd167951069f28b56967b00bc66c93e5167a2d548ba844f2513218c2114c81959a32043fb8871167b3364204840b04aa095c9f2803f002616bc5aa8b57090a113c2459164959b00bc640846d0c462cf456682ed0fe6200c1154c8199b2102420585d10bae09740278b54967b1db420387750812102c1448b3d0b5e18d4944825c959b00bc66c822f100221ac211844f27ca2d52176c40708120bb41758acc967b101c2058289051e0a049f28b4885eb225c9f28b4485e7189420384090106108c43187f50f460bd41798acc912f336444b8c7517d600bc22a842310da200c463832118bd225e1fd8c8117ce2cf45fc9441112e2fb2a20c0230bae114c02286230846218ca208864912f008c59e85d708a601141fd944717be1894a2188c10fe217fc30086950d261a443c0866d116a225c211886322ea4f34218544388a6510aa26c45328972004a21c86b242132062eb8453008a33643b6877503fe0fec0fb802105c22cfc647944b28861fe440087fb184245d43df9163288e10c403385ff093e31e427380e70cd6188c64087f509761a2434a858b18fa150c264544b918e51261908c5a85c30b84229921085c300842eb8453008a102c202886d10ca1f04401916300ce08ac2ff80e7051219ac1705447880e102ca22c633012a0a1aa21c5d7008a1894147822b0ff21feca20d1750fea458c8b284310d2a1a4c34885ff0c02193c9e68781112e22d2a1fc5a904ad50f60108329118d4dde9bb8600a8774cac2ff54398c4a1fd2a1bc409080a23a2a1ac62908e950ce2d78484a65b16fc99688c6a83715d406881e8a81f21c43d353e78916039c33584b8a6a71ec44004cd98812102c2f7805b04b9305e6278ce30dba3362609c409081645e2608c6130ded301e2d7801304b9295652a8c06981f01b45d4c0130175295652a8c1109be305a5a3d353036929565a38c13281e2ea452a93e7181e118c2c5941b0a3e1bd41a7542f8dae147a606c07d100230163e380aa968f2d1c6064bdd892246225a3cc0f180a29545ee93e7062e16fc603802f045e20044358b470845302e2eb842a968f503c5d4844f08aa302c5a393ef0b6250baa07d40f182d50c629491f4a85f11342278c0b285b13c40288448a857020c3148476a85301f405554278b161462a12c4f12847162c28b4c158ffe22e43594c05982a3012a10c4070812507e096869f062950762c5851ea837101c2048121062a1a7c606cc0d182e13646035419a3be1902a0bd403014d5056000800304d644fc17e4c1594aa2f7414c8c14a82714a42b5540d881610149fa482791a219da3adc8270eb52956a068a54a823101c205940097ff0a0413f8b778b56003c11e4a5597fe2ddc602941303e207dc52a8ba90396300e0d5895294ab305c5ff8b772826504460187650ee200eca0a8c130df21b7452a541597fe20aaa09c29d18292956204840514d20e2452a5411a7ce0d2c60b8ba9281f1394603540d97fe102c2028c01820e0b6a5ffd3e70466475c5ff8ba916ee07c40fb8c05039606ac6008c05182a1db43b28405182e1d0c397898a980330143b684070eca25641e8874312d12ffe9f3876d080e1d941a48c171802301414f8c150e862ffca05c72f075627caa04c3cf1555501e03d80aaa80b0eac3129244a8071f143fe497b8392444a4bac97712ea0f444bd5401811209fa9ffc4530bae4ff60228430a7f7113c2eb9248a7df13c492d53eb89e2117c9f4c5e308914f9e20493eb27d230049f389c2a7d34fbc5ee8409080a4fa49f5840913854fbe6038c1727de) (ReplayFast.packedGroup 6 0x452c3d354738b164432a38c367062151be3b3875f0e854eee36a93baa8cb004c2425461805e08ba8a9c07d0c46454c23a5355804e008468452f384ea06641e14b6f82360c8417e8b6f045d467e00b80c09897452c3fd4bb58a5249a25d3c01701792dbe41487f88f6b4bcc3ee88548e57081c9aa435f820e02fa0d3c1a718b6099e5da84e518e1069e0d38b8904ce2dba1a6c2e1080e102c12382450fe61e8c3108077050d099e2728ba2834f2dcc3e68ba7034e1f346198321080e51945f78c20834f2ee40158c3306422cfc1a68c8f0b8a0a6411687f90ffe1ff48b6882923be312c426838302220b841fd83ab0c4a069c17e82f704ce09ac39587250d220d7c15682ab00fe22d40f482030f69312ea328c20834f044417083fb07561894133826b05fa0fd41fb82f70c820ab4155807f0d221a4c3c481a706be47625d3c353174d2f8600482fc8f6b0eac42683f3041a1dfc20c885d10aa07a4458811700fe1c1c3da4bdf88c6186a5d3cba728c12f663128646974f0c845d38bd909ca172c0178407080a2f8467d82990c4608bc3fe91df17be191c5218bf387a229125f0cc2d288e32ea5efc2a118592f662e5802f17565044625828917a6188411787fd23be489c5ec4ba78642101c5f748ef90be23ba5b9c7cd17ca2f845b9832517f52dce2038be50f9a2f845f38b73174e51945ef8bef875627125d3d46f174e2fec01b84d909be2fbc5f98123233d51be0978352a8db0bf441987f2a88320a4424484f90ea213aa06c78508312b3e1f48a5e92fb101c204840515962b3c1f4897c92e7101c204840515322a6c1e78972a7f311940394bc38f6e21b23e6c7cd17862fec3e6942117862f9c26c8bee99a3124425c4bc399a22e4ca108bc319db513c63e4bc389ca13645e14cd1972650846498bd909b63342664c2a32821305e1a293f89727101c204834927151f363e685cb0b8a323a3e6c7cd182e33b45c99441281a508426d8cc8a8d718943215469802602f2a29c5b10b5a186a607c031181d5146008801701755106a068bd09727305ca10810717262dbc26e8ba299db305c5dc942118fa13746494c858c4a191c1ee9238982f50840908c17171231f401b8c9309aa467c6424ccd848e098c3fa4cc3871226ea655c6250c81305ea108cab0242508460b4c4b880e102ca294c17806e305c01b84d909be467c6614c1799a2134c8cf8cec977f136462547cda8420b9c170840708121764a28802f177e512c9c58689062e0d1c46387f910021ffc3fd91410fea21ac45c91631956305c666804308aa09343e6824a982f305c2114ccd96b213645b54cab972613645d14c17889e17cc6558ccd0dba305ca208c46999b0b842ec85fd0d66136431b8ccc995732ac671944180a251025dfd45128422efc5e184d917b12efea2884e5177d519e028806ca8cb0a84a084bbf89b62efaa31c011002e516e08380baa8a3101c2049451062e4e2c649833f1771514617085d9080e10242059451061a4e2c187801717721a242d9802b050e231c61087f90fea51663128c8ea8a32e24a2c822905125044a28545985c217643fd9163171251642fe866b020e50faa2ccc93284231f436e8c43068e513e26e8bb8a87f102c20282e28f9b1fec8b188010f7e019c30080cb0416055c1c686bb01e20d8c41d87cca82b0a6c11553e5889e108a955c22924af46f43214cd980ce495c2ff4c8b8c4a188c6149447196d31d61d59414971f2deca238b8e98ab175c2ff4c4996a2114c63a4c31a80a20643e3940694ab0eac61042e194aa304c1704bcb8b660a1a5dfd42119a10bce03d807d1842511c63c42e194aa0b84a1f8c8b05e6516c9f28cd90812102c12a8257254e516401f8013002a16bc2d885d117962d445a58b55177e2daa5e5c4070816102412b85af04aa004c14392a7062e17442d4803f28b250fc645828905e6516c66c8bcb18ea310c6198c2108a6485c5dc8c9318b6044434783ab25560bf463c944f10612f2e205840904ae16bc12a80130ba216c400a803f254e50fc645828905e6516c9f28cd916aa30c46248bbf1796169434a84070816102412b85af04aa004c14385d10b62005401f8cd917b232ac6168c7119a20eac62a88771036491491c8ba3197613848fa852919d9315621884e709991fc643a87f09797101c205840904ae16bc12a8013050e17442d8801517b230b463884e109b60eac6768cd12556133c2948cba977f0a24624840708160a1c34784e509be13645da8bcb1786133c2948bbf17560eac9554c49880e102c14383170696311c60e8c5918821a3c1d592ab18921214243848b22ca21dc41982fd0236137c625852918a94aae31492ab247130c6205840904ae16a4a2c943f1862485ca30cbaf09ca30faa2fc86522c60e34924545da36e108aa1fc3830eca10243b884050df223a2674c38d0726293a645c4090816322a5aac44f08aa2d52650ccfb09be33a2645d43f0812102c12a8c07801a08f2179ccf328b6322c6038c2919b232849f28b6308a2011401184090816095412b9459002616bc2e88c3b05e632dc242848b085e45d49444c07853e101c204840b0502301c13f545ba8b6322c2e18cf2a8b716e42de8c8e85c30b84a2d85bf0b7a2f9aa2dcc8b0b962fda170c2e114a9225622a92489113222444a545586aa512c1a754519842)))) (q (q (ReplayFast.packedGroup 6 0x1602af3c55b0a8549060f1848e9b4349046d04f5588aa114c7aa55e5a302059aaf1c7750ee61dbc1c095e187760802aefc6bb071a1b923efc7df02e957760948200a32b46540bc55db871e0e2452055d98e661cbc83747238e4622c2aebc5dd086557560ce8195099d574e3c18179232a1b82ae8c8bb228252a2ae7c16506fd573600a806cab971aac37350e59b86435422890e4a39700bc8e55419a8321ff2a54c5dd2951472e8e59556ab93009cae48b3c8153009c05495c9a80608aaae3c6f50b9d57166dc90cb08a2437a0ebc6f50c3906ee8d38476837306e40ea81ba82f71da43b0874282ef05ec0eb8176ab8707740da45878efa161aae0cf811a8a11547af55bfa0e235ec22a904ea613083498455bd92060e02addc9c92b7304dc4ae55b78c7a2bfaadac63d162956ce02d8258ab6318f450f51978d76465c9a44da78bb252048b785fe9b4336dc6d08d948f57369c6e2844f1b39062e0c587aaab5f016427c8448ab5b3b94a9d8f18ab57145c267850aab531de435686e0ab4f003c0098070ab4b1aec0ab91d8ab47013c0268380ab431e0cacfc20f0b1156761c789a09e833cfc7a08d38ab370e444cd48bd901a21d445e4f699a8e11447b455999a823d642288f629e8311447a05591841a5642943c209250d565e21384eeab2b26741c689b0ab27114c22a90b2a5374a6c8f68860ab231e2c96e8860ab1f1b74883558d88ca162c25e558b802e02e2ac4d4811d091f9610187e4a50f4a1c2c440ad8d761b92054c0ad000202a23d6c0230f59561e23380728f5b019c3d69210ab0b06441e354dba9b61b92338c6710dca560e47388d294bf560c1f183cb14bd560e52c83d714d556064d983d1133d55fe04480bcaafb29fc52e957b87a2298aabcc3d714b91eee0118455008652043dd8066aaef085c0e55575892647f2ab9ca0307b627a2ab8c2a9290155be0288446aadb1a3c08882fca95752ac2114bc3aaaa2f0ca40556b94060fc44ad5569868a0f1aab3c3ab133d5596088880eaac72394370556184b2557e0098282aabb024414155298b5a16a41b3947b002a0c52955c5c525552dbe34a8b6e98630a74618530f84164c3a8f1c5c323c552be3bc94aea89b170ca264c3d8b7a30f29a4c20b26914e0e2ab93828b0f0f5c2c3521d88164872a0dc2132a51505601394148dfb101c37e518b8b86462aa02c40328353126149940496ab2d54624530387e24c0a2c2c56f0b09555e2e59556aaa70a54aa95535869654d2aadc02129d54d560179354a7af0f749eb536184364d828c1c2a1230521863c58860aab300d441551318af244c2aabc02f084555562de94ecaaa701ec8b355518a52121aa49c07d29261e8aaa7c54925355536019814aa4ab01442309254aa9700bc11653898daa4e22a4cc5e529310d8e35d8362aa9309bca58538da56a4e342474105802e004408281c70175551e0c98540aa8b016422255438c561222aa0c5e7088d54fe3ba876f0af6058c284953d80aa080206ac21701aa0802a9dc4df09ca3c42a9cc5d9049554de1a381ccaa6b485c2e682ecaa671a64189457d8afa03641005531841a05d2a97c5ef01850d061748340aa5b18cc04a855f090d54ae32f85b4aa53032c9ce922aaa4f0334327848eaa4b08843cf859aaa47024c2988486aa430224142551f8ec21da43a0551d8f1a1bdaa8dc21923f5546610481b4836f08240db5517821e13429dcd3b9111e2392a8ac8751001544e085926eaa2350ec116550f809e00c4402550d86ce0c4400a947aaa17219c8ef863eaa130d1c8b947bba2821eeaa83c3470242541601b814aaa0702241415139842644e2a1cc5b9287154060908349062616b411f54ff871e05d49648414a9fb041c03a54fb82361a54a36536ba6d649228d5c5bf235553e604c82a6a9ef010c43d54f582360bf295fc205257d53ce0d08564a9e3042ca77c03324ca052aa76c455242153360d094cca8bf1154a2f54eb8b7e08aaa74c2150f1610648f6929aa6e74dcc21144c58f4613143fa54e788ca4b0a446c88d0919538e23294e2a9cb03349cc54e38066013c03854e182420c4aa6fc7870b0653769638674a8c3172ca3054db91ce22caa6cc0490bba10ba943d2870dc9535e0d08148a9ab0564107877d29a74ac495a54d18b560a12a67c5b309a153363908566a99715dc2bc8562a993034499954c7a97e4ad2a62c2a522b146fe3c591bf274b034432a93a4a9871e24327821125a34b4420c54c18f0e48aca5fd2c70ced52f63e287aaa5a34b4442d54bb809e00cc40854b98af615e4a5b523f824248faa5bc123099552d63be873ea9671e442b093d0a9631c740ce83c8a5df016c97754af8ade15443558585250e1b82a56c7950dfd1bf63c786fca9574dac2ff54a98092092aa53c6f50c3552961468d58a9470bf489f947ca9430a0ca4fc5af04b152763198486a9374cac115549985660962a4bc2991c6552562c584b4a927018405154838aca15b438894830e854f9e311947f27ce523aa48c48b28fd523e03e80a680f3046403c87a2a91b158c0c9856ca917158c2b6948983261512a43c6870eee521628f86c90a2d520e3c6851ea7cf4f9c32154818bb2010c125547f80fa188c23a51c98bae114c8e4547d8c4a0a54922547b86ce096aa3cc7130e8551de2ec9396a8eb175c22986008f4f) (q (ReplayFast.packedGroup 6 0x570ab7ac9a1072626c27c6cd7b1f1a413c3dd9070ade33d14712828d1f813c8e14a829d1e45340eb788d02a5f34be479482951bd15bce4fb94e914315bc614a829b1a695bbe7f68e57051a3ddab76c5e7092e19a2b07c20f2c1d5bae33a92e6a1cf341422a8e1a9a17342c2278d1291b7115422890e68ceb236c33a5435810650d26d9c4df09a636cab74c3a502ca1462b73c21d0841486e024921aadbb5b741d256e5943a0e4c4fb4ebd9d6e3b1c26c8ebcadc75184b70d3112aad5ace1aa96b3069d5b7e1aa96dd86ce0d4ab6dc5c30b7a3e02b6cc5bf0b8a172c86a56d78bd20962996c5d92659418eb6b84e509b6418ab6bd05109ba411a694d6d71a4634a426c8d32adaf5b5c27284db1b655b5e6ce84dd1b255b5626d8f70ada700dc8b0519f8022467ab68cf571cda13747b056c1879e5b02a63c787298d340e681828f1a015b3e1468ff4a94b3454a528d44ad9b010c11652f9851e4be23dec5b90b864322116c0210f7a08b2b65cf5f1fba0a2c84156c985164272b53d0cb220e136487952e985364ba234fc69f2d4d4cfe312829500f64cfc05356c78b86484ab62c3ab29f526064c0898914c20f6456f56c38f0e52fa0dbc209036d296e4509203299126064c083e5079e296a4c0c96d079a2602b60c1830e555afe09c820327db0e349f652cb8f0e083c96556bd841a0e4cb5a56bb9c5e0a6c7a74fcd9c623f341468f508dc71e143718418ad734ed426556b7abda17eca5f55198bf619da780cf0109b23b8a2a5c1850a965462b5ac7890831472e2e591ca8ceb1e2433a52c7abd24b1c33952dda5ba4acab59c121028d39162288e44ad631e1c96555c9851a5722b0ec26f27511cee38481832c3a1cea423d393108e4c7ab47d4890ac54eb6315849309011dce3ba87730c5a0a1cb47808d040107761b181dd076d4ae63558551257123be35693ad0dc723bc37156af8092093233cc5570cf15ab621a850a93170f541eb898aa5e315749784a95819a032c54a483d904620f2b55c031017551cea399106ad5308542c456a7825a133ab52cd7d08a24142b3ad6750a1559a617f9669078d575e02495d680db00c4036538d8efa4e32b51c44100b95a8622890e0887310e402e4ba9801a2ea2b4fc07b0c4a486ab4ec3d713015a6e18186a0a9eb1a3ca7a56998282072ab13c7690ede589ab4bc44f18a906de0c181b6ad2b414c833844f20915a4e17f92f2ad2309d404b44158f121052b47c0912d0d574e10795d2ad1b179c2254b038f061e14581568b808a21eab44d09b20fa11546c356878c5a0a1ab42c5e708855a0e10f859aacfb16a4b3e5681864640127fdd0431d6a0cac7fd4ad782b2055c56b498787960f841f189869f4717647d1567f80260a1ab3ec5ab0cd12bb60c2818315d959ee2e187acacdb1dd43b487730ec259b2b3cc62b0909438e8718451219d59de0438085040159d602a8446a4831ae4213924109dd59ce3168282ace30244100566fa58e57a2b36d25d04b959ae17f92592cd307cc1be56678c5647f2b32c00d00260302b31c4551a1d598601b915f0181595e1c69656acbf0e4c4715651aca21f52b2ec013088d596e0c281e8a4971ab43c1924aab07560c37156598c5a0a02b2bc779040604e4a69c6ab27d901d601c8074860f0c1cac252518416019422b4887a4a2267a43cc77d29a513ae429885c88af109c0ac9305110e1f5c43c889302e6115c26d84eaacab177c30c5653898e1a8294dc551253559460c287dcac9f12b428d564d8b6216cc33455c38406570c20a48e3827208341f4855711c6570e42c885d0fae1fa4ae153ed82ae1aec9f6564b871e275ab24c18328095106a2083f6ac8f0df41bd816104b155761e2955d078d1ce62ab8738ac8b1164285564382ae1492b20c50f2711534e107813d0aa2534ab1fc20f295d02b60568174ac7b064417f83c6ab87570c0ba524ba4964ad245bc89b116d58ee2ef8616aa57198ca9556398ef21aac3705637a55e05cab1ac1652c6a4eea775cee11dd6114469556358d3e0e02b19c037028d201e40382fcac630704060562f86060df2958c33d1ef11c2e1958f388a4b083c09c92b12509062638581890a493d967b284511eb91d3e2fd89ae8dcf44d428446e38dce1d3c371562d8326133ab15c0e504014a1e3c19286a497229445188e7119e1b843a9924a836f06dc2c155f78a1257dc281562996661abc56156278a8a07cc2855625827a272ab11c13d2c43083c0ab960eac3f060c8ff9518a63703440ad931a8e731ce4b0ec7eb0369586e35889d6a637109c361931aa5370f8c94d561987260e4452256178b161bda0dcc139037158562af92f0a97b52f405553eda7da1b82b09c0172c230054072560fa562160ab06c165070152d609b83ef2726155445288a30fae47fc0b981dd2a314d969b294b4ac17056c27655fd8ec21dbcafe496b827204f44b556098ec21dbcb03c39b0df148061cc86f89467083c105892291db1e0c51941b7a40206da45ec8bd295102b63ed88ed015958166a183291acd580e3be85512569580617f8352a6374c6c24755ff842e15f2afec5130ded57ee2aa83e9253546560ab838d232a02b2afcc50d271119c63c08670abef057c26755f59dc23bac2278f0aabe70bfc92c55f182ae0d8aaf7c6b909dd57b63c38588abd7055c0ba55e98f0e) (ReplayFast.packedGroup 6 0x5efc619840b080a54d45dc811127e20c5c649868f13760b6c08397bf186654d45dc811127e20c5c649868f1376316c3b687651712323c3a1872f053a29fa4ddd7bf18660a7c15297c5191e3084a518b8893735f1c4dc8c17186526e6203840b1372102c20297c513762664be4c3cd18b55f1e17084090816310cbdf8c3306b226dabe2c29f14ab295462d57c3804a06ac05557c18b8a495ca0a57bf880e1024a0f8b9318fa513ea278c92a97317642ff531b880e10241a3830ca1e71a3c6494cf19e1a432c26d90f285f7195498d40078bb20d6430088bb228220a4126800705f5331e01d882a991301ec3d14bcf991233c427284d9198e2f3a9bad3752421331ea5c8cc6a6cb1df49b250dba1c2136486d5027a04e3acc26c8ea8a04f139426d9026af7b0b3c25c57bb8b7e556c995947483bb0e1c17486bb0e12077447295a8af7308640e641dd907220fc0ee5359ab66038c91151edae8e47b4b5a48f78a92553c9ac88f6af6f064c10d855d03995ed60328172a687032c9a15651aca205d2bd9c40b0cca1ddabd8c217016a073abd7c5e308855eb61cc951aaf570e0c91857a9872a48c2bd2c19d260249dcbd257a7833a5e9638e83c6af4706fc0a34cd79906136426f8cc10a52335a8cbc38d232d5e8640f8776af3f00cc8b0579d83f6142a980c19d26015e6e38a87190b695e662788bbcaf2f200ca0a515f801e457abcac4f10a5255442d984c8af270accad95791859256cabc7c03b04795e3601c80b888e715d42b88472af17137c66b578980525dac8dc8422a85b1184a165787869245cabc2c5750ae2020c3148478af071e54bc0c6c90ded5066312941911555dfe8ba8c0b19395df600a8146aef748a462e577985520b7abbbc299244d457614e915caeeb13c4264447390e645d443f886308e60004211576b8aea15c4bb546a78d4e1fd2bb9c1a122c101c601a8070aee30054266576f8aea15c43118470981715d42b98c0aaedb174430c576b80fa11cabb4d17527fd5d9e401955a830f45b403f826b030e1e8abb2c62308ed5d8e00e8066a72f1764431945f22824e5abb0c72f0b82190299bc0d1266d5d7e20486cb0eed527604a949ca447016c911460d8c1a181c2da575d8d921be25d3c011174d445e88b825c9ecb3f447ed84531aa13d560f180ec9a7f34fc7aa8f64aeb7019448a52238bde111a689cd431b56344c6ab85c9004e235c911822e9a7f350c69e844f1a7d4df634c830ea63f060c9be931eac371aacb0d46978d361a5c3bb4f5789aa3d5a7b7c4d91edd5d662f2825aaeaf47d438d863307914b060a0814301b523f63be85510d621c2447e4c5381a24b02627cc53189e0802420c78b1081468609c8175234213b2baac7891081222e36386c50b691f4e3c4888b0fa647daba9c41903c621643eb9394a69308441c4936326915d463cc839b2a354b8e10892e2ae9f417483584d920915d36365850f02ca573c2838381072e240aba5c61329594b8e97180f28dc3056435c8785083221643eb889311ce54c49e684dd0dc157be0ac95eea72b082c9ca52c9a5925ad2ba1c60b2e855d263b385112a39581e3c99606ae8f1e1c9e7574588f6127aba1c61101851d063c68740ae831174a3346df8f024f3c45288a711ce235436f87570ced5cfe1c992b2ae7b13f402c8448ae771b24284573988865a14b9bc5eb0eed5cce3579732ad434334b508dbaad4b5a9482c50fb89a6137c87d57358e5a26cab99c9d70d6228dab98c5fb13a95cbe92682c4ab0717ecac193a4a6434c841c0572d80aa1112b95c65127495466108912a903b1944158881d274b1e04a8c53378caa4cdc9d282b08eb715d420186550eb60ac2920c64f0f0217ec33b88d311b2224c9205729a5c603c2920c85324815bbeb7790d6ae4f193cb754f2d9e5a0a4c7a74bf383ea0732521ca4317e62932b92c1ef03ea02d4abb96990286034a307c62f09011826304860f01855ade3c096b6ab7b05949c4919b2b6656f2b91c3a723815c863c28841842a4b7240fc60d0c0e030a0eac81f2406210442a83b903aa4b9a9d2c85310494b6e9d292daa6a74d4c113571f87a22562b8ed48d2aee15b2b8dc95b14060f744f4526184ea4982b6dc5cb2db55b4e0e496d296071e045815719869248faaf3c7112bcd5c5e3868fa4ac5f1b3cb1755f1871a57c2b1ac6d52c694c1632a9304918f008446354158b8a5052183c717060d58563889614ab9f1b54ae755b38bde56caabac62b2ae9524e00e9492911b15d44464bdf8dea2f7a642c29319094d162059344ae2b199c32d82dcad875b0caf657138c420a12aa0c4972a815c4614d8f20ac6f083cb1b4fcd9bfe3f32b87d70f05360a54792570f9c020a3c6f256cf92be27b41e789f69bff377c6ff4f239f025b3c7304ddf853a0a4c14c8dde9bff3c8c6f1828f1bfd3c8e14d8f228cd3177c334570d886a4e22b85d2690abe4582b84c1792592104ab83c0930a6e067a8e6c5cb005e473271cc4dd1c715bbe87d84db1e315b564af89ed07b22692737ce6f2daa39ca737c4d909ca39ba97cd2f92ddd57a66d08a04a9bb1e1ca6e95e88bd317a412b5705835630c2b81cda12e0327d41c98a0e8ceb19d4b5a528f85fe4a3ab7fc5df2dfb173430c4fbb8c4618947dd56fb94c253a453756f993ea53a450556f793ee0e244f055c38272))) (q (ReplayFast.packedGroup 6 0x393e72784d91cb14d4e141827f267318c41e3532f8bd61b2422552eb8d92141a8d8d1b125cb44142728f0aa3630d2c833514f805a108a879c02921b716f42ec94aaa15f02c48af50638546540a5f0c3ab17c209aa444c78d0e861d9ca8e44eda332555a246c6b902b2193c066848d111213b2003c68f063e001a75ec9a31c1701944894ced8daa5832674c45526d65552671c5290d3d210e1eb82e92362210c9c24ccda76a14a4b5c91bb09ea16cc66642ad855a4a7266ec29f22b133562e69216999b548c1004cc98c5e14bc2434cbf8922488a658c697099d023e04784950905326e2c5901698cb14bc3074c4f8d0a187261cc32906760cfc7504c27984e0c9c19c900e984f3b641908eb297e30c5cb994bc7a14a139483f4b97819a081c1fe85752d6a530c42e965b10b6235442e88530fa21e2410893c50c9e03342dc848d01e2188c050809b0c8e4544bb24b5d8aa653a233ac3890ce92a461498647229e48e24bfc78d0cf65e82123c24700f125d64ba8987131625fa4bec10f099d091e66e824719c525ee22a87ac848f31944bd8bf1005e136465f94211872333434785c305c21db4203876508161cbc14c87b90e861fe43fe882923be462c6589447184e18941d582f90fea091c548497b89b232fca108c3909ca2f1c09184df19aa0b840fe876d03fe1d940f881f70e8631945ae8b97199225ec0e48c2706960eac627835912f92d7626c8cbf18ca1cbca108c390b860a745ae8cb1288e309c5ec914f18912d7626c8cbf18ca0a74014872f284230e434785c305c2188c03e918b22a623cc8f188cb091617442ee844d0f8e326cab780a700ca2d72666c32518c9324e2d984ce8af715ec99c4c8f8d320c5263ec2b904b11406280844a81eb0acca4f918281df03bc0ec80f48fc710040ab87e298f33dcc2718f7898b707cc1e3472b8efe06142a7872a957b033455e4c438d9e0dfc1c08303074d30ce22c849e98431e6410e91fa982f095c12a85af2abd30161f692e497cf1e64a8d4bb9a1560a547e741dd87ae07725c4c7992f591d460ec875111a12d4613f808d2ce12cfe98580f295d30e54ae742f98d1e0eac17c4acb8732295636586fe949f19443c394bf2e8d28f63c3932f2e8d28ee29584c89473418c75e49bb943e1aac50e49b993961e9e1c88a1c8e53586cb1446e18d3e4eea348c347074d189e1c9964a82ef05dc2cfc20d26c5104673086dd1cc9103e10686e087f75794100438b8ece142a1aecdef0516382a1adc29d1bc10d36ac083e7079a2ba218cc69f069d0bde2e185bd0b8e443a179ca1d0bf6286a051c027045e500c05142f18b5e16ac30b42efa1b642ba156d19b22590aae9c495b32b9d0996205879b0cba1dda122c40902ba5774113c6cb06f907569a581ca83535c3c7ee8f5f051a3902089c7a7049501e662d81d5062e044c17b8be7080e102c03c8c21288a0a8463c8c8f1712188c2e292eb0e5e324a03cc11304be0bdc03c83ab186653e43e6407983aa101c20482ef1866507c63e8079068e513a03cc409080e0bbc619941f18fa0bdc5f387cd004e0bcc0ea831702260a241708b3f07f6310c11387f910021ffc8b687c7109a099413582ad0556189c178824506ba0d6c03c8c93063206a40f488b508221ca41fa431987ee028c1f9872904224762178c4070812276a177c2f102260a2417b8be70816101417788c50632009c0108b8916a203fc64782e319261894335976086330bdc5f3889f19250bbe0ea831702260a2417b8be710520bbc2cf85a5045e000c17e42f18ff25164177c82922da075418b8113051209ac00490f305f9075617b8be7080e07541778c5b06422712177c1d505ee2f9c1788b89004e512417742f182260a8452a42ef83aa044c14482f717ce101c2058c5b07563084a2282a118f2323c5c486230b8a479c17992eb10020f7460241d5880e10246198c93283e4e2c676411385ee2f9c204840f0632075417882f3004e0e2c5dc82ef1866324c19f811314810bbe1708409064e0d341778a4087170bdc5f382f1004e0bcc18c81d5081e0b842038409271630cc1a682ef28922902177c2ef05d209149a9434d8812102c51c82e914750bc62078b890f9a504452a8c3283ab103c1c58c3303aa2e24a088a5483ab0c5c17b8be703aa479c64741d585e6101420482f1149e102c51d8317081e0bdc5f384070ff21ff48bb91df069a3084926828118f2323c31085c528fe4bacbb2864329920f4438381d4869b0e2c619840f0756316a178c38b18660c5c62d840f05e20bbc17b8be7080e102c20283ab184250441408c8f171218842e291e7004e4bac3fc880307a20d3451e438b862e103c17b8be705c2101c20584050f9a009c3488bb9068e512c6218c5b0d1216cc64982810b92089c61087f90ffe22e44dc838b199a28f21c5c3d107161aca4dcc3170812101452783d119d21aca348c409062e2674089c409080e507c63e82f717ce0b843e6802705e6044c20582270ff21e8c1228998881f101c4cf831998b60bdc5f38299191d0bdebdf8c3313722cfc170840707f6102420584051376310c1ac8c011712305c14f97c518b6323c6108acb063231242078411055a0aac40b882f05ee0be408b81150d261a448ec4c17880a5efc61982e11376310c1ac84070812276c4ee97c9133930061528c009377) (q (ReplayFast.packedGroup 6 0x2b6a2bbc5770af22862313c62729f22bf22bcc5790a92285a037c03128d201ba593cb27164a15345964b278aa21524593588582b24f7ac02c00d28d159a6150957e900f00342d4844681db082c07646958d864e14b0584ef0d2a201ca545333819a4cca477c39111dd4c5e3be9316ac171b0cb055597872a565cb34837d0eba6012c41d7432a3962061cd96e6a0cb003c832587f80624d9ac3ed5b3271145c68b893feb0bb52c418a415fb0ba057c282587b833a1c74a5883c730de074c98058798f86501ac3bc6c90df561d63c38676a56f032c95b55a98d720e44ad4530b81424c2aa9ec0592a7961ce308860b0b6961c60ce871d27ba49dc1e3586f812a18cc1415847ac7a0bfc8999846b0db1e348fc586b894e12a4172572187265c8239fc6130e7d61a681e903909a640d2799cf5306563ccac33c4af0a3561960708018a573084c95c58638e2661863c68742b0bf02dc0589134a56f084c95b585d8a064e2436683108fe31fc4217585b8bca178c02e8018b0b31c443a157d78ede1d8437c40ed819a0564032875701d94b1610580650c0b4b149d246038bca5f5a2cec6050b3a180ab9bc5e72e6d615e8bd94a8b0ab1574a92585388be1862a60c55529816146088868f28d95c261069708b09f33b41d2584d8c261b2428894ac83f307dc0fc53e187b64f82a8cc6512a31261e206898685f30c9417c51ed842a47b2be9c02f2fa55aa63c596a88a0317ac2804a3b8d3628eac25c035047909962bb8264b0931b14a8e531b82424c6aad2c4012b49115e32a84568e770f7439d54b5841252d233cc2030cf1572e3bc95ca93170f2c4c55699831a5a6221cc0e10871611e3b38380a64756841c693c911490ee61b883a4876f1e449914263876e098c1dc584585c6041c1534c758052501a5b7c69518ea2dba9a3c219268d098e1318360a3bb0aa48ee584399da1462c20c0cd25c560fe10a94deb07b0844b5a583b99da146a689cd131b8960e63428616a7c31dec9f046618cc20b123a6c78525c51cfe60886a50d960e7239ec73f0e9a1cf2bd6c3952a35565e3b3875f2f5a0f1a3abc427110a223c24787572b2d4f260ab87d7107605d4af8812f279160de22885c700460d64b5787b3101960d627892eeb0670f1c1e198318c62540ac17c2b305b960b60e4982b81164bfaa85c5a12a1560a62ec85bf0c01609e3b787610ded609636385f097e707bc5f958238022133ac10c7170e36183290dc5dd2435607e312802323c560761ee8ab6b037151429f87110ad9606628f9388b02f083420952d18f124b42c0ad8151afe114c840581588a2113c6c558138a16145ac08c20d259254c2c07cf4320d20a3c7df580d8f0e4e62c05c78727bd4116229904498231e5460858099ade113c6bc505588a2115482a52df842a0f9c96f58078f1a1be2c02c1ed23f5340e68194a49fc311547f047b587fa06143da58038d960dfab28c57102725942c00c55129d158fe35d963eafff1e3ca3c5093a0fe136484957fd84164fb2b1fc38d2c7d465e3c085fb232d5fee10696b4ab871e141c995c2aa6f1dbc2854e519c7a394426c8e5ea2e345c4a3a4dbd84320644a9b4da39b2e368c2278dbca55f4abc2c24a3d842628f2bfcc79d2a3503b63e580eca52f0f7494b57f78f2e166a395c3e90e555fd61f49292afbb1a54bee57f3896a12fcbf8c0d9093d5fbe3bf92e2afdb109c98257eb84be0a9aa8cc7890ced2d1e5a39518afd31b2c37d57e7840e06140da41f983f21ddabf2c29b1e95393e7278e3aafc70a6c710554b8b96552abf0c6cb06f55f7e1cb9280afbb046c89fc3ab05fa44fc91c51b9a37251fabedc1910785421e843844f21354f2e2e28623279608baa04c33b06723c3a4c3d409130d400e801832920d55f66335848b09795f5e23386189f2300842e292570455316e17f837b06f21d9c62d4df79bee0a747c857d58b864842be9c5cb04555f462e182950c86478490857cf8ece1d7437d57cd8f1a1beab57c5dd2d5d5f2e77f90cd1e1e136c87a57c98ece1d0abe3c0cb2f8b084c078539d84264e7495a4c398a2e52142854c279872309abdfc36f04b54f8631e93e0af5b07ac8fd57a18a265492b99c2190841241605089048e73193cb584653a726161c329413f827e1ac439c570f83e607b40e656db83de0b1288ad0f1218e13648804ff19fe2428c7e4828f1e993fc67f891151ef93fc614582991fe15b669dd8516ad23114c858530ba6a24c2ca64567187a24a4a8bec0e322f954de1e483c30eba54dca8d565b86763ce294fc6cb06f64a7cb23562b831a05040e656298d361322b06c6130a225e0aa04c3e912e9261e4ba89872811579676b8f51067e42aa733ce670676309a733d5e51ce60c9473355e586460cf479d55e18eee14d4658419983325a42aeec55504124aeaac7c5170dfd4e0e50f89cb2706257a4eec38f070a2772ac0c551143d54d6b3b962aa9f30e444e353658d624d92a61cf0f1ce20ca475554bf866a0cb484f491187ca24429b2c55126c9527e1b995e0a8b31d743504c7998f239c2568c1930e3d2ace5688389070a2acaa27cf591eda136c73852eb82be4baa7afc76f0ec21bfa7aed6d92db63d7c2dc8f5ca897563c8814acb8f322b2aa24c3ef15c5500e36486d507454e2e3c9947895a32a7c1c78ad0a6d73c349b1c4e5220d) (ReplayFast.packedGroup 6 0xa241a69572acbb01749a54af7850209fc2d7965c95bf65bc57b83db15bd65be1f383cd15c965b634c8352b2d71a741a7596995ea21045875967921601944ae5965924a0194507596389c6365acb0d9170701657e31a85b4b2bb024414247178e361c5cc39595ba51a4f4acacc9ef0e1228c2cabc5cd23895b1e2e385cb2d8e3e0acaac08b093d46b63b787610df51c2e2038777235a1c2a0fec77103fa1422ca8c76732a1415e8278d7b08a2415aca9c88b0ded654631a9916b29f17c42da590b8026642aca6c00d0179652e34b84cca497083c9255949ae6e628aca3ce550dba3962900c79924016516c598254a22f497488b593992be391609b89ca9a1764e468584551c89650e2d884ccb28336e486584552205601e3658397300d64fe3c6975eaf7f08e411d800d2f7d467e8cf9112908f257c42389ecb27b0e244f3593ba4ba096ac9cce351c7e114c684593786de1dda0afc1d302bd64d62708f00a9873c0427290d28e171c5c2da457b8af61b442da4327a9860c9c3858f78b26716cc142593189ca3962c97c51f325b5d7428b54af887617c29b2c20f26c942b622a8453215a42d426a90b0a573084c95c8753295d64ae01c957ea2e31b748b85929b1fe36e2569cad31a1d594ebcd9652b24f3c5c77384551a61649672186dd1c7d648e26d84e51ca5648634b991fa76a13326eacdd31bba13646ea591db23a13842719050b23b412c272906e9d83137c7604993932e15444c9591b89ca138c8635919ae6e111a692cd251dca34bc2288eee9a4b646422a844f1a49646669184531db53bb67768ee308a234b2c8bc6d30d9e16d2c8ac2850b660c52b1bc62f0eed567eb1b959eb2274dac86559118b565482c87d0fd21b2134c88650d189ca138c868590d9a823dd422a8f58b217005c0b359098d32449a27dc4fb02cd564e37686f30eed418e83185ab2389439606198609c3b35ac81a8451206d386e6828e1b08a238727f0d03b21361b7484f4f65805252aa6d2c079169e11546364d57a1ca564c6cd844f1b49354e7b28d571fc2354a6abc44f08a2355ac77c795302b222c37c5663b02a63bc83b50e79caa598c71d4e23a1ce388a49dc93b07b6250a003c6dd0b76001a3a2c7450ece17c40615907b0c21d9cc035905811260cc13f5903810e02e2304c78f0c121d0abdfc5a904b524462f697be921b2444486590189be42a2c6ed8dd1c5d63fe0b78f0cb1fb361cc7dc16f1da158c60439630b1f3096c9a591330401638e3b3875d0df12626c7c98e3131163e61f383e5131d63de0e381c1040163d637e8c510ac524461f38910b1e7139c28c490d921a0fc44a156ddadba0e9aab5d56b07ca0f9c4b458f1860a0062c77d08908aa3602c76d043067e3ad2995d32b0b3963ae2789094b1d3147c9b458e789aa41eac72cc430749638e1f88af6b1c313e422254ab8b7a52aa66cc0430bb23362c6fc3371ea5637636e8e32b1b759dc05e58d9811602f2c6bc10301ee0802244d79b0911635689a850ab1a7024c10044d1802a1342c68c12502cd633e013948ea82f0a6ca0b41bb8c4606eac66c6210fed632e59e8c890f853f8e1dd82a69c8f0cfc84f4e038d320c426f3cde71c06391c1468fe29c070a3c14d8e02b19319f4b2a44898c5e122229cc53903f1631e1e08284952318945484543af36150ac62c3c1050d608620398210eed3d9e03e94169e570a64793c2971cad0c9ea61833f064e40b26f3cde71ece0a547934deb9e5637ac14a8f7cb187065400c40d581aa5992c60c3cd25c13ccea58869e984f309c7998e6ab17f1d5c413559785fe565a39ec6ab0aae1cf2c5ec0db058962ee14f98b9856661bac5bc491253962d622c9834b167015c0298200b1630b4c1d2513d82de3632437c5bb227901a60268069009621bac57d5cf24ed55961959564b15b005c0a558ab837a0802780cf0131563c1c26f8edeb157134c26a8ee89e033c0478a58a981220802900c6cb2401629e10c92a8ab6b29b4ada8b10aa7b1214241862f0a811bfe36485110dfd15de2bb953ca6cf15dc9b3587f8aee61fab9bc5772e6d25fe2bb897ea6fb15dc9be55358aee54d2af0c5772bc132c62bb8cb0a93f15dca4f43fb8aee0fea8c9c57723252d462bb8b50991f15dc6474ccd8aee3332bd9c5772f6509162bb8244ad7315dcb5c55338aee54cab3bc5772ced1a5e2bb8696ae7315dcb9c51178aee445abafc5772ebd03562bb80d4a46f15dc91b46fd8aee1bf2a43c577290d1a662bb8698a75715dc9d553b58aee4ed29a2c57726894cd62bb9334a44b15dc91242c38aee0b0a437c57710dd23c62bb88f0a4bb15dc92e474b8aee1d2a90fc577243d48862bb9220a35b15dc8d646158aee18528c6c577231946062bb91808eef15dc3bb42018aee0802c52c577037a4632c51c5772a7a111ac50c0090006029abc0c7970a1e5e02c4fc2970145505e8f38027282d62762d885ad0c31626e2ee87f4a9971fec8b18c54979f0acc153476b8b5a185a3b1c2a5246915de3b587630e8615dca658bceb133118c30e58978536472ac4ac72f23c5624e1519234b1230a7c483588fb11608fac46c0170509622e0068258b1130a3c5ec55878216561ac43c38f13e95df62f2861896df0eac5b754cfa99e1222a7cc2b305420b7a4b3c5fb12cd51a6006977c95b74e5caaa45798712))))) (q (q (q (ReplayFast.packedGroup 6 0xf7498f597794f22104531595f874a419401a926f1e566672cadc33906763b1ac9ac0e50401621e74a84e51fdd607686390cd09c63b82423c847143160064e5838513c15c7e899837ca18b656c30d44d789ae64d4862571d8902120cb8dc5af2d0f004c12c566d93fa0e4c517564bb10e2722584c783161158f6c8b837eac33414c6ba80452c314e8e59293a315cd586683490491aea3d0c82985c508a221eaac8ca192b2227daaf9c1290401211e4238a1eaac31e5437c495b93960f8c50f43cf92b65c6c1f483cf13e5256e4b4971f12b5553e18283c2a9871d24c2c8564a893274c51883ef12c5069e0d3996ca51f5a1c009966ca4ff14cc2b450d3b03a2a924c5c98b289142fe32b995e903f207c7d243af81a20eba70ec091050d301e86994c3217e3c02521d3b5196125fe2a885531321221eb8e927e90430f8c4d94109ac32592c53440f9821203e4100457b8af61dda3adca5f14851d1e3c787468e3700ec1a482388a4b095c6038254896729bc4208a608957024c241440f8e160c521f0d8b304b10f0670e872f2d490ebe384875a85b314ac2b142d7a7560a12168c52507820b6416b89a1337a0b444d9878f075e254c1e783e1133e266c94787132be605ec0f581f5327e65dc20743af87820b6416b89a105a226cc25989ad0f1608342928409075e1064b9f83831362641c365897e875f0b5c1e082d1136605ec25989ad0f1e0b644d0820d0a4a102442e88551152480c1d7815913521b543bb87112a9e26aa168c52507820b6416b89a105a22664cde83e307d20f444cd8953133e085c0c8963d05fe1c6c1e19833254a097c95493ab095604bcab08151134e532441087d72a620e0c1a7452589660b5c1e0899d02ae0b644d08389041a26b43c592b310ba21549019801075e14944a943af85ae0f041688999337a12ac4d394c9280a097c1d78886b0030f0416b89ad133a0b644d0838907820b5c16c89a1300226ca52cc3dd14b12b3e1e78aceb38b1c443bb4a8390822a0ace1c141028600624b6ca7307d225b2cdec2d7078212cc4d683c105b20b5ccde59c19a765b8c6bf59bf89ca137483d59bda5c2298a207c9b1072626844d8840f135166ee4d08389133966e6121825724bb0b8492e59b3aa8a66cacdbca4b10822912cdacced2b664eeacd9d5b327a6110a956ca7f14c64ab453c59b18f2a19f43759820b35f14bc2b1587db0fa33b266cc5bb19b1381e14b828b1c0d66b60f98097226566ae1a98fc9a4ee5f2a716cfc91c5a0a347a659a9b216080243cca1113be2724505815710f115e62bc89fcb34f46040a359a59432154c4af56c193fa28bc4f789630f0a5b02cd1ca37140628a41c9840eb34331442b54dc9805a3722368c6d10be152be36894aeb327101c1004f2d9e5a0a64796828f1f9535666a299931ab1667e7db8f3d051e4102ccec37f07020d141d3535d801a004c9ae823cb33700bc86d5999852a3f2accbd8190a3934d6ccb8d35052634eaccbc28f0532353accad1812c653cbe4c4819115bd3cae89983a486bb3f341ae8291052e3cba6f4cde91e5638aac45c23b047216a4c454dfd9bfa0a4c70c599385163632cc8c19d0ac9662613089ecad935b247f64fc19f820a2c820597991d2573c28d59738c620a02b78c2931c01563e6a782951a0d46fe4fb8a19142646fc4df54a58c621dda793d09d1e4e3dda96dcd051a720a6c6bd4def852e38926efc299053638621e0c107078112c64fa92e114150f0696d82d10d0a65cc1e086cb0f2a12cc25884ab0512042c16c867f2ebe377c6f7823b047216a400686f9088e0e0ccc099689bdf0e5cc714ddf9bbe37ba96dd4a5020e4b6aa52c685078265cc3ca84b309620a2416880fb0cfe04349af998929494b6e255825f0d0a65cc1e08795096612c414482d905a2042c07d867f021a5d7c3188281050665dc0098445294a65c496d54a58d960e5cac743c1820e0b6425883c109662bde7cd996887831a1457b810b051212ac25884b332e61e5416880fb05b219fc08694a507826604cc284f90d925bc437e93ab2ad6663a1e0c289078265eaa52c10b32e612c42559689294a355c14e8d0aa94b1e5437b877132f14b6e4e489f51416281c4de83df25b52bde25984b109562bdc16882d91bdd3c8e6ff8f229bdf27d450594a525c20a2c14882931bdd5aa60098254a94b27d45058a07137a296e52d96a895ef12cc57b810b0d0a0b646efc1a9294a377ccc7ca19331b4b844fb4af7b2e61e5425884ab05120b4408580fb0d0a19fc086998d32e20f0657b840731c20f04b9c95932eb963862bb98e104016636144997115ee101ccbcc7950dee5e0ccbc598b8daa0594cc5556197fe456401d8c5b047a16a4ab0598b86fe0d146765989b2ee2ffacc3d0831b1a11548534e09853a0a4c704598588861114603c5a9180d660ecc1829d05223f02cc1d041052a3edacc0cd0b1aa60a546ab597f8aca61642b6597d847608e42d5800f09092dde2408b77090565ee6858d57053a598acbcc7672e7155862d59560b2ef10240b286d504020f043bb597599da488c9c457119a820a6c68756f193da2864c6089f6a94b529422a8f229bc35bc46f082952e2137866f0828f1bf95f8e83497e31e8565ce25982d932dd65c669f8d570536342acb7ca19143a5c844fb557382ca1b5417f8380869b) (q (ReplayFast.packedGroup 6 0x2794d11823904760b346d0800d0b520aac2245a23a4de1eba897c915059e019489789b4b443259cbe786a50be668844e99a230d0a2752d11c547258e18f4c3089d8b4431a940a7926f3439687e3e7912eabfb57f44e447af81fa08ec3d75a1d81fa08ec8e85965ab3665946ba5a1b9aea68668338455209167ee202840b05b5105e42f84168ce718f433959cd820e37a2cb2cebd1362268c168874f0c3a419acafc6512d61653e1c89964b1db36ec19a83371a8246cc69556b5b3f6283a950c799254158362f18618abfb0e144ef559d870a2672a5fc0d7254504a609483c8a5431e54172526fa97e3d2c1988f7898f363b479e496798f248d4950926f23a2259a950d2a118f2189c93780bf2a361e7425f557babe60c4aaa6cc2117ce02fa9c1d59d13354cb634282e4a64352c48fa52a18d4a1a1463c926f017e49f65f382e4a4df041c63c50c99c323cf414d90409f9356c450d4c7998f237a44d24c79847200ec0e887492705259e75e8d748d234a840e842dda586042c34883a529ce0b7416d840b0606241c1a2984b0b56456401a906524ca0b949378f2b01b612b4cc59321050a5e9cc23822312cd1a46a73830305ba241c1a29159072e1a42621c4af095a0b9259bc0ff34191a4601a882b24be612c2d5810b33aa609c16d840b20ca499417280db2f060b1414297a7078e07ac4b342dd8d22042c16e4b03ad6a10645818b3692cf5ae4be5473f8e2e0f1216ec30324de1cfc1d283a732be662c1a5875f0ede4fe493282dc8e7f0c0c01a806b00960134028926f24ca01cc14f93f92e76561cc1382c505c61a1c39f834b05bb652cbe542db85b60b4416e430386061a4620483a502161dc4205807305c611946084303821601cc18182e508ca12b483291d5070637a4cbb4303821601cc4b38fc9095a042c03983a708ba0e9417186912b0e5b7c1a983030b9e310c63c4fc992ce65ba348c3a70216561c2e7869098f3653c1534967821601cc23289670d92561c22e957b073a419437380330a1207cc281960d33aa0b8c9cd941f06a5259e4b38c789f3b04f47684f018706685a63cc10b24ca553403984652b0e57f439f810b05c60a24039845d08ca113493297cb1f9212ec8be99f1064e31e24b3c2890216686493e92671e025f9418b86d7021601cc232844d2b0e259cce68f9d1eb243249968e3ab433042c039846533554efe14b8e60a55b5aec853498d962a2bd41f4898c9e4f4efc5174b05abaa0802570cae107ae2c126f4cf27255a37a2d0bc9f7342b210450c5a1387b64aeaca7c2b5329d5b4657c8ae795ce0f445964e6f9cde5b42a88c5bf0bb25442621d50f05c60b94932906500620a8489980db1886491c162469185c60b941d2927d0d22684c1399916b29f491c1628273322e653ad09d26520ca00cc93e83472266036c990532d804e4cb2bf2c033038a06fc9b3557b8a224e220ccc19900314e8e20994e927462152956c29d2fc937fe52e8a7f2af64ab21aecdff06b9399e733833b0642407a733cf61064a3cd2613ce67184d684680b90bd216e5f747eb4ee39dc638f40d78dd29dc706c40d58ee2b41f0c0c1a9582183e66082d06c0313417419405e59518ede6542d04c9d7071a270ad03c6e10a316816189964d2a65680e2d98e1cabe70494af94f01806206f40e19366980f46040a544d7980e3c0427184d694ab1e5c52a5a01874e0e743cb99ff8d961bdacfec7710eca1be2cfdc391139167e61299824b3ef18ac24059f5938e2aee42089d2955b2aec4208aacb39314e4521599382520494cc9830eae63275cb9889c885e70bcc50255ad8c56121a4f2c38513c9566eacd89b0a63b56b498e99c8b38b00d494186a4ac6f1e4cce2462b8c5658dacf9c62b0c5e564acf8c529099567be10b92a8a93716fca4d42c3af66463c16159ddb27e0e72c9dd75f327557f6afe87970d4a6754baf839caadf00bccee4a01940227fa98ed5ad2a7613848854a618eaa4c724b6c96d14c150ce24894332add585e3cb9616b3db1e34ca959eb899a5f2acf4c55f03a164f6c9e8a02b3cf14b42674bcb87762f2c18a59e58d964f1acf1c9ed13ee0f4450f59e1a382338c9dd59df8b5e16ac30c52e5a5ca43226e4c0291b916776013802b1ba5676e0bd85f124411186028846100e167660c88e1cb3af1cbc99f59d58ece1d7437b59d3a93a5e9ca224a6394fa298cb908a78aba71aec0ab95d2aa571dbc3b486a12a551dae2d8876ab3a3134c87a59cf8b7e02a2ce6d6e309be3de2ce5d07d2dc63d2a965c6512595259e86396e31ee525964b38964a06f40dc81f844f206928062fd8a00b393435c27190ce8e77080c09c85570e75671e919925cb37b466c34f987ca4cb00449324c7998f25b8cc0e515591ae4554a1555a386765b8a348d065006601ac98386912b4560860f681caa4a31e54c104069802601a232ac65524a11ed610387b4a9a71de4a694675841a19d28d0c203234162262e29888ae935d0cba455018076540203ac2a300e964ae151992aa0c70a8c831450180b2140292ec24324b966762f68776a70315cc9c04b47840a2d1ab28c2032ca14dd601193748f6b15c43da54d3871a534a09fc3ef027d5f4631297d08ceb194433a54ff841a53fa8d0c159234160fe327983ea93f1024a4f57c185365f0247ec3d711f956f636a95bca63f) (ReplayFast.packedGroup 6 0x41f426c909084f309e405d4f3f9ffa3cfc194905084ef09dc2da5443869e510c1aa49d593aa6822a7cc1410e9509e604582790c6950ee02d9306990300e494149dd93ba32029b2d0491aea41a471097d11f7d4cb682491cb1e853cf681a91cb1e794a2e00a955e93e327c44d251cf820e3fb24f8c9f10d4a4cb48e7804113e21e5c9b299571056331c2e6938d001e632434282e533be186410f9683111617949458285255266829b2d32d0d0a6734172532da46201028f4d17d2f79473e0209231188545be318871e941f595c50750bfa4ba0f827f6c1c9017d27c602092312dca27c212ed22304b927c67f690bf008248c416d82a91bfa0acc4f84fed820e3fb285fcfed00820b44257861ca05757cc1884fed808248c4172866b0d0a3fb4b72916e9fdb3fb4020923105ca1e6ccfd82db0cba4f442ae8ba719620724be54fed9fda0104815923105ca19ac85f80bf22de23a46f4803b2e3251bc8af971ea2df010491882db1bfa0acc87950bf808248c41728fed20561e4425680bf0e861c3c389916f2dca37f4142800f217e08e28b7c35b06aa189a85fc04124620b6c6fe82b32e7d40ae020923105ca3fb4256956b2d1228127f6c04124624cb27e3ce8d1ba20a5476b4f7784a20b6a78fc7670d8a42fa6fbc3871391312e333917d01c65cba020c04113492b4e7a196e320911c06ce482008bd7038497a404180821a942f5870115a637a2380cfc7008255349b245eba0d21c048f591cf1e850976ae784432a8a17ac1bf404180820974b98916f01ce3c7ca1d91e91e3e09748b780e728761ef46fb8c4b1fda40ac22a8f76a87735d4833906920923e2c02187bd12f545be0208f1f04ba3f1c16f82a92e6227c48b791e9b28247a28b7d16f18963fb422a902aa3d3440c6dc90cb1f5216f47bb516f8f7a312c6fb8fed290220344359211205738ec14e907c9fdb343c14e8d869eef4e5c9084c4b9caa0a7484d49f19aea419c8248bc31f1509760838c4b238a03f478f8fc705ca09748b799412896283a12ecfc705ca312c8e280fd1e3e0104235825d1eee44b4acb916f1b723fb484e944b13e263fc1d58349205545be7e391e89eef3f1c78f8c4b089a0b7c15491c501fa3ddc8818db91f52512c883948122de21ba7bbcfc723d20b9212ec2e5238a16ac2d4803904ba022403a92a52a42546c10c93ab308e447402c913531a1312e6f48f1f020e0104b8d8fc705be0aa41728041062e47a48818db91f523ddc4638c4b290147a605f97331f913c7e78f995723d22b4e663992915a60a74c7e51e99c4247a48344f1f9bd2041c0208f1f2d9255fc01b83549e3f3f1c7bb8f1f225d3d8e333943a9e3f3d646a082df0552187422694f91e3e116c7b194a9101a21acbea4fc79f8e62be34286a4a41f1b242244fc780823f1c907973185023812907cfc70d0a483c02097311c0a5cfe33590f32e7e5f368739941053a5a22b9fd701059e2ffcacb96daa1e735d4833904908aa43cab98cfc71c0a1a14907844d1f8e19ac02090f32dca0b3c5ff95972d6f28741c689e0a1e73e2c8338e2121e641227e3d20f238a03f4b5b96e49c570b4405f4e059c0a38ac7f68291213938ae14e82951f8d38167028e57052638aa907d20f00825c6e140912fa25e5b26b648299051e3f1a897d12f1eed483e9078de8a877038c162520fad6e0b6c32e943b00821a14b8d970111d23684ae7920f058a0224b9885af18b65482b98c2d1329a1122b8dda1b32d12496492839312355b6e4ef838d141d5ade168879d2c33546c05f543b8d0a010418b943b1bd21a1c33f846b05a202fca8d82db11d2573c90782c518b65862907d5cf03f6483c369837eac330b44a90957f0b5e0034b0c5325a64a16d2a1dc44d0cd635d47a18f8b0d0a419c2df88c70bb250ea140c2b3182e0b6cacb82812e3609fab23c29b1a71586623584a30895305e1598c16aabf004c0cf98b2a6f3645c1bd535da9320accaaf528b9bbe1e6461091fb2db60b7a864d64722f13c8614982991e4141c62de85c320e13f06011802d1a3d3896c57941e84bb4a2cc1782b32b2e4d7412e4dfdb30637f47124f45ac66457c08f811d31ae4de26f7cfc11e890d6e1ad90c91bde3d12adbd5b715f55676af98314a9ff03dc0819180a71b5f343c697c89bbf0b9416d80fb05890d6e8648ddf06b54d9608382e4a5bf041c1ae4041934a01044dc9a1ca56b03349c6526fa53a11aa8f6d4e11e6127969f98a1493ab0e444f2404180821a923d7c63d07da4d92020c7af0c2601048f6926f13a65f3c8d689d51902271cc9f92df13b12756be787990e8627544ec863d32522f9c0a4526fa3da053c93751ed8082053c8e850038112259e15b96728083266c4b389ad0f5e184c4d7814f089a35d47a1824713365f3c8d6906b20060cfc75f8121008226843cc975f1c05010619f85c906761e1c8f694ff008221ea897cf2905263d2a6dbd8b325e9217e31982c48f5f1ebccb287af1336217c4b3d3832b3a1e64bf4485f934635d407e8ebd00ca08ec1688d751346686407e86190bc658623d7c9670a8e68843d789d713a627243c1820f256a229c45687cf10be5cfc4e38db705a244ba6dbc9d3041e27244eb861d13aa5cc46db96b700ca194448a82cd13691ebed1087af31da688c168994eb447688430e87af31da5ad43138391329e))) (q (ReplayFast.packedGroup 6 0x309a85ed9d109be42f2ce8d9d121992afe55f854915812bbe16282e295c32b841f183cb15dd1a6e84f84df20f90f16a58869f078a0f0c34d95d4978f2f1c7695a1d93f2083c39c5a1b93c628b44fe8157302168660c9853eb087610c1d25a098e264df2ce6d5b304ae65142f485ed03e607d4ce4850a9ee33dc434f57dd83a2493ca70570788c6075a9a1c45523953dc6a5889029ed704acb834d4789be134c7b84d379a8e0c9469b4f3988064d0a794cf6d1e523dacbee8f38b2f31194cbc59adac9a65b28bdd17b2d5d65e6cbc82dc86070e6c18159a19cd6472c764599fb33e596ecd083252cb5668681683211ef1667e84f900906523d2acc9c7670ede1dc42bd5989b3260c42cbcc2d300e565961ca82dcb2473d8c896917ca17b135485e4f339e66507ac63c69f06a5534e10594d2b153609c7018c26b14702541de8286b11b18bc8fe58418386636ab77c1c7038254d28f0d1e10c853c0e4ad998e91b75bbc94a8f0309b23b923d5c7ab11b642d422990d6b0130244c6358018c620ef4c468c8eab0361ac2214e39ab0228626eacdd5324638e472156478e221592b0cc55712c556fe50f855712bd1ef616d867f05890cde3de8337063e3a823deced9063a403a13bd33504ee1ef2ac5c02d00463482992c0c30e85388e2bb82013146037400c4989811a62a23ded33526491cae008958a8cab0484a99404180821cac16587bd1312143cadf84a705a21952395c0410d0a1caccbc844d1c46129ccc496f7134a0974cbd55bf8a262812a32c443088a41562d794649313388ccc496e48e5701043de84a70e56113404c82d11312143ccb2498993120b54395844d3002388a4c4c98905a21cac226804101321ef428784a732c9262602082d1017e388cb72879b2a351cae02084ad094e026471186850f3619fc4c482d5054a3e6cb8099070b9e1b2cb98825d2ebe1cacc12979a93130b445d380bf0cfe67eca8d82db2c963e6cb8096192fc2600c365825d0b9e1a6417f81fb304a16d4826866092db26244b64e2380820b44c208e2305961ef42879979094e195650a891f142619544df4e23b0821a1402082d132f21134adf90453436129c2878445001a004c05e8e23089a6614b235045a08a4154c045647923e26940329646b083010425382d132f2662448f8a1d13ee61045095989a4620102cbcca05095a0102cb2ca05142a247c0768a12b00365e43de55e1923e0194502520f89e657821c2c9e3070a274a461cd571aa60a3c69f40419186659402049058d8e483a020c04130022412cc1c495040165ae2668a38920b01044829a16adab27f41f18a3090435b544cd88211341241634288c3120a638c7d2490591861e54a8d82d50cd61a144828f219e4226941f68a1e8083010446199658d0a65563ca86cb0df1653e21b843f0a2d57664df9989108d41b6535884115091cc6aec90750e6241b2020c041325b5bdcd0b516f877a45ba7c4d7a70ac53c7e3638f1e920b40fc81a8d6b08aa3e22020c68511860b543ca8905325a01026acc95f0142247a482c68511860b44ba882d5320e128c48289a49a6b34d46ac52518f2a4944a99594d8c5647d2b51c1632d4565062789684b27f2d3c5b5872f16cd64c6cb59442b253573c28b59178c4a495ac7fc08532a963f6c988dd6b0af072497f56a381c25a8aa52d85729b15046c8e8ec19d6e3b04763504da8225294a904931925621044985045a09a41146b64a63853a25c60d589709187298cc7e82d5118623a4ae7851d0f79230e34298fd14c619ac28f88c2b0831e140329840b1fb298c28f8040a3c34784211495b92b627da531ca6305aa65bac64c1fb33593c864cd8f2113b15c0e518884114055b56b818a0307be2762482ca13123e28644af8905143d51367d298590c1d4c2e6fe9976a27b4ea4a58860e94c74c2ca26913d14c63814c648dfca27b1a1c8fd951b03da26941ae8dfd2d6e26e41bc95972a025b5489e49438f06539249dc93b07ce250ac78c5f10e155a3e279968ea617128c343996f2a362694167825f05a2284c4df891f14324c2c4af58c991d2573c28c578780765e1a120c5ad04813a7e192833d1d3d250e4a183cd127d55f61a6957cb08f1d9c2f84f89a07e35ac81a8f890046436aa26c68728995c0e1f683e7138d51363de944d0a315866c9580393179513616895cf289a5864474550b8846542ca55544da89a685aac7cdef32ed51361689618a6cb1c2c3b393a8a4c30fc41ed895895e70f64579513d9f8e498489e498587e20f6c4c252619f8e05bcac74f2187e225526f7cdef1e42667a879d26131e20f123dec7bd0d0a43cc4f882cb319256cc16a98472e051ef687989f1059656cc342866b05125a548338d7520d2412482980230f7a4d947a1944d04554d9614f82a526c963b60098cc8b1931e547af923d2ebe66e2c23d0f30d0a27c423597bd859656cab9fd451222543ce87997bd0f2a1a147af923d2ebe27c416a96f68b07160c89b973eaf7b43cc4f8976785aa5b92b9fd7c526a2032c4e050f393e21a1433588c38512419c8798d7520d23e2c82485d9054a1ef422a85ff1e865d9c4615731816e02c4983572facee02eab8dc2330b9d1cae504895d13ea1cac50852578b8a495c11756c98d2e132279acf35063e3d82aafd55f066a0c7c69b555f9ad20c6c6a3554da13e) (q (ReplayFast.packedGroup 6 0x55accbb54cf93460fac4ae51098412657a531c72f14c540ae815964d1c05379eaec89a48353340c0d484511bcd43c68228d3f066a1eaa255c531095540a697782c51ec65a127f5d0a71e2e0cf48874f7b8256024c29b94ce9e473c8c68184531bcd3dce2df85bb0b723e0a5b7cfeb213240a487f8f7321e218945b74e5b9ef6396a29ed3dd249a0a1438c853ca1db58146e24f7b9ef6442433190ec9e4f21047934ded853a37b23a7c9b10e9e268ad36c76d0e8529de53b8a7d14da29ec9208a7497970804af98bcab4d742348538f4f0cc638ba391c66d0e452506106820b128169a6bf2814487a70f4c1f689f295e731441b597a6932f4214803832b1d9126164c28af3132d699e1478fc49e73082c79c56f1ade23902c23c743308e4c922c1c2130b0569567ee807b1c8146f645591bd2ec1636e0148cfe82bf4e240af4e67817e071cc6d4a9d9cce2a72701da551c05610605f803730816996a9e853e94972914a748a4ab4c7669460a426d8c5209b24a1ca7914ea24bc4a18a7cb4670214072472b8e5658cad09c709342507764cf89b3133a07744d859f987d60f4c4ac59efa0a20ca47fe5619900653aa59ac56f0ae615d459a497f92fe5864518494d8aaa2532b6bc65d2dad66a63659a5c8e6b1de439a56d5adaa274ac61c3c325e6630accec2570bd248cccce5885850e387404699a8b0af2a8462045f18eee17c4bcd4ac1958215445614cc3a15e615a4dbccc3136d424e3c398849eff3dfc84959e58f021dec4cb58a58a264f6a8f6d1ed0659035606a9804af4707dcc52524b8722492a5b7c28b16dd4e9e9d3832ca27b462489e5433823e5e8a5e5c0911795199633299f89ecf1174a194a5f872e6792331c29b1ecd0c3e1878a5e857b014c15e443f8cc610fac51c633314558de3429706abfb1014b1b4753816a67ba160c62d05811a560ad869484c71d4c1314879abfa21e2c5fc64f317d4f261c693c8910f02d444352f7840a4bdac52c1eb314961461959850a70310049c04b6f86422dba326c64b0c9a1fd2703c967300137aed1985ad24b530567038dea956b07cc0fd8c1484d301eca038ab504d145a6202841d058e67321eac3d5133d2b8e9a581ce87bf003c8b4430f87be0f4c1f68ae282530c44094830eb4bf0484d2f5a61a2324142d2fd125151a0c32d2ed8c906f968b6517838d13c56006c008776ae475c8c1d0599392aa266c1ec89c4b1bf11648be42c185824a8a716c037174e052a703ce071c59597688d91232cba073a3a5c24305c21d2a63cd86509752abe7a391cb20a12aa65618aaf07a22aa2196cc79065a664cc6f8e6ab3270cc41978e7298f331e4cad8f47067a39a27fdc75f332536c622d849e866709bca70432d86660cb419a8ed89b27364c6d84d739afa35b426c8d729a1b342468684d91a2d0cde19b8ffaa81311ac250844aa56300ec8c64e71abe60c32723ce4728124ac47384f4d9da63d3419f90a49e97063c04b4e479da2391c7a553b9a25a45f4d1644ef8d7205649dc84eeb46752dc0c99a32857b0af412a5087a10e41f2a3dc01128e351c42d8947ab07760ec1d05a5b8b2a1e82d2cc773093d68c62719a30ab9b0044ae6470189ea13cc3804843943e285c50a89e113da210c4e55a57a962121ad2ac4070619694e10d81caa517548cb314daba51609626b1c44f1ac5367e6cf8dab089e3642cd9cced336569461de8654a33b082c8ce5a4f8e2e0f1a6d7cdbb09b236bad26c143226a671ad25d2c1345d69260fa849eb48f37640d681b11da94026804909f1e1e0c8c8164b39843207524c9c9930aa6155c59c5323841e4c8a804da47067a0cac8045a479d560c947685a4589925f2ad21c00f047d69063588a10b47f0d1cbd35a3d843668ee0e7924f1c3968e65188a032e4228dad1bd9c728d168d605880b7003153e612182e129f10bd61b382f4a9ff444ca7f973eb467496ca5b85b10a8564d6c59836d326968c626f8ec8986730cc25d5a2f83ea07bc0e5569d893211aaaa2d4d3029644cc0908380a4df52c4979848695cb102422199b32e72551422285b100aa64024c7c36906d664040fc820092f325e4572969d131d2b961f783d515c9434e202840712e9262e2129526930f12849374975a1a625d44c3898ab45b56cc12a85e900a6127a869c98721a625d2d15c6511169619606e9864b4230b4c1d359cbabe6323a794d9cb1e525b8cd085a29a7a60e92d13d83b0745660e226851e887f10fc36849c18ca2193c4e055238f560cec69f4f79aa46660a7b6cf6d09b23de2d12c40905720db4ce35a238a1e0e9ace3c1c5037e0802c56c3990a3d534e00798ac982b025c89a45c98b9230541174b1386a63cccbe54ad596262c544a294d315a92b261a38ab1b0760e92427c84f07ed1a6e34d9098953b3d24803832921092a3634e93a88ceb2ac454e8a8d0cea2b22c80c201077e55eab14d13307014ef627896c8a6931c44b1451158356396a885c77f26913d6e7a991cb21093d5ece382589a8f3d6c6a38f56a1f7144c2878444a1ef62f417150cf8d2e496a860cd8920fe11548504a35a77a28d27bfd0fb1efd283e4ef8a11141e257285ed0bd22293d5e7ab8f609eff430426a90d69edf64048404f5b9efe3dbc7ad5093a216433c26c90f69b67424c8524d939b66364c26a8d9cb443648c17159d18292) (ReplayFast.packedGroup 6 0x59cc9a99335068e0da4cc44283843a101407d82013556118c2579aa735621134169841d006600dc166803b001e003416880e706ba3d7413f82832ce652849d5819d0b560524cd28565062e36fc3a28702b5576ac40199aab08d56ac61699ab11349424e4d7909313596ac622c9ab0b5676a5c3bb5ab1807600dc6f45aaf88b61872d56c35d13496aaeb1b9aa9806e00ec6f49aa785a62692d52d99f14916a8e22d9252b5430e6416e5a9fadee316cd4dc9f7071e272ad3cd74330c169de312826ab49346b4b1d5a1b9c861cbc714537380524dcc9944dc9aade3722c6ac20f041a2be2416c6c931a918fe14489f08b4f1704416882f1052477c2d388dd0c7e66b62fa86b2b33315e4d0d598780e627c28d7c5e308b646baca4c55d27a162c6013822ab0331ccc32354958b16525425bc2d1096d591608384beaadb1a14c4c526f865655b286ec2b305024d7a7d3c4f91ca91b4627886d09f473e9c7d190dca22f49bcd2483c2871745f424f81f503de07ec1c59116aad7056498b5323887e5e6a916c36f04ad4306b4490e7052e643252bd19714ad42b66c990ad1efd3f2689693b9241e142a4b2d8b312211d4e896994503e65cea381cfc9134916064b28753020e16041ca996f072a0b6cabb8193042e4aa40e893b7095212bc2b085910b161c0c860834532ea44262659a90a1830d4c1ae836b056e29aa381c2d10e9e55f484d458192ca041c0e885472aee064cc109a2f042e4aa43a983a5059a1074d4a90c1221205ec3a18a430ece1c0c2c08e051357147cb2285188b030b444cf89ab135a26c44d78999133a0ffc2b887830b02194435d922ca21355dca4681d0a18325940839a2f0ea6085c1d282cd352a0744257858b1c0a0b443a792e4940326744d8932313591d4e4b28217016a0b240e887532aee608416983a514020d141b582a70ee602442c8996e9403259405a82d303a228042b0996e9403259405a821705a60e940e896990592221cd17821705a212a425785910b1665d4d3b97ca930366648534965930228044b283950e92151c1c196f294c70e0ccbb4a0193021d244b283a50f2665fa4c0c9651402260416689a505a23f241688a1912be26fc8848a1a930328044b283832ad656424b8cf951786420a4b2c21f13021e7c07d896502f6298a4b2c981020e0e542578a012182281425784a905a225c4cbd9985303262c4873829d324e06ac4b29102b16313c4d485819b5365a224b8c4af09520b443a78971330a4b942c584f134e5430607d81070f3e0b3425784a9043e0b441a999ad2be60c5450289a506ba65c4c8a83bd3291260610f80fb130205ec3c88a63876e290cd4849819402041c1d284af09520b4486083451302606467699851a1634946ab87ab14c6598ac0cd82f244666044b8cd0b1a4a355c3d589712cc526064c095b51dae42acb9ac4e52105430650083a5095e0b441a982ff140a0f3cb449459330e162c50d90c12b625cd2500ca01095e62c41ca996eac0b581486c90bb1dce40747ee862907566142500c2d305920e0c1d29a79068a6a7cc0c82d10a3a28049725a9f859269e41a283a505a26a7cc3e9a9b85e66a6ad4fc3a5095266cc28d95e8b4f30e9408382c907060b441a99601054e0da41b580fb021a1dcc100809134f21e84d4ed0e90e9169e62ca8591140a69e4b445a9b8b164c72c0cd8192b6633b2cd9d5b3336551666c7908508aa42a253dc5ab090925be3af9458815b0b44528896f14f629f40ab82030f0202b2ac2c28304fe18c4ac25a998ca2560ad4bc631050569ce5368a7d34e629ead04d123249e2d42b66c217039e05040a18f6c9f5b1e340bd9a0930c13df6223850d0895395602c81669b7f36fc7be96cd1f59198e88186631ca96a56c108b5130424eaa541c36915056a4e6768165150764cc1004a69950629a2599cb330c7a2cbad48c4d7351f162cbe55a8daaf60e028b7c4f5323d29ae34c916f0eed296652c8a6ab51706ac7204fa78bae17747d344d189a2112ad44c17b308d6a1e2c5997eb50b49a4b268cb09f134e847c44f6d81a6671a500ca0132d1292e1ae8c27149538761648e1c9eb33db47ac5339b2ba0b12951d2a326722d42974c5c525d250524c0c98112da6a0e3899a818f221d0a7bac2a704be296a331c6631ee9533ea6789c8b4ff5cdc22450e98a8e5bca331c66321d169e63a483ceb4eb02441005a03a96e496c0ce9a02b3f3173c9924a5b93ee26fc5098a5b14316316c628a04b3270d644ed41f98926024e0499a7903f1631650e8a1b142a490450942fb85f626fab63c0d1317d3c9e37986ed093e564c0499a74812302440fc8631318928067938a0092cb25944ae4e1d9c3a0a9a47bc9a1135a26a44cf88f713551b8637091c0848300441205213ad8e484a81cd0392086136481a567d80b600621ead99333f20f544a94bbf977e3162b2ad67d2ca90bee50989e105f628524b8c72f12e115162a287690be1001e6a48d8f1ad6001c6af50d785ee16e42e090d6b4fb0a7469d5a7b81261212d3cc53b090d69dec8f964d329569d629d95acb4e717ec7bf5a718c466142c8ac0912be60eecc8a5937857664dac99c091077664ccabd4ffb9ff6142a815d5f3205569be17b9605ac0a435c2e090d4ac0b16e42dd90d8abb33b9c19e90d89a6f34dc190833b1ad107760ee899aaad7)))) (q (q (ReplayFast.packedGroup 6 0x151ca4e825f02f616dc2b081a105920a1c25a807729a6127c18b95af271a0e0c59c4e1f9eb2028c7274b3981ce27dcc6a93a31eb2627c727488b8d0a2ce470f888b0c2e178cb1d90018d0a0a9c178856123e6527425d849f22fa44a49c582e29c3f2ce4153825f0d0a222c30b85e32c760bc42b0821705a60b24d1d952d2fe25b948df488b8f1a387c59c8561054e47e47fe888b293a1e34c30817b264a5d0c2f197f109693ff6163975129a661849c5870f050d222e3428b39287e0a9c1718273056e222c910860b1f871a14713c561097d387e34285611c3e3f0c0858e269f872ce401e8e1f0f1a6084d178fc3042e49e49db985b26493f0e70f86850ac2389a70fd821345e67a459c86850ac2185c940963b0bc60a9c9d8949d007a127c02e934b2aee12ea59cc6851672042c9d89a7900e52ce63428e1f1ffa2ce270fce1f0d0a4a0c00780111f863ff62f191569f873f0c3c697c9304268bccf486850ac23ff4231989d2b553ff63c686fb27e205ecc3095ad2e86127c25a4fc3b04267a434285610c2e1dac2f084cf0a161464be54b399c3e6084cf486850ac208c459c869f068a5ccc7e182f10c2e4a04b1e85e111d2142c28c906b20ba137475f4fc3b3d22ce434f98210ac26184d3c938d0ece604a59cc68516724a042f290e496736084d1786850ac2017459c934b2aee0d447139a290c2d389ed3c84be9c3f1a142b081a100764a4466a8349062e5ccc3a493352efa1864c4e861d33be4de42e885e32e164e3428b882d2b4e0a7cb7b8e1f1afa401483a90431c4e414499c8fc29c3f387c8278fb9208e3ff481a85c10c4a5b1270fc4d9207235cc70f906120023ef499cc023186143de14f90f6a66b1a149488cd506921d24b99803b08c64e3417892810ed64de4b8588e92e9d4c5e16592f4a5c757dcd2252d383ea0634c2d52c5b26a65121f0c2d1038e07041f0987f00814a8e039804094a3488c0204a3f925e29d45288a3f0aea4a8a957d8bd05bd4a8e0ab8f38a4c345bc100518d823a635a860c25d277515862b08748a13301f49b94c0d804e3034c585093a80e4cf45ec4fa18c1a67527a2c4cd217936fe36a83a4815b1014056918c982b67fc1ce4abf828600f255ac1f503224ce24c7c98f3311282e2d685a92a192826085803528cd26f622e84be91374eacd4641fd8a0607f43bb88918a56290a25bc2d100e512d625b84b483171df40c593168a47229c0f192d2876b1e0c98a818b83c64e6208cc0cb0ca24b1203fc3930f021ae432880cb0416100c0ac85732d7a4e7c42c885d10aa1f5c44981e9116205e49e6807f0a4604641da806100c6062a3e5c20b00ca1e141c9975325c5130606689090eae1f2a0f0c6b90e0e13049e688911126226c45981e1257925763c1877d1511051e056821d080a051c603457d85a2257204bc0971415051e88d8148812f15f450282d3141210142578f4507360b4c4de8a0906960d1c1ca8097015a28b4166821d080a457c0a391352302047c9519a63140126f604b8a0906960d1c1cd8395015a0e0c8b08147023a047c55a850713792ad6a9282d111da1d9c9a082d3078e2afc4bf8a0124c242624dec0972a4a087420280ad1412051c8c080f705a626f2504c34b012e15f40838a08945b619c28c4a09859a0e6c1ca821d080a4cc489182d316a2034c1ae8a0081a712bc50240978afa02b409784050706151c505839b069628240a081c91eda054451682d3012e37a44d88c151359025e5048405015a282c0a08f6d073615f41a581c901a628b428c84f5226a147c0df82cd068e025c3c993a10e861294cb98c651569025e1668f891b7e025ccb9948a9b7f0254d564a2d85a6162c2578de9134523b6516878711d928b65168781145d305610792af02e92afe51889692c86279a504c0ad043a1014504814694171014056821d14152a767d08258941f0724a7f49bd825e0e0c16891591bd225722bec0ad043a101450589bd0afa11341cd941c937b1134056821d080a0b444de879f0952283c30e8a9d059a0d2c169810701f646040a3936134126a141ae9a72953b283c22689bd0afa12a405682cd26760e8ca84851b33664eea507c0ad043a10141cd8a0b8296282607d9180937b03ec4de839b140f02b410e8405180d26f6cc1857c92bb424c4d4457d85a6456422680ad043a1014168810b020e03ec8c0814b0736187486089a4850752cc0a440adb55202b414182d300660b3401d800d025e0e0c16881d70afa26bc4cc89a3133619443a28399133a055cc0589ad095243ec9454745934626c416889af0d5e560a2bec2d10506075c05682d3083a00cc01b82cd00760044007800d025e10141c1874507321bb44ae8a070afa65c44de457d843a036428b8149059a10147d384f1092e15f4ce38e030122064c60a8d03157e2a7450284551efd281e1668405140e36fccb84a0785a226f650689df1416055cc05495da66a65c4502474582920b441d1851b0a3e1b540b284a9266a4d84d42850a815b0a0c169841d006600dc166803b001e0034097840507060b441ca839b028618743a2851f095202b499a9971137a277c4ae8a070806055c50780d1076e59445045335895236fec8c9a9706b902b609782d101591d161688de9015b1d3c056428385a6107401b82cd0076003c10e9aa701f60a0c1ae81f304fe) (q (ReplayFast.packedGroup 6 0x1d7c1b58e02a0471e641cc97e88c97192c968501fb4f2641a807c78d29853ed691e8f5f32753cee8f388010f8e1fe48bb80270c4601f423b92ed01561484a664eb385660a84c374e17b00a5bbc05f4d698b9a118cbbe4c558b9a053cbef9298891b51d462a91c9091a4ffa668c459244533362f1812327de13c426585ad0e2a5ebc24b8614987f407c4ef8f3b20661714a6588010f8e1efc61f80e70216041c6b48e1728be0a6c81193fb2b922f747da4c3f93be3cec80f802f20661714a6587fd23be20043e387f922ee30fc70b9897053611349f39025199a35a46689023089e561c8184cd1a9961fe48bb8c3f1c2e277c79d901f005e20043e387fd23be40cc14d85c5312e11349f3902517ba12447da84b90cd646d2666c44d08aa114481890230d0a334261fcc3f001a00c46b48eb3204a53fc6664eb393be3cec80f802f20661714a65880110d6108c22a8451206246bc8114ccda9962004435901f13be3cec81985c5187e00dc75980311ad240b43fe91df23ca5f54270866b089a528261fd01f13be3cec81985c529961ff48ef880110d61fe48bb96691f6a0a3c61f902523ca555ca1a866b089a122c25c4c3fa06659a47da862513be3cec147901f0b8a532c3fe91df187e022c05d900f303240bcc1681c7204e40b4294808f1999532ea6594ffa01e277c79d82992065532e4ef8f3b2fa6407aa50c897205d517e02284512ec54fee70b89df1e76633c81253e5809e468a9e6c459197d40162df955b08a6532a6fbc397044d277e9e6900513be37dc4838d69236605bc7594df79bee0a9470b4f8788461f144334df793be517c6b492cd206200d496c901f0b6e00a47c391c31bee014443293e520453e1e4ef901f0052517c6b4903325b216dc144900f089a560c2114df7a2c6452c4ef901f259a40c401a93cd200a470c02780511f0e408c22796af1bee4fea0a6c10f0299517e14f8fb5003a0a248079033203e170c3e288672aaa108c81885cd0d0a56aa4efc9df203d46e623189f093bf40cca508e1713be11342e195a71ad24844433801d279a4014816900f08c60a743e290311f6a2b6c14f94fe93bf46e481195a71ad24f34802957f2062114c2eb901f2aaa517c67489df0dae40b48e097012f521472abfd01f0b9a46e481194a11c2e569c6b4801d20664f3480285c308a24844433816f1d665e3c80782892afd46e6ad38d69279a40148dc8f872c76590c80f804115b640c4b22c5cd2c1958eead38d69279a40148dc8f872c7608ccb2291498bc64522b22d5a71ad24f3480291b91f0e116cb1dd63b203d590e8dc8f872b4e35a49e6900513e2407c22f963b95b640c28dcd5a71ad2528470b9033279a016c89685ef2382112c24592ef089a62dc812901f23725f52ad5c44d08a218642f19022ab4f539c816558390ce55fe3e2829f1f6911a60858468a943041c15280bf2afe40cc9e691c505ca16aca8d900f223a54847da8293294155fe9e68351279a403c05f8fed32565fe43a497db2af952ce2928040a79b4f346b494b32afe40c480f84512046529c816557fa9664f346b48455203d52ce80f90332966335481885b9279a35a4011921110ce4564a62900f05120a7c70b87c51f6952cea59900ea9ff43747c354b3a9663acca7f93cd1ad240cc70b829d0356407c2e193732422001403e807b10c640947da9141053e62ec0a7935f1f0e40c4a86c2a92a7153fe80f834b1d66403ca598e17035640cc14e93cd1ad240b4a7f845508a240c4a539022a9ff170c759937300fa01ec27090251f6a409c81794ef8a525272a53c5cd0bc6117ca5354b3820e0a9401c900f20665284149957f1f69528615289a4a79b40cc61f8035201e4f341448293053a08f48ac8fb51c2e16ac044952101fe5e340c893f1038e4d9a9f8d7b905b94f368199587206216e4807901f279a4b6448385a9053e0a947da8e1700521f14433810b29de4fc29e6d033006a4f34152942d81fe682a9f8ceb3229e409c227902d285a408a9e6c34b1d6600d48078e170356407cac39031187e4f3411e89530b5660849f89407050a657407c9064a80f629c16e53f18b723ed403d9373089a4b0a9e6d97920594e8e480804b001a5e8c0e192248f8b01ec40a87c527454ec603d88bb118222fc8b687c72747477ca3e80ab07ba2f629cfc6250c463f9a9cccdbb2683433422a9104a67362ccbac481798920eac40b884d07ed4cd6211921131b5213e7198e0d1a2e398c70b8e490756213c8e45279805a00a46ee4c1b9cca306c7fc51bfab5a005c6585157897623c42425129866e3a7e74f96811d8d447ea738040986730cc25f50e58d965cc48919802a0eb02d4b77506b93d221044f75061b0be608282ec25106294146085904fafca4006a7382469ffb222cc8397330ac265ba7e1c749338e447cd364e1d85960a1a59cc0f12f8a2502577c2a115dd222e8f9888b0d0a2ce4d3c82f123ea1a1459c9a790ed6222c3a480b5039247cc2b084bb3132116c8be82e30f261d0c3b392e29673222c34285612c89222e44585cd16721a1430e8e1d05a60b242b084a51ee9387644585cd0d0a05ec59c9aaf20012ce644585cd0b5661843898b391f863874abb4fc3911618447e14b39911618443428561097e222c2e682a70b5616a4c30871322521d243b699c71ffa16b48f992690c22) (ReplayFast.packedGroup 6 0x18646ee85e3052a3bcc22892791db110be02180230b86555422a85d910c6436c3d68ce9228219bc10593ed28ed0ebea738d331dd23e441c88e7300ce40cc78c955510c645dc12183af1de650d466843af9dd23c6c2e184512422219c8ef886322ea45b431285d723924ffca1c90d70d7a377495782952aa6491433783af17b1019e1c88e7329ce34cc7748f1b0b861134231845924223c6477988630bae01148ba8431085e3c6c77485c32422219c8ef886d0f82218c0118bdb17ae52ac67480670cde19b435c80e7019a082c0ac93f307062b6c74384c50ace188c8c587bf1d3a223614f90dc8f7f50e40c3870523b1159e78d8bd71dfa2234c5d8e9d0c4a061a262cf1b1dd2170c144863921ba3a7414a94391bba1a2401c84c525b90e46a738d331dd23c6c2e18567089a118c22c95571e323bcc43285d7281e458c8e6889507223b1a2b3c7bf285a1efc07394e71a663ba478d85c3312e57242288e9d1de6159ca4447bf9e361efc774906f23951efe3df8efd1dd2539c69980231e363e4422a84511e323bcc2f188971e2a446431185c304561fe43fe917723be462c26b854d09e211c424584428acf3c6c3118ee90b860a6c03e81bb31624ba46068f150ff21c840d0858b22ee159c29097648f7f539c6998ee91f221efc78c8a0508a23bcc24889d88f7f3c6c77487bf08aa625c8e58ddd051e3acc74e461581861852958c4550b7a4ac2ad3d1b92ef950d62458491286a3bf2ac1d60d1de506ee03e94150376188c14d8c0d0a9e4ba2a1fd61911054c26229887aa5631eb400293749f23560c74e92b11f223772958cf1b261234cc774866b2fa21154a1f4f919f2239cc78d95831d3a189477485c3261234cc011866b23d63c6422a92b09f233c6cac18e9d0c4a4c24699866b051e3e42ac1cf1b261234cc33586851e32560c73987bf2f263bcc8379004ab073ba49848d330d0a3c6422a80230cd60a7c86e90db1d0d545e0189740a9132f7477e530985a24c24039548785aa0b72a1fc6851e3150b60838ddca81f0e0c837887b808a0084115887b2f76401410587f90f024fccbb45323a326487c4f85279a4f23e1a984c4651e1d4b76c6c8efca56347841498ed8a55f18946ee9279052a4782783d79711051316763805f00461154aaa8adb13e2218c4368e8722ea45dc86e8e9d2856020ca1a85210916334477985d7008a10c4262800b09ce545c78350d780720a9408398d91dfa47ac78c8f1b21ae3ba476c92b10cd650b469984550c4647ac78c82a500464abc8f082a90526418c74e52b19db200e4152810731b23bf48f58f191e363ba416f82a92562115495752b19a66539c78752afafaa218c957916d1d0e437474e829311ad4abe43191410046176402190db0cd65de4125517f854a1fee01c87a48f7f3a1c88c8ee9049b1764021802129d61fe48a0824d0ff6458c40087bf0b7e115444a806729721e04bfe51199e3641be14c8ed886370c6c61f443f887e5e0425a505f8a1e5cea825c045281e4ffa823c65b290d410eb139489093e1d9cbce4c0fa64615ea036c06d181e012c02698f6a07b090c1708ba900a6015cc7b46cd8d9a594a814d2ef1ec65cb48145001a46212fa395d52b093d0996152872b0ec60d2c15282ed037a070c132987f13e109968f582649ee724ec49942658ec60d2c15282651ee65fe416f4f73854a099416d4d5f82c20de2634c04105bd30066009a6120dd3006600905f09b2412a600d11909aa411a132c2a5006e02f43b181c305da06f4960820103920d24044808b2fb609948eb85ab0b5a1d2438f916f3431099604482a50ec6070c17681bd258208041a4834b18020b148eb85a90c9247041bb826505ca5d44918851884cb55841328518980302243b192c102820d2c15280370576273a55bc1c90e912a9655283c2946f279c1c68a3695531e6c9e849d988c612e2174c2e91abd17fe63884df18d10bb6083943f0d0a19ac3b687650816101404c8c0133f60a24150874300f21f345b98aa905da0c5ca3087fd23be0b742ff8cf718da2764bb08cf29553101c204840533fa4e9c1a78aa930ad17fe7b982e10bb21ff43fd91df22c617fc22a8b67169264fc69a8caa955733dc3978cf293b3322c67949d3a00261fa4e7c7bd2a365fe43b092ae8f7b1ef417247318e62410c81e872d2081271e8bf9476922b0e5c1cc89c7041a0e0c48a856113a61e2c96e4915872e24541cc89c713b24f644e78513156d27661cb89d9072e274c1cc89c7070615445554ab780ca2722555d4e913a5273e1cb89d907062aac1cb89d90efe6a841cc83830a1e273c471815912aa4c2410d8aa9249e0644c389757039a37ac6c94aab8f2e4f444718954954b101c0f581f503224ac2526c21f11225a0a3add52132ba072a187c30f0eb62adc52683cd15551d6e390875b07b60f9c552557f85420ad416d54ff811a0b04d4b921ea99b0644d2f83c2a187430c86c84dd1dcd532e15b866893ff0b444ff54a19afa0ca46ae545fb5163b9a9fdca8306b9263e34c898e9bf337e414d82991be537e67ca82971bf10a36013828d167947be31291ef28d54f9eaf9837331a60062968c25b0b62567294cc2032c9127fe4ff9a1d13f948b63978816a35f1a14819c5cd2ef940c6c8589888da71b1c36983a2a05f1d9c3af925d245940b6376851aa04b))) (q (ReplayFast.packedGroup 6 0xa74cfd888d12fa39f46e98ea320c6655c8e2868f05523b942d585ad2a420ea4bd380751a465204405882f05fa53d408784cf1dbd25f6268888d051267ec14e834b00ce0d144be868f1b9a39dc8319957238a0aa475785ab2a4201d45e18d1c92fb1344446828933f60d2c033872f053a17041a2831712fa373473b906332ae47141548eaf0b56548403a8d1d08aa35146d3497d8696019c3978317160a008c4be84551a8a3b1a4bec34b00ce0c5c26f84d1111a0a241a283831bb2655c8e28e831e2216ac2d695212f4e25f42ee8eef11b65dd48d8497d851254841d480670b82236ca18897d0c463be26ecc34b053a2eae6ec96371bad2c1614e84d105120d2c5828bab2ab2655c67f4babb3f60d2c6978dd901fe41948eb807529a12c16268828906960a741a28b0519fe00d4c2585ab0b5a2eac6e3c10b20c92eae14499fb050a5e9c6ea95d50992133c89a80f924c92c16268888d051267ec1a580670b820d1418b91c5011216ac2d6828507525e9c03a8d190bb234a44be86230722349a4bec97d28d901d61a580ff00ea06449f881c730fd274622a80231a8a52aa268c34b18a60a24033834532ae47144e885a90b5616b458282931d923a843478b371a42137c7698ec908aa189403385c126d2136476794311d9a020cbea886322ee1fd4a1584750bae148424584d11d952c16144834b18a62c1459b8d1a960b0d2c03383451d121a3c746872f05123a3c62991c50b52655c4e885c1062e2c1426f82a91d2e35140838baa9a8b170431c955510c621a43fa88b933592eae22a8bab1b4e39d48c7805331ee02fa582c34b05123a3c0118c5332ae274422a80670b822c144bd80e705be19ac86d497b808625ea629cfc705260a746e54b05869639d416d83950a49274676a82931d3127366bf82931aa1270e6988dc709ca366a4d8c36d32892366d179a94900f201c14c9a66900f45ac792474591b2025c10782d114360b344df84a514260b4c4d288070e8a5324130938b13d9236604b84af1431201e41288a92bd91d1638189c12d61087612f94b0828f0b443814097828e1d1404b8c20815b3404d3e8d44812f281404b82cd080a08743a2879905a202b407d83992056041c08582d311b2266c4e6880706ba270c0ab89b504be6a54a648955104a080c94c9405138a0614c3d89d0900f053c40348d9984e053c11c823b001a16a422396630f560cf4692481d94920fbc53f4807a6be08e411d88073301051e0a38745a4fe281492b80ad059a0b4c4e088d91362269c4cc8781274a490406888d31352207447382432bbe2674574899b2b361d1246cc2cd137e281492b82cd015a270493f8a1d274a234490188d910a6234c473878101f60874168840514266314aef93052992314c4f0842504c2090c0b293bb13da58d4582527f85a20bca92bc2d11435490e1488952a41f053c37b414787363082056c2d3059a12a44d28a05028e0b4450d95b1143226fc328820f2d860bccc4085f3020e042c10e80ad084246cc921997a815b0b4c16684a9134a08741688a19137e286c328820f028e56c4b61842105e60e6c05689ca828f0b4450c89bf2596286a056c38305a60b3425489a5020e0874168840506ba02b43b496592ce6197caae8989012e286450d920f02a264e4c0540ad85a60b34c37841d01f6041c10e8405131e5fc492b80ad028e534c0df9352a4af107407d8107043a101424b9243131e309a921c21d083a03ec2028497131e12a416695b305a6053c11c823b001a16a4224940319da1ddc1d199d509e213e410089cb2486530c93f84d6a48707442a383831432588c4f0520f843a4aa49db841d059a0b4c1688405340a54cc18985ad0476125c10e93b725520c341cc9a2f080a12a425293fb332e391c4cd51e18ca20ac28c6c78f298545eeb67998e900b45ec0e081c7244a20128bdc1011752201208fc11f2c654516083826484934514124513f867a0444347913ea233122ca4a50dd8cfe12fa86bc46500d9047e08f918d28a141be0e3916f31ed409605e8e67010a45ba739c1f71ce53e4698d9908837717140dd4f1b8c5a532a78cc2ed27453c562e191e492cb16f4b4b47718ee22592787c2ed30811b3e367969a8d3b1db434e406985da01a263ec76f2049014e0298c7c9dfb0e0c7fe42bf857e4a3a06ec0dd2e8906560ca954e9283083c4a040b9806e02e4779c1c305da62aa774c31731511a5634a83649db31d9cb47427984f202fa763c5b92a152c0e9598b029d67483cca54e9d8b864782743c78f289939ce0f599c88d3b1a74c8046cd8b621b3270ed17b29b1377601392568a47148c98a4d339f4a5ffc3878e1c99d326b494389b097b735644d244d189e213425ebc39905b52ce6d4d96e5300e5bda598c39b05c5276615092a4912b019449847c184264c3459c47bf8f7e1e243bf8b308f7f2bec3bd8afe8c6b48f47af86348acf5f2c262d4310a5216cc04784cf020a4ed2033c0671e1d0ebe22c849129290e4601c8107054a6362033c3911ce60ebc033888d1d0d019e26283911ce63ba478d94e71a6610bc78c85cd00ce3e442289582898b3ba478d94e71a6610bc78c80430b861eb407383af00ce0e447398f91053e47acab682e5029e3774ba89242875f019c1c88e7329ce34cc7748f1b0b863e4474e83af1d0e10bc78c85cd23d6) (q (ReplayFast.packedGroup 6 0x4cd4431916d228209b4ac4411797a600e48eb85ad06be041c0e39024822b58c4c6b8e668013045c1528117007208f42d4834b00062f4c03880090b02636477d8ee7324e062404c80671e2e0d147588d311dae008c2dd842310c621948b69141022a458c1ab826d1d0a21bc86d94810db64672136c88d04ae3a6c15483ab010609b20c4c34b00062f4c03880090b02019c78b8d31324e3b9c2dd891d1e1a116477880450f59045e001834b1bb6019c0388f170b7600246988ee7324e045c0c4829f05023a142ec93351eca218c33591412ae20b7a0c4c34b001201c400199271dce34c400e80671e2e16ec1a28eb11dae0c5c0c48357022a4a220c4c0670b763b9c00e8423074a3b5c7588e9b0756019c431882929ea3c14148916d24723bec4368851081a0fcc1fa81a103621c84a098f12822f0d2c004807100062f4c2c0411590524504a3b82f91d0a223474d4009a9ce002203ad20905466442038d6370013000c1a58f0c80070d2c03383170b8201d4004872f000601c408b81150052137c23086451196232443588b908461acc22686d70b4e173430d818928a617842f182d109a201cca0e8eec8b4f0d2c03385c1022e045401480090e5e01d42308645119621ac21184df0006169ca738d25075e54ecaaa8d2c8b4f0d2c03385c1022e045401480090e5e01d42308645119621ac211844d00064b94afa95551a561486085848da3523d9a230c34b00ce0c5c004800300ea0d142308eab0c9a02ac74a44618a42045c08a802900e20d2c03380090e5e170418b8461091a1b5c1cd86b305ba238469287b288c3148408b834b00ce002439784df0006118422c83af0e9254ec69684551421123629081170696019c004872f022a1364014800308da01d42e094e71a4a478c211862510c621b4432917510a2458c2d38e911d32346c24692b08b4f19ac397834b062e511c2c0829f249a1ea417245218cd60d2c0338117062e00243978071022a00a426f80030b8217340c4842310d222e435986d70ed6185c2f085e3313213460338eff1e1214a49714189889a187430c86f52586178c775411586960d1408a8dcd00ce002403a8317031219346e543b18b1614a4a794189868a02ac00141178006002403a834b00ce0d1418b811701575274bd3829f249901c61a58067068a1a3c75185a500ea0d2c03385c100121cbc1a281150d1e373432388cb10d61a347548689000600a426f84231d5a3aac22691d3237613c400a8ea500e202aa001c1150696019c004872f00ea17041a280030b4a1a24347868d0c8e37347538ea31d522314465807d005245dc4358477084614842648eab09e2539c75280ab88a23472001c34b022a019c004872f0006151c26f81d10e923b8c4c840038696002403a8067068a0c5c1c180031d4e3b741d8864d1d263bd42c596371df2539c693955510c60a7c44691411cfe51dcb1089ac80070d2c08a807500ce1704004872f0c46191c46291772ede0d1418b80ab1ba637340018baa81570d2c03a80670b82002439786230c8e23148a9848b0156659408581893096497c8f884d11cfa626c76d44d18052478c1d6c44d00e506261a5800900ea019c1a28317053e65e4755864d1d29045e751864d1d1d02ae1a5811500ea019c2e080090e5e188c32388cb10d60d1418b8383031219340558749022e0a7c53f41899d463474aaa8eab2c6e3aba055c3170b821cbc3118647119222e435986d7119621ac3e3864d11e6174435b8189053e22341d680ab1a32176469740ab80fa007405584d12aaa176473e44d19dca46c42c58ce8875b1734c1c41898e5e170474783ad266a1344226934c822b47ac08a8547072200e41a5806700121cbc03a85c1068a0c5c0c484d1075a2f6432688cb175e3a8c4359555100a34721d6cbad1d123a4c0018e8e831300e41a282a3241258c453f85ab24b25482001c68f0e5e1704311918b0b4e23cc46288c90ba617548bb88b90d66136436d85f50bee3b1c0008003230a11dc8ad8401075a22dc0c4464d8e5e17043128bd9118a0ece8b68829076513467578ef91d320eac54843b38d1e2f821d8cedd09be3bda08bce9709be3a3a08ac34b001201d43a480670e5e0a9453f404780720a9496740098696002402383911d99011e00482a50696011c6908009007204544158ec908aa3b5208ac047069601d43118ec92b163a748f1866b0e421c0a023c0090216419415291d480130024961834b00121194768400986963b241a58dd1022a3a346908067068a3a8403a84df00120ecc1d8807b0b822ecc5db80e9008e4dd2074c45512f9011e07580e900f61704312801d0d1e48448f193731d3a218c39381b50c9a45b43f0955324061f7445885db008e0d8208ac34b1ba2348400e806700ea170412f81151d92137c004888d053e39ec9268bff1d9a0aa4311807d022e039c0758e0b23c64c7c9b941178f7625f208ac34b07523b24004c34b1ba2348403383451d421a3c5d98bb700ea170418b84df0012555499a8ed526d21144a538eca8013218c43688290f920bf400481153142045c99480e901d61fba03ac34b00ea13444beced52c6e3b42405c2dd012e01ca268c34b00ea0c5c03384d1068a3a84347880b105f3484a7393689017223473d85d91d92008c22a89d10c7a436a03ac4d105120d2c0338345062e) (ReplayFast.packedGroup 6 0x45b462491eb31f902062e1801f022246c41fa824719c233942b390eb0c465f54431916d228221a47f7888d1f56176402181af29020d843fa87a30cde19b40678693010205b60b6816923b1159ebe594ef1fde0a4c2b385f51cb114de29b909f0a6e1eb48549085000600b400f891d0222555443185811c6600e41528805211601143d180770f49201629b87ad00e2516422c8a048b0314dc842802d0f5a42a4aaa886300e25164001801f123a04441a2838309c242942c58581008601147cb908b225a11641ca99688b0332243d18fcf00fa16023d6c5372c6e427a2c0c0ab211d14de00184e50f5a42044ef800309ca41f4001891d005a160429b880509ca41dc4e887ad21021734347801f02220d1437a80ab1f8a189403d921b1f1e118c94649d18006247401685810a6e201427287ad210217344e8868f003e04441a590790c4601f405287f30ba22f7c9b449dfa94e41f23d6c9d1000624740168581100a13943478111068a0d2c83e8537003e1eb483c862300fa4dec0528f8f11061fcca3f85d70916334483b47ad8a6e026400f89df20ee0ebc3a487ad20fd277e02285d701565a7c7e249d18272000a4e6c463140916062c08805ae6a000a2c0cb370b0247ac71445818b8216043128b37123a1a3c001802d003e044403c8e29210200e41c89079010627347c788050fe6138c2e8907f231e0a9408a49cd81064dea4e1c49123f9160600184e500060d2c27184dd178e41f403c8e291f8a41ec904992b10a20a8c2d585ad152100b60018071005a002217ec2d10c3a1602016c0710696000c48e89c305fa27346ce8d5b068a27441d58293005a30c468b8d29078a2eaa4e8c9cd0356345c6ad83ab13be0a4c01c82a51759273618b84e50e5e1a3c0888d51139a0eac89f94a31172364468481a1008d0bf6001807105fa277c27289d08f5b07443d649df9b3a13846e042fd93860bf400180710696277c5d78d171a5253bc6dd8dad053a01f4be187c322ee4464a3f4baf80e22dac4e182fd068a01d490482a33256214490585a90b560b449d094bf2b6a63dc9cc95af0f55277e4e1891d00e2000c1a584e51a52365403c94ef13be2ebc03a9209054664ac18385ab152352fc83749df9b2222dc68449c380e2270a17ec07105fa270e1a589c285fb01c417e800900050bf648e807100060c5c54882fd0e5e13944ef8d0903560a7440b84e31aa2365ca7788b71b21277e00182fd123a139403889df03422ebe4288d51139a44fc0238d9093bf0bf43978a91123a01c4001831709ca01e44e889df1aa22734582c3ab1171277e01c834524120a8cc95807510a216acb1883c7038e4474a5f876911212746038996300050bf6548844d00062474038834506962c144ef844d1b3a170c17e81a110a2356c8a7886310ce45b48ef8c8513a12eb6b1883c314b9214601c82a329f90bf66ce85c300722dac2268111062e13846e08dbb229e218c41482fd0d12214414482932c62356cc828115056a07b48b74851889a453c4368851062e2eac1fb97a70e421324286856297570a9452e4b059a2e06ac14e8d9d0bea356c2e184e126e6370403e94ef1b592a46038834b1a51277e48e807107520eac03a8d5a93a3011c6d6491d80e20d1448e8c3f1522000a48ec9df0006007c4e8891d068a30fc80391eb160a06ac7084b3789ca000a4e8c345187e000c272901c923b0d14001891d13a2407248ec345187e01c4001891d152313946b04a3583420a941af491d868a000c61f891d146a277c64d801f00e20d2c80b84dd202a2a4451a891d068a30fc0018b37350e1594343841d0a5212fc25d98df05c52cde03c81a1160a00e415291d7038e16b48124b058e5e1704708829d212622dc7d880ab20252a4661f80790b021bcc376826d2026041c45b8e10946b0d1480389df80060d144e8c4e5187d24761a28c3f000624742729018923b0d1461f84e3000523861498caa919367c400b97949173510493748b7853a188c03e9227267a5f0a434c2930756020cd3b41af88aa436a0d6c1ad035e06ac72e41ad9c6206b48514805822220cc0059565008a0d5c89690768fdf30c44a9829f1fe502963e4800b00c202923d9c09b00c2002a3d6c72d12d11ea651a8a108e4f1c9c0d781ad1c5d1c9e88a90a08db766fc84b45f794765f2a2fac5c324f1178617184d10589174e10c81ca8b4f1e1c9ce45378b82171c84144d1853e0b92230d0b31fa248b471a4207840e50321fad81d3236138488043f3835e06ac72f418d831a14dc649912080e301c4a7380350696042cbe5824705ba01ac83292650836489429b8c93090d01c6a73807104660a2400183450696475c14f936905f200b4272936b31fa621cb8289de85f3405c86690b7227e3f5a038d4e7166e26940c482f9006a08f42d5955934de659492f8003068a0fcc055810b20ca0a141d48fa300e24d8c86543f39c0a269217cc34b26d1062601a80511021045e86582931fad01c614e8e4b1c2669c472c40099b1e13946bf40038696019c001834500120e6c16e8071072e3b9c26f936b1e26136437686f31e0a649c7738f170b762f4c76b8eb1022e0a24152829f1d360eac1368efb247246dc99a4117b24e3c5c2dd8bd31dae3ac416d82a9022e09b40c485a90b625ecc11e852b304509b629493ad237d06267738d311df6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc272801f005a19acb8383170006247429b8081003e1734016866b00e20d2c7eb920b008d020e2318c8280eb100435d94da80e31cbc2e0868f05260eac31283b311ba1acc36b86170ba26142016c0810a6e247418b802d052618941d980aa805b000c04084e5005a007c18b834b0006247429b8081241658dc023c1131c7500b603c83170006247429b808109c60d2c7ec802d1c02137445b81131faa3f4c29480470aca15ac2c6817b28de46fa023c529003e1bd42e6834506966084d17818d0402174c1d2858f218a14642b1998b1116182462a402da3d6007e0018139008e000c04084dd005a0c5c48e8537003e139403c84e300e200e403a8fd51fb2020c1529631017e030404291c50b5a635c081916e810701c415280470006020426e84e51faa01e40388039010607ec08a408380e200b4001808109ca01e401c906f0b5a08f203ac72f05262c12023c01f00e20d14428992b00ea0a8c16893a10e0500b618b80030102247429b801f0e5e139403c84e300e20d141a590c72f9600b40d081c1008e64ac03a82a31f124474c19956901ae1da452640479fae045c582402d90a2011c08b82f8803f020400184e534de01c448e808100060d2c86a90cb057e49bc41890c30106000c016801f123a04443d88043008a3e7cc5a90b281070d2c86180810006434448e82bf24de20c443a802d219601dc1b081c1010642cc2eb91c930a2188423794312175020e1a280a509e242ec51d8083078e02721b0c0390132461c06042bf8a6e24741d483ab013b01d47ee407180e20274001891d005a14dc04084e521960d8408883450696430c1d890b309e20afa1d8c36109ca434486183b121aa432c00f81112096139c15f43b1b4aa01f4a7790ba857f430c868858b003e28ec28c90d50b160ec485985d7008a01e436b83970de61bb4ac9997f04da3e2485d9605057e01f47cf87b1118221ba1d8c4f108b2145a038c09d000601c404084e5219601e41a5844d1aae434486194950b1613c424b8a3b2b2614521b0c4e51c81027648e80810a6e000c1a58317013a044c2728e3a82271cbc0d5829d102e22dc27283f52f9642dca778fd6813b14dc040872f123a000c1a58317013a044c0d5829d102e22dc2729295263a3f6ca7790b88227139471f409d8a6e02043979a6f123a00b4001834b062e027408984e51c025bc41b083ab1c6e138c6ea88b9076238f21b0ce012de244fa089c72f003e04440d5829d09ba205c27284e31faa3f6408988b71fa5044e3478529014a118408984e733e2132400b85b3090d044e2eb904b27fe01dc43898cd090d029627888c8813b69bc052809c81572314bb040a5862e000c0408537053a1cbc48e81ab11720ea4272868f005a007c0888345053e02ac4468bff0552029402185d92a72452c08987f700ee5c4a052c8b71f31027629b80810e5e69bc48e868f00060d2c18b84e309ca375471e94ef1c6e188c04e88af0fe61fd4c28884b0f6e20cc46e83a92aca1acc1ab86d7014a0d841fc840d07490d860168289111a2ffcab88df4814b0204001834b123a14dcd3784e509c638f46ea94ef1c6e188c04e985107b20204d3785370e5e24743478003069613942718e3d1baa53bc71b862311e602762eb85d91c6a62d46fa40818a6e000c016891d02220d841f980810ace443c73281ab21b2029427084db221a43f429494730ac9020604096370b020d841f9834b03a2436400185371cca06ac016891d02220d1488784db21fa027405294ef031a3fe4bed957707560a4449440a5a1b2399400f90ef00fa029204ec361221e0fcc86c80030a6e39940d5802d003e247408885f5013a0296052886d2aa917d64d2858186c20fcc86c80030a6e39940d5802d0512159c8879a6f08aa0a7c60d4567ac6e02021f9c2a506c2041c1f980810072000c05e808521b233ec8e285ad09b6138487e906f22190fce0838537123a0d844288ff9075628d401c8345017602fc979895886c30d841c8834506c202ac2b380810a6e000c016801f123a0444038834b062e0f0cb1b9a6f07e6162c1d787ab0b022e8c7068e631c920eac31285d728da53ec3448e530a52474c8dd85650ac613cc00b81a10e42455c245884e8b030ebc2c583c3003e04440d585810bea4dcc9088c2d1fee3f9426d807710c6175c7f4955122ea4ff4cf998f28b033f7c85a83ab0c4a01ec922804526dd0f0e149829d1c190d862b38537000600b400f891d068a0d2c1b0874907e600e4c9582a5017a02fc04397db2f7255f21b0c0812c6e159c29b8003005a007c48e8111068a0d8401c992b23ae0a942d499fb2c6202f45d38e67078601dc042918f0f7a0e547d386933216139c2c046938526559a2c0cff720963f921b0c0810b16151cb1b9a6f0a6e000c016801f123a16047318e431c9a1154aaa836110c638348a0888d1bf6010c4bd81af2a72506c50c4581810258dcd378537000600b400f891d03560a7461889a5053e3f7c7fb8fe708aa42622b3c1070006247401685370696020400f83f30a8e0e0c3a2858b2de50fce3a483f303a2159c39989908acf397c14e87ee86c35f548db886881034334883802d00e2020422693412d42033e2e6914881030e0c1a58003123a00b429b808102220fd4be581392faa218c43680cf0f923fbc90594ef1cb243ac14e9492819f) (q (ReplayFast.packedGroup 6 0x1db43a18407054a0a7c5c28b7f173e2e8ca058b7a82270bb45c28b9d16fe2e7c5d182a706761764347825f27962e3a054c289014e01e4203840b0152511414f8113022a33cc5fc8cfb16ce31bc22a95a2822b01e40148115031a06ac6d291ca83570b8419c833b19ee09345b5418d80f25184b7188010ffa36943e391df031a32dc22a8b56831b0b8403e862323165f0cbbb8aab049a64fa08acbf717da2f945fd8b4508aa188cc4a411380f202a414f8289014e101408982dd080e029c20493a7022a322c5fb8cf718da045e39792ec822b102420393a7014e67f404c87650eda1d0c08a8355031a275c62086dd18e1045603c80290816101ca2282e10bb210249d38033022e04545f28c7118c21aa49e5418d880e07c40fb840503960d544ba41178812101c9d380a733fa01e4205944505ee101408a872f17f6316465d8aa1181a0684b59411580f2102c203944500520454b7191e30c462fb208ac079089a113c203840b0216470c8d48051050e2fac31092ec82270a243b28bf919f631bcad1844d1942091ccbc858b325d02a604c80a700f20bdc15380a902260454cfe943718ad045620282dc822700d414481131852322c67b8c6d244e2314272916d17a231245c98c3a822700a4144840b080a044c60f8c2d0e5e042c171866b0c8a232c4358423089a113ca338c248227042c31282e10bb200a4203840908161014171866b0c8647bc74e88c50d121134227916d2b9a519c08b40a981320a9c03c8029014e0bdc3b2876d0e860a2417080a9022604545b18b4916d664fc2ec862509ca478c4798b41048e2d54344868d27de2d6208ac0290512101c2028115185233dc636872f212606841e7411580520b84121877503fe10140d7866b0bc1044e17b87650eda1d0c1448407080a33cc5b38c6f1856115403d83cf03424dca054c02905ee1d943b6874305120b84203840501ce04540548cf319f631bc3dd845519b2194426f8ca1048e53742c596d0815300a49588c2919ee675c63640a780f20b84121876d0eea07fc3b28409080a044c05480a733f60a2414f82470d0a4fdc23185e12dfa627407387430bc604540d5818d183e3074616872f327906ae204840518ae32942288f9a831b170c17080430052101c204807b167a632c9ba87c3021e11448b68117862a317c6248c36822b00a45a48b67327e170c99f40a7814e02a45f18409080a277408a80a905c2090c08b818d08c6091a0c6d89d28a9045e16880410c2601ca08ac0a7015250dc5f14113814e0bb4204840516e62e143e68b7f0226000c1ce4113b3f60a7c5bd83ab05c2101c20499931705029e17682e1080e10242028225014e2e8c5c287cd16fe0ca40548b83069e0d644b98a9b15320f341e88a4111162a8a053d3f70152029c2f9807905c2090c02082250812101c9d3954b10021f1c3fc8829169e0a5c5a68b6b05c2102c20284d916b250841a78b4b06b22a2c4078a9b153e1f4cc5040a7814e02a6b1b8246814f02a4053829718dd029e03c82e1044a102420393a7014e091c8e584510152090c02f804105da17cc205840502262a8455981150a8e162c9638674822b1db420381f103ee10143a081cf12ea17fa089cbbf18b2311c27293eb159a2ec2053c22528aa01e42d98409080e4e9caa588010f8e02a42058113050e029c03d8c2a814f01e48e5954b10021f1c0178065014d044e112835500ee045a054c0790b9600bc11282ed05365054c4b88010f8e044c08a80a906a9045e99481a122bd04563b2876d0536625ca0a874310021f1c2e5802f022a02a603280a8822b07c40fb81cb21a6099a054c225080e102c05380a900ee068414381490b665152089c22505da0a9ccfd4103840a46d4aa9947d18ea2f642ab877b252e4f0c8fb40f98c4a3a72060cc131b6d02ae2f290c8814b1b74a3a409d97ae0952038c8072d95011e001814e805b06b476b8ddb03623c4a00fc01f000643540168047013a02940558289054a5f6c7ee98a7280e0e746cd835706ce01c47cf40ab813a02940c8802d2fb6011c0019235047668bcc53957714161ef2052c003008e029480e890321850296052802d1fba420c0018bee814b011caec9082813b000c841802d1fba011c04e92351c82517c921409d8006011c773908321b20cf48418955054a517a023c0030292011c001802d1fba420c04e901d2fb62fba04ec003242a16b48ac8289007600b47ee8079003e4354a808a0b224e06447cf835706d20272023c003242a43642d69159051200ec0168fdd210601e400f90d5064a4074a808a0b224e3e7c1ab8369008e064404ec0711b3603e4040c2dd08364d9a038c3a928ee20344048875102a48e485d913d091612448e490b2808f000c91f402da196000cc499083003e435401680471b360a7c4469159047608e49af8f9f28be16dc2d5800f2bb20aa414289551b4e4aa4c53866b042e1342023c003312100b60019891089a007c6ab802d19ba3b9a016c003025e0a7c11d82390b52003422484f12185007e001814f053e01c40018cd52106576486c802d003e020480e80472c361bd486540819ee2430a038d63719aa4daa016ccd50059007e66a801f005b58dc786401fac6e000c6408e5703564272001c02d0006007cb1b90ca808f3f741d588b905120a44cab96f0805b2cdc04040038102) (ReplayFast.packedGroup 6 0x1dda100c0790401134603c992088ef01e4930446f80f206f4ce181c30aed0b9e173812f049511b68d9800323f50bde27082f688c31334217c0792c9a1a5a20ac1fb2ce9102e03c8989050d10261059318880f52c41db936112a62b3c52c440580f22b340728c0687f30c8c61f833d1d46347422a8eae86470c8c192806687ef27f448d956b13f50f3650889f50efe044a1e1c0792645047e03c811e87774194b5543b3840657aa199d7111b7107860f083330766078415b83cc876701e40f0833302420d1c63e83f31e361bc41e183b303d607b420d82e32bfe05221d9c07903c20ccc090834718fa0fcc78d862d0de20f0c37a96ed0936057c1d98bcb068e2b34c68433380f21bc41a3921f0caa1c4c19943b386d20d9caf18772866701e41a3812118fa3e4432a8af314d5078603c8347024231f41fb83b306d2078419983c307f21dac17894e1077a0eec3bb8201093619a21fcc0790cfa694491b4333868e048463e83f707660784d088683083a1dac19982e287670d1c1d9841d073d078603c83691506262495282b503c21a0c17843f788360e9a1f9c0790cfa49421e6c079068e0b6ca7f83990836281c73899b105bd0f0e03c826f056e19521d9d1271f2219f43b543b182920e1e1f58363826e04221b0c41510c22ca21a9c1a102923914394806686130044184971e869700a407c432189225192175d44534b109ae14e922680030eac19085c50e6618941fb8849109a45b43ff826b000208ba170c003141608fa125c35300060d420adc00325b104260528ec881d7170ca2e88d6814b029441740e98bba012401785c32aae666c05391cb239a218c31c828f22ea45043fa9165086252a4b5794c9070e0bac0ad883d06c5029602f82e11cd60294226845108aa3b2c7688ed5294e46bc0208108814b3b5c2e180a51ba2484443391df10da1f24431917722ea03a40118bb3176e092c766862300fa51fca478f15231611dc9b980cd0c9e03ac3bd854f030a1c1c0da87e10fce221444c87dd11622354a9392bd09d24ffc33b424b9dae170c0528dd12422219c8ef886d0f92218c8ba916d01d20b84735802308da092c73d888d1d1a554c8da8b3d17b20aa40658651266e1decad982b11d96480c8e488268497092c76a897d1d6a2734c7d424b9dae170c908886522c6218c8a082e1049639aa052ced72faa0b8473580e91dae170c43291630149092e2ec939728ee492475a83570dae000c1d140a5a3d63b54152805f03e2019c75a89f1014a3b2c22c89a281d30b847358ed70b860a24074888d18a647ac0f892351daa019c75a83170dba092c43291630b3a180431e85a31a89092ebea8ed681d339ec07481af04963b520d7c023035d092e73d80e905120b84735805f008e01044f88463141903a6021828905c239ac76b85c301d219ac908886322820d2c75a8adb1daa3b442e682df0552092c231976c8697010c14480e9008e3b54a8682de85c30b8476a955510ca458c22a91cd1dae0d2c1478e8d0512008c07483611cf60acc16f866b1d8e1674356806686c35554432916310c611542e1999b0bb210bcc1486390d4d0d2e17093431da90b861708ed0868b017c4f842f98dfa4132170c68508c60be41708ed285f303a444b42f789be019a123c463097d03a676b80e701d20a2476485c305ee39ac0858d21048e0be4765424780f2042c69080e905920b4c17b8e6b1dae3b242e1828905a2039cad98e7b29ee113422a8ed1021a03ecc228ed53132178ccef86ef0dd256bc1239a7485f31144b4542f79d920b4408582f71a4103a61688ec90216348407482f78212041c6e88ed70b86039c17b93751f8e223473d80432cf50bde0738ed7000a59ea084c44d08aa114476a96451d9503a603c81071ba2042c69080fb021a1d147648ed71cd60a6c17b844d08aa11440748ed51d963b4475a85e32b5e040c100832d06aa3a34c998a450212089caed42f79dae041c6e88e6b312e3b22176d5d112c90b86d18806685830b6c3a282de857f0afc1608f53053642aa160c297053a3e0a15fcdf1292e3992151c3c31ff20a44732426780ca1f6c3e88f552729093610592c9272909262019a2a848f19fcb7641ff8bb2271a0fbd321054d07c6001923483c301e41609ab28357272c0d581e1143215844ad8f9c8357272c0d592351c8d0786d4d81ad908227da0d5c2d5143606ac0f082c7137e0a8415282d5016a0a240f881ac83c30b5450d82c7137e19442b08a1f0ef648c41c1879f016a247c10c8a1d03ee1aac10581e130aa5edc286812f13c9078603c80b50ac2287c50b85710a9a078450a84a130be14342cd81c131ee5bbc00a80552a7e32c428241f7943a158450f8a1b140a0bccb9588d311ce572a0f8c561143e48c41cd839913961ac41eb813d13da533403341ad8ac2287c918891f035a0e6c4e586b1027a07c4502807300ca363a0f8c07924620e6c22697a1141e66820d6c561143e28740d6844d0d563d6a0d6ca1d1436046450241ab816a247c50c81ab143e026416389bf0aa2506a0d5c0b5123e02642b08793143247e41638a17137e1524a0d418d84320e7208ac6dd00cd044e2cf95308207172c014822b10021ff48ef87c70ff245b4ae4810318e902a61249552814f16f49b64079b3f60a24053807905c202a43e6811516e600bc08941158eca))) (q (ReplayFast.packedGroup 6 0x15d42b98b2918ee302c2eb9171008a21dc622881b053e000c62e8c231892189403d947d186a1fc400583a90d12043c1894b2988b2320a439c44d019e21cc594846308b211946488c7734de32345a9857322e23114605887710062c145f491591776000c62e829d067a266a59bc7b918b92ca64398c829637413c9334b058536556a439c44d0052282c5828a0919be3274439848c9413282c504844d019e171cbc48b1b1972139426f8bd519d6023e09185290b1667c404785630aca13d47e14b1b8b8e5e24014848d10c645d46058c97162a137c64f4b158ae215bc294858b16492c165058029089a2c142318465194633d45b2848d23322b6a582ca09089a033c2e397890aea15c42b7978b196614a458d84a11649282e504844d019e171cbc48459019e15d42b8978b196614a42488b1a94131134067802909b2333c246886322ea282464c8459198128262268c0b15b6332c2338b5a938714b423b489f8b1e20cc93484f30a5613822bdc1b118b90e2e2bd8a0b0a5e5e6c29585ef071521fe22c84f1064121ce8cc8c0a8723308c63d8c5d0722227a238c50f0f2e61da216c4df09ca2f32067c0cf19f90e468d39784819f033c2168873197a32542388bfd07222e94014848d10ce170c5ee8c2f052a1f146394873819e11c45fe8c950b865e24bb78ba510fe219c8a7810704ca019a067c42d08e22ff422680cf19f221cc5b68455192921ce226842d08e228245fe462fa8fe454478a442d995a10b43178cf9089e3252317ccad085a561c5b68451192913b6014848c885b10b45b694e719c910b62388bfd0aea15cc022842d10e621fc2768ba52ede0e4465e44ed8aea15cc022842d22ea218c00e8c95091b170c211447188e232542468cad08a213b456d448d891a2e9464a9897091a2e942ba862f160a32f2317c471192a115467c85e319ca113424883af088633bc27884d319a5123664a8471091a1fe48ba91772ede32f40838adb195a270c248862f162a113422a83210972339467c84f70b012c5664a96e109192b6e2ba8573008a1144216448d88e200842e28adb045511c65b6810b16da11c45d28c952b0e33e4a0a87f9100245dc435976b2aae32f4226844f091a32b2024c5d70aea15cc024822b2a2a10ca582cf0728fd11c664a8471197a022c7b38cad00620404c6c8adb054231cc61783ad0c4a00bc2e285750ae6108cb7191e310c60f5c8b6917534ee00142164471806204042ba85710ae6188c238887d22ee21c44319557089a5d048d18cad007e013c21985dd18312b6e14c8c72959f4a9c16397be87174eec1c5437186ee0dc402041fd8d0e19fc2c782d10b262b3c58282cb15b607ec27e84ff03f92c165d380bf3292182256dc59f15b61824b0886fc95b715742968ba90c252b3e26484cd0aba51420b9c06508124c4c0b94ab393ba089c3134aab895a01ca553c467097d2a8e1c196e52dee1b2cba54a9fa7824b84adb44c7842e145c37093bb098e064c23b4a9b9ed23d8224ac53f092a699254cc7692aea4bc22c6ca83088616340c8923289d760f4275952695230844b944a8ba4620b8a4a2cb0b15ea2c544a28a6d019a1dfc1f38aa689b73b4484884db20f92a0e2bb844494d7019410588a5114e1f5c3e7817914b3078c2044a4d8aee494a522c82b06a9290e31e94de8c970b244f8422f8b8a08bc3fe91df0c8a192c32346a98b2e1aa2520c44d0c3919a616a900084db07cc334413f8ef604fa03cc07904d928d603c90d6936301e44d842fd80f20bf2262c0790989020603c8080941f01e4ace4a0d80f24b42505c079181d281e03c95fe93f701e482349f580f2301a4f2c079334d277e03c903093a301e49f3461580f21852036c07900d9273603c8ccc938f01e483a43e180f20f824c8c0791c2d262603c8988912301e4448498f80f24b1244dc079113525f603c8fb492f701e499c497380f246fa4b2c0793411236603c88d892b301e4b66495580f23eb248ec07934fd23c603c8a8291bb01e44c748d780f26a4a3a9c0790ea5234e03c9994919701e47e4438b80f20e2a464c0791ed9151603c8544918301e479348b980f2645245bc07914d522be03c993690eb01e4738486f80f269a22f8c0790be121a603c8e0690c301e4c00484f80f26672426c07931091c0603c8700909701e4b97484980f236aa41ec079349920ce03c90ce906301e4d1b482f80f26732413c0792779205603c99c6901f01e4774480980f2672a403c0791d65201603c8f788fff01e4928465580f219523f9c0792d911fbe03c994c8fcf01e4b7747db80f263da3e9c0791c451f3603c90be8f8701e4ca547bb80f255ea3dbc0792b591eb603c95f28eef01e4cf9477580f2647a3b6c07933b518ae03c862a8ecb01e4cfb474180f264ea37ec079148515ee03c857a8d6701e4cb646a980f26382353c07932311a6603c95928d2f01e4ca2469380f262ca06ac07901a91a3603c98f88ceb01e4c6b457780f215da334c07926cd190e03c97368c2f01e49be461380f254d2304c07919610fee03c83fa8bff01e48c945f580f22d422e8c079191d172e03c96b88b4701e4a99459f80f259da2c7c0790d2d163603c97388b0301e491b456780f21a622a7c0792769066e03c819a8a9b01e4912454980f223c229bc079243d141603c922089d301e48c044e180f2) (q (ReplayFast.packedGroup 6 0x13268ed971e8483132c12084c88a5301349c744c58d26096a1fac49904010bdec0e83f505ee3c2223cd8e30e8111ce89789a488d30ea4bcd4433b1e2168a216c037017910ae6f784b287530b6c332839c81db24dc56280ed158d0e4646e8c2685b30404a8b422b851e556a0f3c059002a00dc0de81c30fa507968d296ab03ca4e3a0edc03702464bfc3a580bc819f008411540a5a46227da041d3bb19a2466a024cc650b221382015c049019e00ac04180a503ce2e2c6488c8709c613546418bbb18fe09945f481db0ff25dea0edd17522ee076cbb78c7a83b7048c01b98d9305621fc3a58c7703b630220f3c0a5010600ac02480cf09be1364216978b19d62e6c662826517ea0b643fc917522ee2b6cbb781e7193d0b669148c6a83cf21fc65a40a5814a2d4c0158c8700922e2c04180cf09c613546418bbb03ce31fa052c0830056033c05284df09b210b4bc58b61198a079ea1e979f03cb01340258ef2814b033c015804909be2e6a041c02b0092020c02480cf09be041c5cd4083820e2e2a015c0a5190602946488083019e162c0f28c5d0e5e041c01581e705320a4c5f4992b184500ae06780a5010605cc5dd82a1054a2fa401584dd0722131463f41e78ae215bc540855f15090796052808302e62eec06781e500722fa40f387f922ee137463f84c518f65e1461182a106bd079e04180cf11560a241af41e58b1615b439080a50106033c64885c10aea15c40f28c7b0c46079c03b808508f245dc4628107017e0a24320866b02f630ca0f3d45b01050796052808302e62eec06784c509ba31fa052c083014a05ce0e4811e814b05cc04181e703ca0b641d780a5168611445de42d9810605cc0f2858b019e0b641d484e517810ea62b9856f2ede1364590887d09ca21c45a18bc515b65e6216cc1e503ce1134a4a8bd516d2114422a8ca719ea12642f195af0fb6041c0678ba927d6137466741e583ce11340f241e783ce040451a41e78b1615bc16c81e708b22c3a16cc0cf09b20b6427284c517890b6606785c709ca2d0c5e0847315b5079e06784e517790796080806c82e7020c06784d909ca3304b698bc8810701245c5808316e2029627280ce81070124041854d1729020e02480a501062e42052c049170e15c42b7852929de338c5da93ad16fa0f145c0858f07561644575408380922e84311976f10fa45dc43888c500922e8406784d9172a2e642c5808316ea2e1c91381e5052613c45be8b8d111a076c5bc408380922e840679777170d0126067804901060294bc58c86814b020c1d480cf014a320c2728bc9024605cc01485c10aea079c2c882d922a632cc29493ad0c110b663978c6683cf17042ba85710ade2c9466b8cb328fe220c3e4915328521c849a74173853a319a052cc8309b23302041c0cf0752170404182d9085602940b9858b0ae215bc5968b252262520a0b9c58b0aea079458a84f118f631dca3f915310fa0a5414d887118462fa40ed888d1811029604182d90856162c06783a90b8215d426c84e503ca079c2198b1502e62f048a9829d014910ce2c58c990ade2c3c228844f16b611a466541e78aea0ebc2788caf22a60a7463141e58ae615bc59041db8aea15ccaeb4173819e139404182d90856162c25a942309e2162c58a8173093e05ec2b78b2c82e7162c28f81db03ca079c2b780fb0936227c3c68b1902e6253a215c049019e0ea42e08083190e10b426c8cc50856539c5b0442b885600a4bc48423196a218c344917515b6327a16cc049019e0ea439782d918d510ae2288455193e339c34289cc85b3162c06783a90e5e1c8404194950ac60b6429483af092614bca11858b0ade4eec28f94850d3217fc2708799161e15e481b42d98e42162c2b6948d0ac6020ca4a85730ade10ac590904305b213d44fd8a07097d10aea738083292a1264390858b0ada52342b180cf07521cbca12948b08561c6438a85e32b5e205450384bf0c1a63a2215c083292a1264390858b0ada523406783a90e5e522c3ae942309f22054100992f1a52236c10c8c5d07061154cb44049819e137c26a84e30856012463f442b89be320a024c3a9019e1cb404180490ae615bc63b8bbb09e252dc59083b71645012639685750ae215bc5dd804917d215ec2ac889d22ea45dc215947f18f510ae091842b29ce2d4a215c0450aea15cc8e48433191a177460490330cf61a0440340498e5a0a6c01387590aea076c0f3857300923234b1b8c45066a479c97687f90ffa16842d2917523be172421584330c8a00140228605282d012614d80270b8215cc0248c090fe24ffca718b528fe3009c43b8803166d0ea66488cdf019e020c1d48ca70a9a333c27884df284633aa344c4f10922111459a8f7b0b2e15da2a6c4d9019d0ea606783a909b2333a1d4c3a908a22da408580cf01061a2467584e517aa5e7c9c78033286607142a6468989be033a1d4c0cf0b8e020cbc484d91972333c1d484df19d50ea62b8856f0b1614a458b40838106324466f8463141233d2041c3a901060ea422d8463193a1134014848d10c645d41d4846708c62b6c5af43a9889a0ea4646802914161234651886322ea2b6c5b2846519b50ea622683a90052282c2468a092efe218a1d4c3a916a6119464143a98d120ea45828be88d1311343fc917518162ca463b43a9803a033c2e08873089a) (ReplayFast.packedGroup 6 0x4b413c91a32bd109e60f3812d08d60b44d0641e7824a0b445d3879504f21bd40f397810b1638b433f87c309ad079e0928279025a0f34288867f05a238b491a95c70dda1bd45d387950d321f0c0f382cf075211a4282860683cf1e5491a82d1174e601416d9831013a48042f89a891c06158c6138ac103cd0f36092923504f20b4409695c70dda1bd405f98050f2a12d486e98ff017a00dc1e6917d093e02745f985f13512158a1e6c6ed0dea1e542a1982507520b3c04e427985a26834c0280412dae1a141e641258d0a049413c97d7079b0b44c02879508f268340204279824a1a14165879504f20fdc02042798d0a0a942e783cd05960a8433f812505a201cc232974b0d8e48f4c2680310f2a0b44c77863504f2481c1f0954724ca1f0a1e6c12505a2128c20792a283fb127c8be85ea824b049408f81fd215e670ca7c81c902821a14144839b05ba000c1cb8383062e136c7ae811f03921e5436b866b079a113425185110ad6351c7bf932b045115ae0e488332cce37aa1e6c11f156e072409687950ad6145c1e690ad296e195e54c88328ad7143c34443cd825e2b5c1e644db8f2a1bdcbc186c51e89049634280030b9e07f412580030cfe1e5435982a10d0a0b2c1cb812d05a204945d4945104aa0c54c2e9a8931e215ac37682f6824b0e5c0fe82a104963ccc33f8685025a1e54168812526ca0c14c129a35207a135a092c1fd0542000c1cb8b130f2a04b40fe82cb072e19fc12585d1002a049405882a11e6602dc416843f0a2e508c10d962a887f128c4e384d683fb1a141688ba7072e60140fe843f0a22059c78780030b9e1bb43ca839b025a19fc3e184db31e206aa26dc2db1e1e02fc15c87db09ad10fe0fe839b05ba04b423541fd8f2a0b4405f8003072e10fc253865727a23fb40fe84da8caf0b445d398050f2a162c287867f02ce1f0c78784d6887f1e5416880bf300a0e6c09684b521ba63fc16d99c322fa038c21f86ed0d321edc664853509ad10fe00185cf0dee654c488885e887b094452f440f8d0a1a1c16583f78df2638c36599b883cb598c50240e585a212b41fb80e5017e0b5478040e581ca0a9407280b701620b541fb81e509461164096840f05963caccd582f7087a271a207c0e505aa0fdc09683a681cb0fdc0f883f7095a03941678f0081cb0fdc343867f03ca12b42518459025a103c168980501ca112c2d7950308e5039616d841b05a260140728ba7013210fc10093ab02fa50048978a3f0a030e54ade443f8a0210fcb87440f87ee56cc343867f05a22e9c0f284ad0946116422e812d010a022404387bd083607342cf8501081e10fe0b283a331ea06aa207ce550d020e5419389ca87ef117402084592f7a27c20f2c45908ba0b4401b81e500820fdcbde80bc87ef0b441fb97bd017d0fde05889f083cb128c22c811f038600dc16881e529a602f4165840483cb0b4413281c30392113418b846f068e0224045859f03ca44bc79441e589fa37aa096c2d103ca1164251812d1752103a096c1e50946116409681c3037a092460841e79fe226920f2c2d10f2a04b40f281e707ee10fc0e181bd0cae0104977922309f20fd232bc2d10cae38b45d38f0f072e3e9a32bc03705aa02c4bde846f2a8a0e7221fc11f02590fde342879505a204b437b81e78d8e1f7c0f38ba88357174412541a7b3ea28145938f4d2daa21041fb8a02825b1e5416881a70022005c00a8ba705b20b540d584590fbe0a94bde8041025a092cb14839c825b116400a95412f7a0104ae386850f2a04b443987df09c267e4224979b2f02181a0d5c1a705b20b445d3801500221e543429669054a173c37b97830d8e1f7c93a8f1e834f1a140d581a70f2a1fc40d581a70946103e9978c10834f069c3ca84590ec6103cd4394950382071c24c942309f20802207c1a703561164aa087950fbe0b4416c840f2ac21d2421f841b05aa02fc5f986570e02135a21fc1a703561164aa087950fbe0b6420795612b8e13843f688710f2a10fc1ce870b0b4633b23f6c76325de17bcc1a95c72f02030cbcd86078ac6135a207c7950fbe181c92986f50ffe4fa4ad780412382232a0d3c6850fda1e540d587df0df21e540d587ed2a82206c3ef8099072e000c89685cf034e092c2078873887e21c628b84a70889206e342879503561fb43f8c7df0ded136ea278cf109b60a644d247ed8356116c22c84a3095a4cbca5683830736685a0d5c05905a22ea402a87db0f2a014402d804103561fb49e8980505aa01041cb992c83570b4402c805500a2016c5d487db008206ac3f6c05b00a21e5437a84590e92195cbc086888caf116428b8597094e5edc2c6440f8cae103a3f1d7bd00811f7e3b386c912391f7668a8d010532341a294c04b093d02e68d48529271e012c05c47d3833e08022a1c4e12f361eda29cc8070f8618242a184f30a711d66487894d12911056285849908291cb67ef8fd509ba3a3a391c4af012d1a26b5184b48d030da44f8467ba4ba0962332c2b504fd191689b97468c83032c3e0460d892e110a302c441087a12d2124c577265d00ae015824880eb00ac03a416d805605b22eec02b1e71172601587228b8f00ac3ef45a580561f8a2d0c02b2b4915ee01592fc8aeb00ac459457380561fb20f4c02b03d115c601587dc8adf00ac45a4559805622c22a6c7cb14c9)))) (q (q (ReplayFast.packedGroup 6 0x39a40678dcf1d82041c75a82992396113444b8ebe80db3b040678dcf020201bc761846700d901be0678dcf0be6040423484c1054a01ba08bc45d0a41033e0678d1f2b0e033c68f83c11cd23ad414e80291d823b0c08b844d089e3ae475f85211d7601f4311943f08ea122c08597c10cd6563208bc3c11cd23ad414e91ca819f3b0408b8ebb019e114475c83af1d7d033e1e08e6900be033a08bc3c11d6a188c7348067065a045a1e0ceb5053a00a4760843f1a3e561c76184c7091a10cc433890723be019c1a8872f23160f0451c443f9d6a0a7401485c300be10fc2d38ec30b9a1a1430e86192dfe677c2f18eb908a2123421988671056053c1e187c5001e3a2c1a883bd0509169e14e8029098e10cc4d144dba36a4774aa944c19d8600c4ba093e51d72113c26044c788aa113c68f81891d71033e2e18d1f242221b44018eb50532033a260cec51cf23b0c0748e6888d3119475f422b88aa008c2469311045510fe2268eb71f823b14246886723be3ad421f876300ce0d44913862314720f04a08443f889a3adc7e08ec5091a218c8a088670b8610cc4f88d1f1b9e1f14745888d1cf2010421f82a9058110fea4084631d8510ce14482a5053e3b1475a8dcf1d1610562e18f86881f171406743f784324e1a1f0c2991d690f066718eba86e30c5cce8426d8bc6614a0b0c029004600bc680406b8706447c1c1806b0d0a0dd4ab083832ff25b92035c38300d60584168826506a21d8a0b0c38323825fe434283c1304200ec0f682d104da0dc4ab0816087830e0c8e097f9044e058628c8c430a3501ae1c191c12ff20a941e0806b02c2089c1e6d64f0a310f061c1803b04626084559406b853e0a94168806b05960e0c1c58041078209643b3923306fa6974297912287830b2c02086870cf50ea63c5877d16110e2e1c1838b007a02ce40f9906807b0e2c1c19907007a0e0cb998efd05ca042c8dc403d87160e0c01e83a90d4900f61e0821707161e341c197331dfa158408582db13e2677c06b94790e921d0c0bd88910a2e0f3481983e1098e02cc860816509223f0c01e43e1870664c44ee43cd87065ccc77e8ddf2b9e1d6c4ee8cc732610f061c197331dfa0b921d4c78d0ac264ba1c5c3832e665b92059c1c1016602bc8998674871300340098f77260d0c260ac820b00ca130217ac53512e50aae085904484f309bc17241778f0a05da122c785019a2a42117d55913e1079ec71975e834f1e1c2d381df036504b6025804d106104a61c489da81db59bcc3a40d98eea5f2a04bc097095203b204bc5df05a25bf40948107025a3c6c97c80d9012e042c53189f0825b025cb8a80d98252041c04b85df05a25bf43b0876f021617cc14480d9189e125c0bd86fb070665a4cc798d52d425664ae2872f26aa069a094c12901db03640764129812e5c5424b86670952197c2ef82d1051258dc083809701f60434b7e876f025205ecc22812d0bd202ac1b9949f081504b608585f31e060c5c0969a9f33c6663a096d96920ae3d041e093550259069e19d812d845e2bfa094c09731a9049627a851681db269416885df1e365bf496f40d985a20b24b2a403d8d96036401e800d00260494983971f22fa0b44819989d01da0b047f18355062503b608680c0807b0b44076803d20665bfcae793e92fe103b625486cb01da1d842ef866704b264a437d40ed89525fc407693e930ee059427884d729064d2c50340d98952036416899df313a1b2c0088017002a09141849307278e5c7c0f5821712064bd433380ed09c2606ca61871e81db0b44365875d0ec21bbc3cb83c3096a5fc42f186190b9a00f40768125802650ea076d3e905920aaa070c795024a079c34282d5025230541d482790252079c16a82a50d0a049409682d101320b7407084b50a1e28146ab87ab2cc61cbca9180ec81c3129c09486ed03ce0b541d4827907060a94150867f0d0a0b2c092812d0f2a0b442e7838b05ea1fbc24f81fb01c20e741e6982531e20e0432a8903082a069a1e6c2591eae0d9c2d7911685eb0e2c0f382a50d0a173c096867f31fe04a437682d505ba09e415082cb051204943ca82d118a217c417a83cd006e5cfc0e181bd267612544fa43cd8cd6309c55c8d570f563494b318d3f1aa618948de438b83ce0a9434285cf0cfe129c0948699075209e43ca85630e320e2ca1143a984f204a41c181e705aa0a94150867f0d0a0b2c1448125025a1e54168866b0e4261843a4871128de547403681730b161fbca4a8f5d0b9e127cc2380e104aa0d9c6138aad1aae1eac6928d3f2832354a13cc4a30252079c16a82a50cfe0b2c09282d104f22ea4b9f9a33095a0e0c3ca82d10446237461399f484f3128c09481e705aa19fc342812d0752623434c8278875312b4094838303ce0b5415282a10cfe1a14092812d0f2a173c78f839d0752005456699f5184e0d9c21943a983ce02c405b82d1024a0b5409482a5073a44cc25182cb26961f9c30981c30752309c48a43a983ce0b2c16884a3016202dc09282d502520e74899934b0c26070c1508f71087d09e616e846a8253079c150868504f252b4362923d024a1b2c09482d5054a04b416883a9089a0a24235803100d6277478c90491e860c9cb7143a98d0a09e4a5686c703ce0b2c365825705a24a8a13cc1e705a24fe4207804083cf1a140f382d1300a) (q (ReplayFast.packedGroup 6 0x10260d8895e863b1a1c17242cd8efa184c16687450c0e244a166c613063a0b34489832f85a20b02166c2cd12250c76309877d00ca4f3c98794b51142229c04c8953107e1f3c20481df03c6567c097831d065e629c9ea899e8c271df418b86132706181a309c3172706184cbaa89a08c274a6c53382d11255181e53593ce8c0744d400c9865088254dc24f45f18b6216b412c99608bd72724a6795b90211178e8c486331009169e00189068b47042c25182de8ae749c404481bd0386476c00c9905056a13a229ad95134b904b62328033025a470a294d5870d491236956847d277e3e0223ec2991bd901460288528875b00ec1d644158bc6169a1d6c00326750dde2b98823055d0d160e88d1112bd0cc634c851885b307b40fd912313c905760a495bb00d903f64b5814900d903ae3af87670ede4ea42d140e986620cbc033404fa0d20d1482480fd02ba35d416c80e930963d0c017804f02160b7c15482b31f7e603c1bb80312346636422680eb20b50dde07e815d1aea0b64074984b02160d1416f82b3301e3efc15490690c06419c8248f43005e3884aa9916d23550d16168815d1aea0b64074804f0d0a1a1c4be83770062661c16884a3095a0d121bbc0e902ba35d402782d901fa612c342868712fa41a4168866b20923d0c017974123865a5425184ad068a03d4c6c980f1f763a721a2c0fd02ba35d416c984b2fc6250a074c3451e8605746ba958720ce41a47c58377089a117482480e920a50dde0ae8d75021614d21a2c2d902ba35d407e984a85b30d147a1815d1aea0b6401880ff20d217141bb866b20921054ba086852d2a543c2f842d982ba35d4085903b02ba35d416c83ad0bd50b661bb866b091a0d147a1847d20d2171471080270c0e17c4be0862320b60b648c4460782ba49b46ba45f1a0ce0d147a182891f16526ca5c45eb868a3d0c144815d1aea00cccad8ad28a6b05740398d74891b0574ac38d7488fb05746ba810b1f7e11f471090690c4a0d14be08f4288fb19ac1bb434582ba35d4ac3906902ba35d407e818923ae388482496950b8600a4246834510ce0a242f8437786ee11340ae8d750972561c16cd049082a122c14490672d2a124482d906902ba35d40c48f43287e51fc16c8e2086ef11f40ae8d7506ee12849614377a092105423e828902ba35d425c846720d241c41bb84230c4621b48f187c90a6a3efc14f82a115a6388481d83ef285114d68248415051203ac1548a8a86ef11f482485350b861054211886723be21948b1886322ea0a240ae8d75189a416c2f584b92312119c22e8fbf20ce414c3128bd90bae19b43fa83770c0117ae0ae8d7501fa122c24884a120a653647c5977d009e419c179879712f914d62e184150846219c8ef8289162251ac78a8fbf20b612848c44415805200bc20a447d82ba35d4553906920ce03f482485bd137a5a54144847d23ae0a7c7108fbf207600a47c3447d82ba35d455389bd2d2a14d220ace21054a3d0a1a2c29f1f7d05761a29067082a47ac02f91d102ba0d14833841523d64cb220ac47d082a017c0ae932c882b017c31f906900be27c4710801d00be0a7c0ae8fbf20761054824434580be05742f59049068a0a2483485b90046555443382a5053e38847df85f18f8a40ea2f5c345051241a47a1955b100221acbea90488bbf0394235453585124cb223ec05f0c7d0dde35a87050d461de42ac956282bb11344f88d75209211440ae87e320a5057607e845108aa414cb06906681bb638c38c871530e5036602b975902ba059423e80d906ee03748c8876b32d50dde02b931681b311f402b931700ae5d648c880d908e20ddc0ae80dd23226274cb540d986ee03740fd81ed0a6a059428b80d90b5a5df229ac0572eb10dde23e80dd00ae46442f292f504b60ddc1b998a5058e0d442f2805704b6057423e919101ba01b429a8139157625dcd1a982088fb1a1423e91912b0e27c223ec5e52322037402b846304b662740b2815d32d50376342805725ea179412d81652976464406e89f10b4e331c1b982a9293214d4ad384630b5a496c23e8037020e63648f482e488fb378423e834f148d037602b9499023a07ec0f680dd054e68d4469447d9e825a9470d905711be3ee426c8fbc8093128402440dda322015c97a82cb0b9a4a042ef85e504b60ddc37d9033314a0b2408e803b003252648eb98c906e6059415d845b0976037423e85b5296e25ba2efc05725ea0b2c6b445a788be56ba29ed4a11a7114d62f2805704b60dcc8c89129062e015c2f2825b06e646449488f308a671dcc04845218dde1ba42a145078f0a1dfc59d4503890e332429a853d2439131e07f89d2898317fc30d4475943a11a63e589f6825704acb164311861a2a341884391862e0e44196444f883a1e8221fc35504961eb41b4831488670a3cc8b43e1b3ba0e9a18dc33506350f0687f91010b822dba115c6970326213a080c5070a06058cd5140cf8a5614cc2818577354501be08398d880db3adc76285c3019e373c0368d1f1f8201bc7618455091a21b4433880323be0f047348101011602241158ebb1d1619ac8f282931d6908ae0368fc11a3e01bc7618455091a218c8bb8ec1019e373c03b808b01123aec7458fbb08ea08ac2458e69020e0a9425d858b13e10f061f094ea8203033c8bf8dce80df033c6e791eb0d0a) (ReplayFast.packedGroup 6 0xe54c9182c0845302bc05882e483b300040588021039203dea928c42800302c405782650112070c0de84c7004207240d080372a12000206ad3d901c212fa01fc1e134bd00068978ebd1b7235046da8d651aaa00046c3402181aa008407083cc804303540e1803701ee146c28c8405004227d40a5803f074e0b1c2509612807f03dc01094d3006e101405e402181ee101406a851b089a146401b838308b2118c2ca8465094215ac24a97a9004202f4c858f0e804300dcb3497a904ca484c0a083170ac207240de812f051202c4d1a953d007e287c0108a1d03b21de46c98d470d5608b49f980cd144100869098a1d1a8e08a43fc8d931efe1aac010822d321e21ec56c820b273e3f9465481870b8d125607b840505ca03dc20280d50a36118c0e48519006e59a42ca84a10ad609942e79509037a02c4a7c953d074a6544b14440581aa28b207bc10701ed076e22c8499097103de37a826501ee173c05886ed0de600dca8480d5080a144c25c81db028253e423798650e56195c26541db81ee101428981c303921bcc25c81bd0dea09942e780b1156e1bb401b950901aa0e0c99d89f5159a54ac24a80e3093a09dc12c81da893b00dca8480f7080a144c0e181c909721bd413285cf267654ac34c89f5037a02c424a8acd156e210c9194405837a070c37a826501ee173c0588ab70dda1bcc01b950901aa07241c1851710e611bc2bb933b13ea1274b469a65088e101419888f92465127621b849d2a56038c13b859d0ce921ce06a86f504ca03dc2e780b10dda1bcc01b9509039212ec439814129f261943958833092637aa395d52b0e5660942a1487381ee03540de81c3097602c455b86ed0de600dca8481c907064cec4fa8acd092a038c33a88438542630a33acf5703b758a442140f781aa00dc71680bd1e1e0e5cc8540d5806e076c0e480f7226a022406a94c5156e269471c8ff081ef076c0de86751e1d03560ed81c3006e03544fa81fb01ee3c3a06ac50d0ac2143c0ed81c9038604bc06a80af2352167c27c84f502ca58dc8568ad481ab06f401b913501aa670a0edc1bd038600dcc2f80b5040221f4a8381db10fe143c448814130ca21cc43b84b891230e8cd139359277521fe43e80b5097e541c43e82d510ed076ec2f887d038606f410080370246619425a80b130be541c05a81db038606f410080370246619443e850f10e62ac243ec0370a1a02d40e181bd30be080444882d510fa21fa448c0372a1214441d381410e96613a43fc0372a12144428680b5038606f4c2f820105aa0b1ccda83a3028231e243ec12318f121de07083a729f22ac2439c2d5097121c66d78d94862b0c54125483186460cac3b18e3286570c8c19581088c9b1e4c8fc459d9bd668621e5c9cb13da28644fb83cb25c11496192864c81f3512c027402380461e3c390800300820a042f987bd320e3e94c2c80f90e1a149450e86dd0822649470682a308aa607a292cd091a2e3434272926919fd008e001804100460b3c29297f92b2e48c46f340f98be6637450e40238f7a000c16d80410572197414080230dba17ccd3780410cd628743ca86f92eba638cbaf86c708f219248968d0b0b3a22fc8ef80f91c8238047149a1b11c103e600a84df10e220cc4188e50804719ac7218d171cca38cc70682a308aa008c07c48718f863752432c29d18051ef633f82d1007202f40428e2b300a4d2cb34876300060384bfc8265238a0b6c3de85a904b6092c9a2821b32dd0e261c493c68ee31a7c12542f98f1e0be2161c771058511f623e96ba90bf0e34ae9484f83e626c23d6c75d0f591e860f987a0904703a474f40938c56024a27ec0ff222107d60fa8e72824f049c27e45078f12141a306c4af012d179e2f3860c8ccb0234332403d85a200f2117c047045d207e2e692809037000c3b1477f83ea1dfa366c5ad0d99184e16886128607000c181480fa8de05ec3a4889f0a32142c22f87430b9e54ba260c46309811ffecff880e8feb2bbc17247f18a1a3b623f6c29327611f9e14a90928f8b0a4c3e247e383ea23022e4c66f0b911f7e20d91688f9b103458142c385861f323eec31b33dd1eb63b488908f43063c969478b92b255da0fcc62b03f11c0638084d08eff07ac45c477d941e092a27ec4fd32865cf23b9cb3314f9044e0ac81128e3f2984b754715a8de59aa37dc2b7050a1c3c270424d80ca5fbc0f1824c8ddf5d6c4e446e9816e53e40e189f484130fc410485550c7a290c3aa95dc8d4f064417f88f88d031a044af44ab92be052425546a38f264e2c9ad87428d03052434045a38e6644aa2c8d8ff097514a671c96f2895739140364297aa2237ca056c7dd015a0a6c14b8d8c8777124425a84ab18ca164c2c885770d4d0bae07f83ba85bb18b4318853682c316a42d7825326f104a609489e8828b24cc5398a8714ae2a22028c7430ad90096012816126aa451c69e404b82164992012d4e70a520094181804b2976199c07182c5021649ec16e814510de014416393312499012e01283030036168c085927b05ba5d040a2886f00960134998821905d60a9a2d1c10b0b4601ca344d81114c900966e4956f1bca009473646598cba196432d96872cf11a06722810883ab003c00994d303a9111e22385110895197e36593068c6b0564c08461b885e133a30cd6130a9d184e32e865b2c25))) (q (ReplayFast.packedGroup 6 0x8040bd819f0e220f821bec5e511160b1cafe92f522f2212400a805708364dfa178c2c7072a45e206cc5ad0b560df406c964b30e6189a05dc5cd0022005c00a92f529320b2405d82a683ef1c4cc3097ff0c3a1d240bd938b35061734445845b03ee0bc4164810d332203020fbc5cd0b56041c8c184bb03ee07f21cfc61d046b0b2411a41ab83560e7a2b5c24b087e0c042cf87d28aaf0e543be45498a26620a295da7911110316062939c8a0b13dc81644e79c4a135a271c2a705bd13361a38654852f378c14b8e2e89974d842c6433789e20cda261c001233d113e379844e893f4c743d58d2509ca138cb4887ab32c6349224ac7293272019a039c0731d7a1d3c8768d1280370e6c00d43638836088a174c3ef06c508d6c308749112e5f3a04ec88b111101e671380258e921e34070867f0d0a02cc01282d505963e9438699d500f251bc2b084b50abe1e3428b809d0fc6072c934850b277607be427839d3512000c2e7409d8ac2653c24c844109f24c94cfc8201046a4d2a03cc07328de158425a855f0cfe07b40f781c50a2e01e4413849480f301e424f40258d0a1e342b084b501660ba42d485af0d8e67b401281ed08360b6c28b994f22fa01e603c850a804b1a143c694790ac212d405982e90b5216bccf6807334de19fc1c1854701c2068439084c321f217bc3f181cb0d26485c04e802506ba0b3cb7d8d531aae1f9c68544c38b5216bccf68561329e6092174c66b05d20b6c237d75100350ba63c6867f0ac212d4a3784e10e1a1a14a3c80b30dee01cc28285490abe038416780e305d2071423782c50df6003c2e78003047111be1c18547056654a41258a4b04720044267849485d312d407180730cfe1eb4174846f344a1256af08d2888df4ee4324880485d3038c6258ab52b5e080213cc2791ec502360468095093d0a8e17482a31c650a467d982911c290c2e295858085d30a8c5dc42cd859a358c6b342cd88a211548104261883623720d7c1af003664e20d7ca1b003606ba0eada41139106be16a8f21021105f64d6899b136623f44cf401f935a266c4d982cd1345006e50d80e1143619fc50d82d505d22e24bfc838302fa08643ca82cf03aa1254954846f0ba6064c18588d9345e1b5c37e84c3047208ec4838047159e006c2db826111b637546948e810bb206bc2fe8997003e1fb43964261938a26d413088db1a523a040d7872c898711bc46c835c88df266c09e846e892b12548d9812f070609fc1ae846f8a8e11ba0bed7f907060b3c5c482d504320b4407081cf03a225940be812f23660d744cc89ad1226267420180cb0426055c2e3449d84320fdc000924e88df26b4225d62113390ba650d923107320b4425680730ac20b3c16a82190f2a112c4e5846f061657844f682e913c10c2e185861688971e5422594d3092b5334b398f912b0911be1e995791365112e07092a8888b0e6491841b98aae02840dc44438d8a1a82216c00d0026094498340c381861e4c3a1430b861a184c43a42ed8b660c2c14342d38c6260220afc2ed006a0b4c0c49265088611140ad80030b5a10b461f815f089510b617682d300e6110c14f82a5051210b472c444b829667aa216c42d1fde0eac84f442d889a10b47f78625248a206443584ed2199111622182ed05a6499414f8445235a5f3cce2879920462f9c8fd81eb079217449338350888b0bb4169844300e610b42338a1d089a0a7c1528fe134de39647f790cd005213b43e2886688870bb416993f885db10b4aac94e734de4b0c08582df089a612caac85a700be544c0c49265220a0aa4352923105da26bc3378a1d122626b442f94e51f56387487042ed8b5a3e8c7d590cd21c252a417688bd229618e427387f70986133487a442da9ce441a202c0f907eb1a9450e43cd862e47b21e0d29325762c0439c8b06876736fc28c4337888611142d8977085e30b8c5e782e485c3000c170800d28f5070e2ae81c2855b0e341d9422da49e00049c3411ba70a582c08d86948453208c19b41d98c32186a0e6c907311601020e1d23101ef08640c993470002073206ac717078502f62ed9371055d02be06582cf1331008647483a5009d00060838001037a00840e48037070603540578aa9017a0b541d383a5068e53e455b962927222c9cb7940bd800210b2057c0d5000200840e481c3006e02f405795250b360e9c1d2875f2a1253e4b1440af815e00040e181bd098e008401b84bb097e11acb4e846f13e9035605781c3037a131c01080f708d600840e480d481ef000401081bd038600dc23785772a1254144fa933b023a1264975844b055a09249e9839d0f321bda057c001004206f40e18037015e1bac07b86e7226a116c1fa8a4c81ef02bc01080370de2072407b814103923d1485e858f2aea37aa07bd33b217902be01081c9015e54941328001037a070c01b868505e203dc1ca913304022764a8281230242072455b83c1333e2b0207bc6850ed600840e480af2a4a00040e181bd098e0e8c4bd8141338612ecb518f44815f00040e181bd006e0e9c79581410402036c9fa400183b2070c2cf8001232202bc04480b100420724342861d045203dc25d41d98386167c0009191016202bc044802103924f6407082290975000600081c3037a131c01085df03b108a67b182c083b302bc0ec84bb0112022c05894d30452) (q (ReplayFast.packedGroup 6 0x6a617e8797043e035c06c850f09a2162c16484af0e4612a40d4998506c2300444696f735361b2c1bd834905fe139a1b0c2df01b2042c08382c9095e1c8c1688ddf20660c86cc08a0483530bf406c850f0b160b7c0858107095e1c8c254836123120c840d48a0486c30b2410f80d70f2e143c26884d7025e0b4450d89f7142a28140ac98112dee0974365975f035260bc169837b0a7e1d2445b42fd8f2e087c06b80d90a1e13442c5872305a20e0c26b812f143627dc31a8a14855712bc39182fd05550b7e16489a481b30b7c2c5810b095e025c25480d909ae65041b042ab895e1c8c08582aa86c3127c50240d985be042c08380d7056e0aec25780970ed20b2439184a906c25e04beb968522b2571c92380d9068e4b7c22194b7080e598c4d140d98292534c06c43618e4612bc16f83610b160adca8f96e50b16041c1648dfd07110d8615d82fd95920e9a16fc10b056e12bc04b82c90e4612a4168864b3402609c00183a505fa0d1c96f997514ed0aae17e83a683df0b44c6a81750fae21641b08af930162bea092c4a9025e2054a0e851702a21d1427c8165024a158c1c5878d03de0aac16f9159198e64ba16fc17b28f24b7c92697f085570b444d7980b0d1107be10b8ffd0592222c0f74125902a12a428b816509f2042c3a28125283a151c82184930a5e11ec34c85ff107a277482296f881b3085c16880d905b601cc6ef82df22fa312c1be949d021612a49d58503024a44c49ee941d0a2e1a64b6c883d13ba0f0c41082ab09610b7e06c82d11bbe085ca4a82df33be4eca16fc0d905a2377c8c4949500e65fcc2ca810b042e1c041d540d985b601cc32e971505760b94b3c94950216025c25a80d900762afcd4d82df344637ac1d5d0ad14090b7e1558a0481b3085cb2e407381b2085c16f845905b6035c039851709f24eac100818f07561104ce183ca8757116425a42df8e8a036603984590a2e147c27c83ab08de0b9416f84bd043262b424b84990922648c06c869888df01cc22c851f0cd611bc0398459092a141624c84b4892b01cc33f84590756456428f92a10a2e13e403c8815096a116428b84f1290a147cca784913432571c3858b272afa36ca1d5c07308b2147c950851724fa1a14bae43898e6229fa039c3ab07120fcc3cf858b08b24cc424a923100e60e6c2878acd089101ce1c483ab08b21e7c1f9858b26621254ad79231043608040c9818f0e8a11b492a80730a0a209c2bb407388b2313c24b95410cfe259caa1800d05820d74a8482a900e5141691884590f3e14142704577843608041f9879f08da0b4c1ae8ebd1b25125622c858b0ac216c432193ef246668640c984910d510eae1c483ab07e7000491843ab8b16446a1c4c45904360e241d5986b15050eae1c482db04364954286850f09f2080496083a707550e2616d818f0322116424a850f0712688c1d28347338609446764389831e06440df8459092a13c427b850f0ac20fcc0a1838911d255f4c34449585b640a414285af2b010fce92a850d0a1e13e427886270756205460043ab85b6035c0718a5105c90c3620e841b10c20ad41ca88f085bb5f5cbae883284ef1cbc19283ab0d1e205ca51814d834205320ccc07b26de554a0cad0f329620654307819884db41cc6be8f47200a4162123d5b50bf61dca113d6cf02110636a0f92eb061901460199469102100fe0c6803f058e01446109987059e48c4123403f8f3206348fd81ed007e09b4c0182270d96179412c800d002a09dc16a8a4507e509de0c68051092909b60c6805125863084136917918d109b6028818d184219a2028c463031a1e6401f8be724625f3c02882f6831b0e6c1cc86f5007e5f2c0e989cb007e1bd480440d5932e0c8c61f833d1d4500fe13682770dea0e641cd95870292534c5668001031a00fcbac86850e8a035425c99df313a0b7416382a7050e5e9c93488712a9a596c37742dd8d0a1bd416080e30cce3d8c29b93b30f5a3d64b53954d0532160206ac277073605241368001073200fca6995870dea15dc06a82dd06ba6a922c0d54d2cb6266a16ec2dd050915de13b839b02920e6401f800129a609b416382a705ba0a1ccec9a4e84ef09b43cc8be723f605240f59587069e04842bb84630c1618444f89023235a09dc2e84495a46212522bbd2310d0a125661084be81ab03544b3873e84db173466a86850f3247ec0f68be7246200ec8b0826d271a15b485e426d88c609b428b99df1ff50f862178774873f0adc430437d8c6619821b9c14909290d8e32894a485e31e1c32886770ea25b0a0fbc003074d041614480bf015903661698200817703343e040ab8e9205ec0fb85cd0b5a17944458053015602ec1a7944306aa0dcc34280d905920acc1cf82a7305600dc4258db10b2612ea06cc0bb0b9a02ac44592f5001a5aca05dc0ab05e202ac3a481f70b9a16ac44595290496464434280bb05920acc15380371096164c1b140bba5ea59fcc2240aba8de05ec0fb85cd0b5a16ac1be80ab01764bd40098685050e6112055c5ad03ee179402987490b9a02ac18987bb002a526408282a6815717340fb85ad02f651bc1be888b01560b2c16482b3073e0a9c22680d917525d6205dc2c90b5a07dc0bd946f06fa1d2444580bb0b26088a05dd1910b9a0acc15385ad03ee05eca37837d0bca014c44580bb0b3e) (ReplayFast.packedGroup 6 0x678a0bac10b01da02740ba8ffd016a034407d8745010620540f78275338644cc02c8da115ed07be3a299e2832b2b8c302965c82eb042c14f80b501a203ec10b96990592020c09285170f164eac4c48193288a0c6430184b481db027408580b501a2085cb4c82c9010604dc7fe80ed0a3e049428b878b11924d2c0ba83491bee06540418604832b063c416965d28ae04aa0bac74505a2611209bc003054d03b604e874505920b44c22810b0e8a020c00186a5009e5c0450e9a390d564e6204ec09d08b21d1404180ed0a5665ba076c09d0e8a04da04ec4a505921d141688195013a222c2f984a50e8a0b24041829f06925f6cb688e3905a2286c4e080ec813b042c05a80d10e8a085cb4c82c901060b44235809d0a3207bc001829f06923ff40ba97db2382696c464822b2cb907be25282c90e8a0b440cad84504be020c52d409d8e8a0272068c231157d027608580d1013a11ac09bc0b5094a5c940418887028604dc30299c333c609d40ca41378106221c05a8217094a678c9278307227a158c92d9300821b04dcc038215310205ec168810d03de0b24c8380032b8e1bb434c876d308a1c3c389840b09f221320f7c10d026e601c10a98810f1a05ec16898610ece638c38980032b8e377c16086fb0eda262427c89de826f08543c6817b0106118c37a85ff0e2603ec0868137325207ba09bc10d01f6118c04181370a2d085610a86f502f617fc16885e50c2a02ac387846320666204041935d043e09761c5958e843f17fc04187110aca1d2210ac2150a22601cc83810d020e62040bd808300061a6438787110e26087c47b82c9109a0a9a10fc28905024b7a10ac10d020e601cc40878d0106042c8968517325e20bc1c1800305920acccb48f2332ed07bec988809198e092a09bc17b28de13843898711111604dcae797910dc104dec988809046227941a840d981b212943a2813681b31294041901f01b207bc1f381a9146107be06c84a50e8a020c4ff41a985a208541f38a1b0e72289206cc289028d034623184a5021a041c3a2808305a206a495480d903de2694c83834d01a204da0f7cffd110d0366083810d03524aa42888463094a1d14041838300061bcc376839701b207bc4fb8a19318241aa0f7c0e70342041c0f78e6f1baa673c46d41ef894a043407d874501060b442e5854f08c258541648dfe8353144425281070e8a020c097825d0352087c16f41a984ba04bc28887450106000c1a4901f035215f414f97db03de05446fb8ad883df0b443df808327be5b440f741a984ba12940838dfd231206a212ec4a50e8a020c01e82ab069209743a28083053e663cbed99e285571294083874501060aac16c89a485bf15f416cc2c91ee90aae01e8289094a1d14041825c83530a242528745010606a410f803d04bb0b4450c8e3913ee286c5098703307d087e23185cf05121164083874501060b441ad92df0dda60bc3b68528835314440a1812f08b2043408387450106042c0018349203e06a46fe888d2fc2597456c8f89069a07ba0d4c1070e8a06a444699a92ded06a63a297e12ded05d628881650286054409781070e8a020c16898d511d205d43eb8859114a0b643e6854715fa161457c4125828603ec08381a9024a0b620d4c083096905ae45b824a826f020c1688a1b13fe4b84511820d2e4d044e3a283a482031d14041997681a704dc4af40d185122a7a067c9c3099d020e06980cf010612bc39184a902160b4408996f72dca0974b208101167229542c58d570f7e286c4fb8a13137e285450f820d01a2109c0ac8457317e1d5c22a88550b4642c2080c0cf095e1c8cb72879709525bdc12e964101a6020c08582d10be604042c5929f24ee364c0b58a1b13ee284c4df8a150f125b1a080c1010c39066e2fd8a1c8227034c0678083095e1c8c25482d113ee286cbfd885d10b6214c46a8a13137e5fb4a8c8a15009e143c17941018d964f6a06cc7650c561214c85819a819f020c10f84af0e4612a406c811303520aac3068537019e0e74ade964133660efc52640cf843e036408997f705a212bc155989d03521b2425481010c1a14dc06792690ee10aae06c978103530b44254808301b21e5c155842f043e06a2155c113095e12a415597af140a0bbc509842714290aae10f80d902261e5c04184af0952042c5028da105f60e5c57241a981f61dd2089c0d90a1e162c3cb83830106041c10f84af0e4612a408582d10e921efc0d4812f02260aac091846085571d2437a850f0f2e0aac26590ac82272bd40898b0c85571bd4a3490fb075506a6041821f09520b44d4880fb07c103660418107095e1c8c254810b074a0e9c18b800301b2162c2ca81a9068e66cc3a483a700060c5c168861d043e039c17982db054e46241559a3d039e2afcb2e862d205e0242155c95f1cb669ac0d88d0b131906a62c582d1095e187404181070952039c0e882c1054e4624179895f1cb61c9cd2340d98e4612bc083808305b60e9c001831705a2187425480e7054e462417986628107087c08580d7095e06a406c82c90e4612a404189f10b161654380851b218223a460040838352036410f80d7095e1c8c25483a505be1654380851b01060aaa16fc1070e4606a41d380031bd20b7a0d4c2df0216041c16487230352192c17e8de885ff5a9c727829b1eb10bf600180473401))))) (q (q (q (ReplayFast.packedGroup 6 0x4284013903f007a000c00590a910de0a42005c1bb1f26009c81f80031ede428485380b9210200a46c58043021e5a24b31858b075e423403e8111024a1f2400594290342052409a81088223043cb319689089a009c81f80030512456411c823b021242a400685a909ba63ac224410f83763e4c6c58043004e40fc00190a701724204014803d09da218c0f287a3021e04c41448981236608e49af823b0212003c15b85ab02220a1480583bd18fa0c3418e84e0826302e46c59081214e13b40dd8f9303ca218c01480430f46170c0a6813126e5079684080b9214e13b4431917500fa01ec8468fcb23122f7424594d921110536013903f017204240a6807b19ba3f2a0a6c1090076420405c8027207e429c276886303763e4c02180030052170c9b9814d0f4506ee013903f00063dbc85081bb242e16a4029918f102a052205cce2f0172420208bc00124e102e605c8116823f000408f41258b8621b444188cd09da11340924117822e0422013c02703770424840811789ca42a2054c44d197e598a013c0a9004e02e60b981ba8153429c1138d8b070600f41328e2f215202e4054844d022e1164840908909da218c436886722da1f248ef82c90e36136c8058fcb306e0aaa054c22701520792164c03d04ca38bc01d8289053e13647e590952ee631d2054c383022e420485480a90b5a4fbc26c9094855722347c940a9a1020e0c08b82271b1600f41328e2f215200ec853823f047a0d2480584df2142162c1d7829f1f9614d48968f930082010c1ac8a1b122e278c52780a885230424272908081ff00f458d40b98b82429a034cf4f23960a448e64033806603fc05c80691021045e7f083f4804f38bc0978f4f214e12340139081312e0aac08b94e7210d0aaeb319689075e06ee7b790a0804f50543fe91df10021f1c3fc91770b8a009c84681bb00fa188ca47942928fe47943239765040a061432781b527864532148c47d1e9e0a2418b8291098640fc19a90a885233d3c084833f215109d601b8572845b1a4c07a4227a9ce426a10bc217044d07e659581f91291085e10a82168457084c9ab8908844f12dc10fc465009d085e25b97f91545085623284b683f32a543a641ef85a22aaa0ebc84f012208020d7c40306ed06a66d190e308aa5a420bac17513e10656d199a2e82eb0b44bfc9266828f14640274137802e003cc5e827105c9049e0a981550f61049601e947f2fb24792089c29b1e75043601e82e282170404191902701a9041e08082d5021628744e586af020d042e335801b035e618c1ea4107827a019a080c6db021103ee20e841b0e01039e34281d6816b1f0c30484f30615020e35593ae807b1d1401e9a9b016a1d140418528816b039c1c58083201e039c01e80b481db120424185ab3485039e3a280833539035e0fc9a7a81830a7414840b58e8a189a04bc2270272257a01ec03d012e1d143a485470706020cb7940a389da4844682409d8dba287204bc097007a5b9c04e4097807a04349c6403d807a257c50f80970aaa5fd43a289f6813b020ccb740978106286201ec2d1012e1d1404e87030e8a020ccb780b5020e05ec06b8745007a000c1c18097042e020c086986d0f1a1bf417f9976813b028c07d803d042e1d242af809d102a0304b5394b70f5a0594c3081128183020c08696e8813b00f405187490abe041c00198213226631c04e40a38146085c01e822d0106041c95483471f11028e01e8383012e020cabe9590807b028c01e8097028e030206cc45909f2508a060c2d1012e0b0406c820f01ce151c07d81070e8a028c01e8097042e042c168864b0182286c95493ab2d621ce40928755094a0f044d381a913ed036607d81070e8a028c01e8097042e020c08580b50c9603b44d6966d25524eac06c812481cf028c04b803d042e041c92780e701db1d1404182d1143655f44fe8a31041a38e438f40e7842e041c92780a3007a025c060c7452afa6632051c0a3012e041c6fe81008147025c10b808302160b44051874501f602d432582b70566118cab68a1b32ee65a4cef810d156a5c0c100863d082a415a05ac097065d028e04b808302160b440738a1b13e21d14160982f32ee0aa47c6863d2e060434cb7409d810604341d989aa812f02d404b81d10a8e1d14041888707165bca04bc0970e8a020ccc74097825e042c05a80d101f61d1410b82c901060b4404e80a30be618740768097249e4eac2a380c104be09d48998a1b33320bc44db96f2818304dcbe793a8812f03b404e82d10146677c04b80b505920a240d083170106039c0ba80c1053e5114143921300ee5fcc0938e1e81830b44051809d33be02d40ba8217059207cc06080ed0e8a04dc15385cd06924de4b7b804e82eb0b44cef810b016a03443a2821705921e2c20587a12dfa6112076c09d05a2028ccef989d1116187404b80fb016a085c09285ff0f164eac56840a3813a03ec05a82170592020c07681750146147c09294850de61e2c9d58532814705d41a38383021603b4d37829f013a02d406880fb0e8a085c16481a1062e020c07380a330fa0e943a981950a8e20f403b96f9321a627c87340a38706042cd37829f016a034407d8745042e5a64164828903420c5c04180e703de2054cb4990d1b42439c02c80a300ee00620f7d7b1340642f20bac745016a085c7fe8175249e) (q (ReplayFast.packedGroup 6 0xf408b41f9807a07e209bc03d026d041601e8104817700f405d4279807a09e21ddc03d09c501e601e8078877300f42c841d9807a07620edc03d03b50ed601e9966828b00f40a243b3807a2a2a1d7c03d0c810eb601e8944875700f4950438b807a2f6a1c4c03d21b90df601e85e0810300f4040437b807a1f021bbc03d112d0d8601e8b3086b300f47b94351807a273a1a6c03d11290cfe01e87f4866b00f4619432f807a43da191c03d330d0c7601e886e863300f43ac4315807a6882186c03d1ab10c2e01e9804860f00f449842ff807a578217ec03d12490bee01e978c85f300f448642f1807a640a177c03d12750b9601e92fe85c700f475e42df807a2e9a16cc03d1465088e01e822285a300f448f42cd807a245a164c03d12150af601e891a855f00f44954275807a24a2132c03d127d091e01e8918846300f449a4215807a24f20f6c03d128d075e01e894a832b00f44914175807a249a0aec03d1271049601e8950823f00f425d4107807a24ba06cc03d124102fe3659544815742ac7ca85bb03fd029e88e951a80ef02acbbe4009a53a488c21d8f7c800f35fc00380bf1a76085408483ad0011001e6c3800700ee047c05f8d3b007644ec004c0091b0901de05f8d3b00ee0d2408f407781b202fc69d8231000e00246c291610495002626c8d8e800f02fc69d8215021200ec0d080a7020e010c2de80091a0e363c26c84df1b0a362499d8125037e07141a480070d26670c03b9372824b1134a12966281b32694053c0091a0e029c6a782951b19029e6b580bf1a7600f44468d490082361c053845901b2126424b84bf0b2e16542c5870102ea362206cc4590261029e08380430bb2002468380292cc6029c36e8d8e817f002411280ad017e362426f8d8e817f361c0048107008603644018d070b163634c4b8125089a0654b314009817e0a24004844d1afe07b48e58d3a80130024083804305e602fc3358d8d0542353c312828903da34ec0ae83172555057605f82d5001205743138d6a82bb02fc16a8009074d02fe0f68d3b017e057401e9805017e0c5c0f68009098609d46b58d352b350576084833f1b1d02fe132815d1b1a07b40048107008600f405f84bf0ac2091c4d781d71a69099633581ed1b1a34ec0eb8d4f1a6a097631292aa83af00f4c02827503ad057622681ed007a60140eb82751c5a34d418b99c0823f085408440098012042408f815c842b13946c7415d81c21b5c0838043007a35ac6c786a51afe07b469d8335187a360422c815c83db00f413281d7801204220bac4d31b09041e0838d7f1b0e363c3428174832b0eec6c14175807a057626f88971b11041e2318d8681fb00f417240fbb146674a048c2b301f640bc17189d708361e641cc86970bd2024207dc2b3205e0b8c1ca841b083a0af42f481d681b316fcaad98b11a0d02e605c89f103de085c8c640b98e9208542c580b9004a03943c794c307164c2a05cc2810081008e0118e611c1202e2012c68505aa4e2c3c782d101b200940bd824b28de03ec07e835513e200d493290652a264c1c2e840fd804a4e2c16782d51f4a65cc0728003355903ee012946f2c0e4e2c3c7817b01b2092c2b398590e921a7c2c580fb0836155c0fd89aa81f700943a4858b0f1e616406c824b0d3e51bcb03842103da26aa012c2d5059e4e2c0728fa532e60094b9980b3039a0d74acd80fc804b3e943a480d9004a28ec083402581f61d240ae858b05a21444012948281f71d240ae858b28de05ec3c79859059e0b441d1851902ca50744d584a30c12584c07d415d81b20b54167938b0e923e94386870f1f4205741d185010bed05767d299730e1a03940e691ed06ba292206cc2d5059e1e3c0ae817502f61d24a37889f0b16581c4d5851903da058c0b280d908da095412e417582ba0b54167878f05a246cc0a494d32e6608640a680730e9205ec251825d037e263a0aec2d5059e4e2c0728fa502ea65cc8ac9aac81cb1a14164878f02ba039433f825d0f1e0abc165819505a205745d48749095a591c33d42c9854a0aba0d5ca190b06247a0aec2d10e920abc661867f055e0a9416487490b260b54253949501c206541688ba923461e3c1659a330ab651440ae9717059a0104d4087130ad606aa166d6df04a905761d380410c4e5ef46d0815c859306548c642af832a38aa116c4fd13e106563a481c1038e131c3a481951ffa0b541c1856121d1065633f822d0e920b443c797ff059e60143de81c9038e3e9438682af094626440ca8391087e272a157c74905a22e9c3c791f90c1207240a697ca845b038416d865d045a1d24157957f05f20ee43ed42af8e9207243de822d05b6197407096dd0d0a1e3c2b08f63096a039412ec5cf308d08b63a487bd0ac207040e39733008208b412e42ab940a5b3cb3142938e261d1a148c2cd203640442298d60844f25045348931112a089c2a6421d843a29ba143cdb9053a0a6468787bd1a81089e29195a0843b00f44968a711d7a0ed20f2c5bf0b723d420ddc21d055d05362b080790a3d04fe1d38ffc826b00f425f4131807a12e2088c287002e457c18a410fa4ee3002034c2930a49010e1138d8b01720264853800b08fa3d3c7b790a12102103c03488032d12598c2c583af024a4232013c0290b8601f4bb29429291e47948c58707040a061409f400b9ede) (ReplayFast.packedGroup 6 0x3dc14489f100821964121879501ca00246fe800d00761d0466481d10045090e2f2882b0b9a003c29040f781ca03d402380092dca37f2023c0e500120d7407282890012169c001804701ed03d6072828900121a1407a835d0b4e000c07bc23b047216ac00784850946124419040f581ca00241ae82cf051203d425180f7046b612c0e6c5ab1b8e121207bc289059e1e740e6951b01ca00246fe868500470a24004830d004503d69618187296503968c48289249a527438e80e509464b0c1c189f1094e0f9a072c28930de0b3c4fb9189094e6852070c2bd29d20652064c009054d02eecdc98ed04a902be06480f2814700f450f40098012028c0048dc7290e4752017c6b30aad002634280e1015e177c004866b05fe001c6ca8db9103635040178299134a0b5415083a71aaa0c5c21940af80120e0c05d84ad342e002405d84ad0946026416782d506be02bc07b8547035502be05d84ad01ca2c9c07280bb05aa0b3c1af8009095a158c24e821900025c3c2fa87bd01c23fc405740bb81c2147c070800901761ef416a81f68177162c2cb8a050012038405d800117e65c3c9d580f5059e10ea07ac0e108760b54a0089a505fe34d205dca0501c20d7c16a843a815f039404c89ad020e02bc4ae939c816b0d64177827507a20aba027d7a50ac5002607080b52ff2013c00484ad094603d4c6a80e501325bd417e966d0752162405d88ad13f2105c51240f5809e0104004830b01ea12b43de958e8013013c4f880410d0a1ef40728099046a48c4253800905b60acc1d6904511865bd211ac0b52ff25b94027804105b60acc3de8005085637bc1a640b586be013e02782d50596039404c80b52e02128c25682fd2cda0ea41bd80bb075e08d454940b580825ef434282a505420a243358d531aae34fc878825c809f0b2c020826b048619f434192f52822005451c80b5009d090e13580412f7a0a9414480e5048509ae34280412f7a0b5415282cb04d6014c12c86e928d109ae82282891e7a01042f6826b002600543a582e484d700dc12a84c901620f7cb4996ce848719ac13683550e51087e3998841043d08d654b97211529087e4fb8195165a00f43e58b2a840b003c4f24197846253240f64113829a12d4cd783e6820703f4aa4810c8147085c1754069800a009e10f92c2800b35b46bd8d7d000a137c6bb40059ae601a42e181031a0a35f4002804f1ae2188c01397871aba001c347829d01461cbc226915311e6122c21483371add009e08180051ae2013c6828d39004e5052081c17300d1001600280950c6655446b940278ffa477c40087c70ff245dc96d8d051a72009c2c581128147170c051886723be00146828d7d04d618843118d71012a35cc26f95511aed01a60368d6d09ca35f2002cd7d1a0a3534081806d00d234e4002823500820aa41dd410389ca35b2034d7871aba01a400340059ada341414d81970cd600142f98d7d09ca08140818d4c846b554c46f916d118a1ac4c444213854e00fc07e420585660434003803f1482568a002c66b0536090c6b680290b8635e410984232dc6218c436916d22ea1f241028d4d05665e4c0868d6f000e48c419c806d046a4dcc00291650916047a11ac31729ad081614d9553051a31d406591e1040a2cfa109cf07089a411465f9223292235c20cbcd051ada065c69c8029000e084c8ae8d7c8427233440187b91af9065e6b680290b8622346a682950c4a46d474e88c5089a45b4aa982a92b6646bc822419394f229fc3298a5c830f48c40c3803f2401061e0c382d50269063e1ca91c106022ba40b286d50432050c0298201031e064cb3e9a070dcd061e28f832281a3086409580d130ca11da093cd37000d042e3c48b46816709e408540798ca2032c20182132bda603451e995f149e0f8445088ad00c2018c901922f0bb6189403d80b3030e01e4c3c40b38b4a15c4a3b8127101901e6065818302fe02f203bc78d2f9667ac8e987f3032e579c09a403d807a02cc80f9907007e03f411a810c807b01dc001807934f2173ca37951d30c21104ba498630f1a61641cb839b08b26a2401e80e506060a0469982b32d510c0e153835d11ed00f6001839707360c5c36b836101fa00f408f8bcf0fde0c5203cc2ff00ee0e6c181986300f2042eb67800680ef272c03b986128de69e4a8e83f924021d24ba4934912aa042cc71812f0706144c2a38ad92c1e28621fcc07730c269e4c71838328de54742899a9c80ef01dc03c900e80ef6184387870d0e2601e40a484492f9e67547d0803f01fa0e7403b974d07f111262c58748888718b442641a78142069a0e6c1cd0581035e31580d681a302dc06844418ece1522004c05b001110fe1509002875f15fc1d7437b8afe0dea21dc47505a110be3ca8478884f018c3d9432f83ee5b72147c32f01f9099e105826682070a3c08144218006483a20ac5b30be1103eaaf853c82ef0e4c0bb440b87062aca1fcc5f705ed0f9e25189fa83175e1c55240d580ca062a005cc2707f203540058455000d0f8632297c485bb0b742a043d5b28e38821e5c95f14fa02840eb41b38366077c9ce43c3a0c2142a1e0d5a1114a20ec3c1838d02ae57c417393de822b045403643bf8246227c29c40918ac2518c889855b0f2205ec3049a8e807b00f404841ab807a06aa113c03d044d053601e814c822f))) (q (ReplayFast.packedGroup 6 0x53a49ce80cd13f10026011895f004a01042b084a7003e0e0c3358a1305a2287c066800900365fbc4fb4009804a129c011895f0082086c3cd8009095a4b0c00b8a050876525416782d5068a25944d2846d1a05010625682fe804b0104012805b143e018c50c801f07060b4495c8a1c80c7010416a82cf003e106c012802312be002403189a507b6272c001835d11b225944f69a3f0ac5018e02082d507da269202dc041003e008c4af866b003501064fb801f07066852011c023008227dc00f838311c6028a023cb5d1431010601181a1003e009416a839b0d0220741f883eb1585008e00f8023008e009416a804100b60d4c00189a500121194056405b889a0b5401289a506a60b5400f802503421a14004866b062e000c1ca835d182e0b441c58a1f00c60fc414b4047808e007c1c1800903ee27dc02d804713ee007c1c183e5302e21743e882890342007c1c182d107164d4413391c68047007c004802303ee37a400f8047004627dc0fb83830012016e4d282cb2fd6122c02d81d7032e4814103405b943a26fc10392052665008e00f82cf05aa26940048de91c0a000c9af4017a5860bfc00b82d5000e0a1c4d2401785fe4b0c00f8017001207dc1d38333062e008a023c05b008e007c4fb838300d6129cd0b406b961607b43e58b1c80b70104023c4a31425010616a801f004a068496182ff000e26941f5810507e2000c5614023801219ac6dc8d0f1b5235043118ddc803f016c00f804105aa0b3c01284a30046011a02dd7f90081011e4bf838b03550106023868532aa0102023d6e513ee21040118a18808327dc01196f73429007e3428017003e010401184b527720e240c38a0505fe011c00296e500b610ba023c48b001219ac8be81fd1b3e342c6ab82db28fe0a248bb862f118a36642dc91e48047007c02084a7246212b4911806b140a5b94b7b964114260b441848a14803f4b0c23284670d4a085c4af801f13ee008c16592c3094607bc02f804700f607e4a7495fb063208ac58f407b803e4b0c2328aa2808f007c01182cb2586128c10b81ef00be011c2a3829322f5011e4fb804729d207e2023c8e90c4e1c548bd4023808e007c96184a308ca07bc02f80091546008a023c01f05b60acc00f92c309461194233821703de017c00489f712be01ec02383e51c3203d47f083ca80f7097c07a8217003e07bc474862718b602e442340239bfa011a00fc2d5059e4b0c232800901ea009c6e396b7137202acacb827f1c09005e3428017094e007c25192c300460104064868701ba368405480d500f60b2c07280ed017615b4cf0803d0a2903b60048d0b081206a2072c0170946196c96184a701923684004811307ce521428b912305ea142a03dcd570012342c020866b05b662e41548d530c4a01ec8b3916d118a5d843d540d5803e005c25192c3008203240048d0b00460b5406a97f912a606c40d440dd802e128c50240d5803e005c251879d059e061c05d40c98922005a00fc01f0d0a005c25192c309223684072401f81ba035416580170cb61a6407d801f01aa000c06440e581ba007c1cd8017094e0e0c251996881ab037400f839b072e005c25383830946008c2598307007a41b406a8a652216294a00fc017094e128c01180e501da009400f40ed8046005c25184a701ba03941ce8383073228141718307007a66dc83680d514ca5fbc1f181e32e11039600b86850922129c1c184a325860b540728a050352598c6ab821f13ed039616a839d01ba00f400b865b0f2a129ccd7975e81bb005c06e84a3140a287416a84a7070627dc42087cb0329037600b84a70706008c06e8227004a26b44ae8607020d037600b84a3094e008c1c1821c81575d9c4d2406b85fe0012023ca7913ee041c1158a74802f005c01189a4802f005c8c480c8802f011c001997d002e0b2c0358485001e004c54e406b8b5e16acc474017808e000ccbe82d5008e000c0768017001e121438c9679074e0e743ca85370eee67fa00bc047000665f403580ed231200243359283047e69bc2d485ab0b5a1214009801705aa52c474383a7073a0c4c36b879506ae1b2ccff8381088e534cc108975000e010cb3180ab03fe3e146f997d11f1d01ae0e6815a808f01ac2418dc7008e01ac165971d008101ae8c4804701ba0104bde868505aa52c416580f701ca01ac15584ad2ece00f41e7998e80d700249b0806b08d612d207bc25720aa0952072c0dd0d0a00248c4804729620b54011804113ee5ef482280e52d9e3ff49b08ae705aa06b2072d035001219ac7db8e190696410206ec04705aa4624a5886872586119406e821703de61642b6869a81bb085cb674047808e556441585cd045e010400786590bca12242604047846a01045bb91890046002402384b52462101c01180a914d9011e11a80410cb22ddc02389f101ca65f401184ad01ee4f7405c814f2ff2551c06e96f51801053e335819312a503de11a80410cb21a1c256997d0046319407b80b90ad903debfc99772dea5d7ccdd40e58d0e201a023c011002e29ec11e4023801203941ae80f70f2a011c14480f50082008c32c97bf029e079a07ad2c308ca62ba011c28901ee011c4f880410cb2090c0118013085d008e14480f5008e03dc4f880410cb2090c16d8009279a0394cc08dfd004608f421e85ab090a128c7cd4023808e) (q (ReplayFast.packedGroup 6 0xd7c070970f17e6016c20e841b1222035c10040898512022c3d2803706be070466481c701c2016c20e82c280ef1e64b048076806700cc26189cb228a02240908f3081135414019d66100022f9ca8d81410ec2018c0de83f30002086401b80db006608044f8851900e6049489a408581d20214b308037043200045f380a707e6072428c8063024245cc6de80db011244d49d5408581be471401c87630b52565c07c966510a20bec178825b079202143b480ff858a018a07cc0df0ec6092c18281f12462565c8e285ad0b5600e407483f72ea2546c3ae80630c3e498c3ed81630a31037e074835f07ee162c070835f07ee018c9c580e905be0c2c2b1841b083a037a074c0e903220d7a074c0e913e203e410c84c681f308b4074c35f01fe1d8c4e580f90002086407483a3021623c4193410b856a018a07fc0f900c60ad407c849d0fb6000412582df072a0c2c0b3841d00c60e7c27f97ca81f3206c23940e981d20e6c3b184c305be0e6c4e58799007e1ffa074c7992a3608b2070c32d06aa272a06fd4b10e3a067421f82b509c22bcc27d820081ab4e4c45191ff114220fc2aa858727ae4a5c17389ca80af086c0c8954911f24e6c353826f0d3e0c143b3876901aa4eac1628057225a6344d1a83c306920a9a06ac0df346a692a061d4af33f1028e018801706e5026635c963881030334327878904220ff442e885510b61f4442988d51212123c9e280610bae18ec31b93770c021c1445d855922ea1af4218404588065d1c52788a5114217244739142803b60f442e885325aa188c00e84eb008a03340cc826922aa054c3da8b9680ef48042e84031a46200c4bd08076806302041cd803f00ee144c56680312c2e1b4c0514081807e00c403b851309420204235403180ee144c1cd8221002e00c418e845d0132257c0e19821345e417c2e597ca81475e04a044099943e0ba44e5408184421e7cb0b9781304e6a44124852d0fe501de17f92c30736111400b80072c4a0e0c50f82d113c2272c105815707da05c44d282c70fb2687c4df4069802e26ea028d7a9002e287c50e8a1705a204d44f087790e0e082c20086bb232e4f2450285750942193c50940178ac21e443a485470ab6162c00b807702e60a0cd41803d0e861c3c386806900a2269203bc749002e156c3c8807724d21c343a140778e92005c14491cf0b1637a43a480170512162c2b0915924625534d4196ce802f1d2400b855b0ee26a4200bc01700ee1d242ad87910ede6a443f98471010101de3a4855b0f226a4400b876f28061fca00bc7490ab6005cd48858b0b261e443a1817b0e1a1eb40fa92e308b612645264049807e313a00bc56132721d2400b858b0092609cbc0984900ed01263a4858b002e030c7854025a462189a00bc7490b16005c3529231004a189c03640258ac264e200bc56112be00f400b8025134a00a61c389ca804b0a243a4858b004a1584c9c84a1089a156c2c987910e420e9c163811f19e23b846eb8ef50052188c8f140178ac2005c1af401f803e4b0a012c749004a51bc02440818ac206c2034c95f027227dcb6795c30146075c576810a80a35ea491882c700a2000c0a2405182220b1c1d2404d84de01aa025c651298100d604c81a5054e097c0d7401f803e00d42d384650096556407c805109fa01a41ea88651fc1012e232801f0b4e55641fa40358b4e00d411e85ab2a26371c025881100b6018c06d8351009a086416b4069822a3c2a00fc0d5006a119417b97cb003e056c2d6804b33ce020200fc29f01aa1194be583c5006a01a4a898dc71c4a007a034d36900be01a407497cb1e66092c96699c525ca275c0868aa081ab5e1c152803508ca544c0c4804b01fe0144a7888112246446c00182331abe0354a8d934704321d7c28485cb2179035606a80e11ebe0082086c6dd021907363c997332462530a0d8c9b9095506b602d803d2e6619343c9821903621584a37817b035a024c3db81cb22b2534c1ae97ad140106c6a968748835b1e4c326946f0fdd06ae144805a8353000cbdf4197ad4a0ca47ff41938c9e0d8a0c3c19b0269040e144806280130024081415f8012084a059c009016501de0048076826f002409b414f8012113a0a2c009077504d60048a1a826300243b9412580120ee208fc00903b1044e00481da821b00240af41058012051207ec0090a0d03ee00483b281ef002440f40f580121ea2076c00906f90396004837681c30024d2440dd80120cd206ac009051d033e00488ec8193002438140c580126662061c00905e502ee004989c8173002409240ab80122652054c0090261028e0048b2e8123002456e407b80122bc2035c0090219018e00482c080b7002407e40258012124c9d6855b023d005e00b82a50b9e1e443a1856105d654bc00483b70f221d0c38791f50e1a51bc0bd87490ac26a1cafb898702624ee4c7f836705ca092c04840178e9205ec01280170f2215841db94630c125f2c2c580178012286c01e8a1d0f020a942e7946f02f600c42a380250706026402d85190a3e52bc06183a7074a005cc2180e12ae6683c1808369087268d44d582232d820314067403180620bac0e0808080b70024020846b0046126421b80c3067d01060048134804b05cc3a440238012047a00fd13306f1006e36a88b719d9005e0708017144609144fe40178f06) (ReplayFast.packedGroup 6 0x1c63c38553250a4b5c45182650272587a036c06d00e22862039c0390a3101c601b807700e204d431e80a300e60fc439e87eb037101ce3bc96570e760b34acb824680e304d410180770062005c1448063055200e401b878102ea028c51480a1062e04e435c81592f5228dc4f391a127e649ac26a87d50fca20e444783d9023501b601c8037089a01b401897ab143a00c400b828900c60aa409a8961014625a4cf280992f521aac31e88e511d6255c277883911aa0d949e294a480db00dc4b14039806e257c1018511006e00e40368a1d0272154c2c288a50fae0ab409a81a7059901b60088ae90762272a01cc50d00720fc41ec8a31271627ba01cc50d0a2204e401c8a2f00e201b414480331c3202840ca4071806e0a2420e841b021211b4019915f1f9a0afc35186ab146100e6286851100220e0cae79a2c806f029c03980032a361d7491880392ea20864038808d015a00dc0e781cb0402146441e84f5012a522a01bc0a700e6000ca8d875f00220a240f9819132ba0dfc2d5877f2f1e00da056c08d014e01cc001951b0ec2004414480fe811b029c01c82893496018a039c03905120d74085808900720d741448063056e02b401c8289014e1194ba882190022050c039965d284e086423280390512029c0398011028659741ae8063056e143441e808d004502b604e8086814f00e4053835d02060adc15a80891396086414480ad083a23746138acd016a2e24288869905a60fea05ac039014e01c439482be815b00e4053835d02060ad410c801105120d6c9188be713aa235c28c40a78072022e4e58219051208ec8d985ab0b5a0274d17875b0f76022c15140898512002c0314039851202240818085007200cc4e58071051203241e995e48113040c01c975105120214037802300a3070c0284071851205340d6801700c6637c011406f801600441448f63249a637a029c01112e100e600580530072637c40d81ab2462008a01cc039051201ba029c81b0111002e144805b140a024c36b8c4f001e014c40580a7001601c402182890006206c8ac89cb1c123faa053c093140a003c029880b0dae313c02182892f9a07c488182993219014e04986d7189e0a24918805300160c8a007c6d7030d002e04986d70a3e029c14492c300b60adc15a82892462107420d800322b208e44e5823b11ba002c00785ab050a02742f540a7856a024c36b80e9014e106c05680b50a3502b604986d7014e03dc24680df002e03d415a92c301d2106c05682a9062e03e41ed83f1030e0ed44f5924f255209ec08640b580220a2446b83a2814f03dc24692c3015a03a404986d70a3e0aa41448017014e0c5c07c811100ca162c2cb82f9249e02d2088c017056a024c36b828915be25b4797827b34a6086c927810d907a146a07cc10d290245043fc88c717863d22053c01705520a2407c830f03ca0434a40880d10d653b405340f981261b5c1d0811101f2146a088c0930dae0e84008836b307504360088df91e3903e615b82b500220a24b9188d7077a166427040f7856a03a408b82b70512016c042808681d3024c36b80110512016c918851d2b9e03a401980e081d3024c36b835b091a061cb6d40dfa85e024a06ecf3f0fba3cd201bc229006d035e5f3805a80a7004402940c1869e3cc44e540a79e9238a414d9082813b0214c53409380820a2402d807780622872029cf6309690046008807700a60d72008c0110512016c110879f08da223403b923105c2000c15189cb01170cac04580c1201a0a547d7408b8656383c19e8dcc81130a2400f89f080a70a241598062802301dc04580890bde014c906801101ba3812045d79301130044144802322fa018a038cd3500e2115479680431fea0a2cae0407780ee0a2402d80630066021415d82b9010f038420e841b005d01de144805b00ee08641af40778512018c15c805b010a475c2d685a90ec600e48a2808900ee021c178962b049641743464077851245143b1806305720aec8eb85a9111a01dc26240898512018c15c82bb23ae16a43b18039228a2234185963104b601de9a2824a805f0e4401789ca806f092c4e54011851200dc03182bb002208bc12180f6802300dc14480110472000c11e85ab0116022403182bb00b662e46fe9231012647ec0f5809d007a638c23c83c90026005403b8487049615b416e409d8546027405394c305120f2c4c28131132652c42b48e5c814f0a2436e8e090716104204ec09d0085024e144803700b6004411c8003011662e46fe808900c60ae43af841f012609444e8971f22be092a049c28907565ada008c289006e022c044806305720aec02d98b9001a003c008803b0126107420f83ab014e2b3c12d824b0b5e695c50640a7851237f4031805b1372092cacb93451ed6067c29884d6812700dc01d8011001e0034144808b00c60ae415d805b3172024c12980a7047616ac06b836d115e121c20d853b0401035e4e5828900c60aec6fe84790f4d029e01d800f049608dc1ba854281272b3c12d824b0b5e17b42e88c51090d022e04587fa811300dc144801f011227c402d821917ce48c404991b32f1e16a42d585192242063c2624093851200dc044805b043248c4b99869081130a2402d821900c60aec0f8841d03520dbc8ac8093039500de01b828931720d7201bc0890512022c3d280370616)))) (q (q (ReplayFast.packedGroup 6 0x50428c812d0ac61fc436685cf08b2008c06885448027001c1a3800300b601c4c21400f825259c4c9e400d88c60392003c00d0b16001c22c800d0292001c28b84f90a0a2052006c007001e001c22c81490b2e165400b8007001a004c4e58acd0a36550427c84f709e21384054811309223bcc4fa869d343200ec1538f312f26006c1d14007829201240098025058e0e9c3768015000e002c0a7839d13ee00041c18019025e0a9c5e782b704de13341c0815100b100960268049000201ac10c94d30032001c0a28015004a14445c48acd00ca12740c883fb03f6178c0274065a64e110c198402580920e8c026800100d6534c20e8019028a2b3428c816527761b540128ced082a19ec934871d264d00960918acd009a0124000806b0432534c20e8019028a51c40f082ed0b9e009444d849b00450136024800100d60864a6980190026001c0a2801508ca113414489cb025e14342899361074652dc394804d05da162cbee404da4260e0c09396370b163dfc0268d4680bb002c07d4049803200540038049029201ac5f389b9002601ac5f3844d0512272c5f88aae8093272c00c80070026052416389f708c604bc2e78f31024201241538bcf04e609bc9d3963d02a20e3c02cd811026901261509a35062203ac2164015802600547fe8148802b005c0038019029247cc01e83a70746146420e9a0702ca203c676400782924b0c00c89cb00920054073800125161d240328006809b4c248e590b4802b012496180190026272c02c8c4f01762f9c035804d002a0484a70912504de43943a5815e809b004c7fe8a11009a1cc202cd2c3009200644e590f100b20136b5a8be72c95012696180190026272c0e4805d054e4a2c05d80e7009201341e6405d8032004c144805d1ffa01d4b2581d5155d01d69188be70a3d017602e81bf038a072400c8013054e053403a8815056a01ac2c58c39315a074a03acacd03f60da41d183fb0a1e21e202ec01913964b0c17f8126803300ec99d801900ba052c08e858b187101763a4801900764cec9489145003e272c02e8007215a019650883e307ae27ac99889f680bb007c009929100321d2414f914500760a244809719318601744bc800785fe001a02ecd0b0f56355c1488d5304ee598a02cc7490e6241145084019803e48542d4914500762b340a4801900d6096410c965d0b16015650c8043826a0b4403c89be803300ec0a5811d00260a7c0c5978702924cec11289cb025e0b1c005840b13ee6354420801903ee0e7401e80bf15c268942098db310b220d41a184df31cd00667fe8ae12071005620780dd08a2005418d8196802b2a6c7a0831f1e6d004e009806f1349004e00a801301ae0522009c0150dda1bcc009814929a6456440586d70126272c02d82e32402001c00c8d36804b0efc3688832803321a4d2f401581120014536401380b600fcab6400f88b20102006c50f00620064012800d001e01aa006c7970a2600649778031001a004c00a946900b2015432f821b2756179c2e880ed018100962898797159a4fa448286f88033144c37680e72c2e1e5c28985e71066495417f8d92801f00c428985e725de04dc92a90fb33860bfc05940058032005c2268c4f004a001409a819b143a003c4fb805d05fa010a02ec019004a00142268c4f026a066c50e800f08d1010e0ba820d0d561b8a007c1350f02113404482e3002e0b1c91880432f520e0c0328175059a08c435d865100ea1c943384005943a009422692c3189e02240078dc500ba00140018d4300f601ac4fb83a505520d5c3c2800502ee0834455940d0ff221648a088290fae239cab281790dca359c0aa86b706ce093c6a5407b801e113462792c300ba00146e18dc5004a006400b8089072a001c3978105058e01ec105817480f7003c03d91950f0204d203dc09102ba0464547405d80320e0c052840d0875009622692c3189e272c0128a1d001e3714003833b067a0c946a18d2f2f0e359a012c9cb0032005c09a819b143a00944fb806511de05d2012ca1d026a113404482e3004a272c00c8017058e019411881750d5a6a62012c01907060092016c135020e26b403d89b280331134020400b802e002c28685130b16269416389f701fa5b94106841910b21f5c01681f7003204bc02e402db23a1cc49358b228033162c00b80190016074404b8953019200b204bc58b0032074416382a704de025a02ed26b1429006602e85130132143402d82a1054a02c405b96e5003200040e4810f0181017628980990a1a005ca31835f2c660a9407083a7074a092cb009277079e040200cc46501c20cbc1d383a51e566394125830101b60064c5e805d248e117cb8d40998a1a0b1c019835f2f6e0b7c884400b80de002a04ac4010d8615ba046c64f229901ee35586de80ef031ca5e407384162964bda4071979e01aa029c04300a6001a037c2890072016a036c41d04c100e601c806d0afe146401e806d0afe00dc2b6806f051200e401b987100e20e6c0a489cb09ae49dc120837080e301bc01c9871007e1e6414497d70fe6018c3cc91fb03d600fcc7183c7079209f4c0a84d72f0e173a037c06f007a01b42bf807280df01b401b8289041e018c03780712c06154445188cf026a18f49f08739042a4c0c4c1407180ee25a403883d913e501de05580b900f6154c05083d9036d) (q (ReplayFast.packedGroup 6 0x4bc00989a90d8202540c98364802b2f9c4f89595004d004e4ce800b12a600340098a1d07820e8a009d7510f32063436489cb08420c9a004c219026a48ac45088850322021404e81cf025e002482889f1070653544d4844b001f04d49c4970d084a549c4d34003826a48ac45388d51146233c0378c050c7a4f8433989cb0be610141cd839500062874b1f8de9010a276a005c001143e068400382d9000a11340068001026a002c0ca8319001e035412382c7137e100c32894c729be004c09a863b0c6e4e4c450877b07de1c944e585592b2e175416683c10d7e4dda009c135000e002c007800d027200040d0831905b206543bd9285114647fc94b8247058e26fc32888a1240619e42a581df03760362007c195026a0824083400b800e00644d281350ef6068400382d9000a0034000800b001e26fc32880cb0026005c00a8a2b0e0e006c4f780212892565c4f181570b424e042ee8035143a289c0018799007e1bfa010c13505b21c1c00d80cb0ca2100c00c877b089a4bdc04d809f004200943f088d111ea06d433b93e3247623fc0b685d50c6e1b643459376804b032c3288403240622642b8922f0a4e054c31480bc8037032c00d401581960b6409a801513de656400dc3dd0036008609c92be80370f74065865108061dec030801b104a211447d802b056223fc131401b8fd207a40b49296802b032c09a865103420b64a58825f002a06bc41281570fd2278cacb94490cf1005e065800703420b64002844d026a06140bf8181030628ac4f797a72962005441292030fa2234407880f327c6027c0d181a500c2109c3d1810910da1fe4b8c84ed282a3d22009c1a112fd003e163800c8017113409a80d500764e4c45388d50f9e228490185550ef6194402592b72f8e032c91793e3056216e42ec947d1026452c8b194770c020e3435d8044800f003400397a900622874000800b0026003c09a87812d7e279a009c00d000e48c4001803100a2257a005c00d006201a2003c00d24620e0c09a8031143a1e0400080a30e520e8c0e1800b058e0b44105962527e6019c00399bd1429002e002800d0062000439480630192002c883400facae2782002c00d008200c40028a04801b04d40d589f7041a003400b82d10042068400e801b25ce004c09a800f1409004e42d88d50dae04d422684a10026284a00dc00133c60034010805b13ee00741f1801b139500860008a1f035627dc1068021134a257c09a92e710ba1fa4035802502725f9c94b8a172a9227b2012c0012b7d00864fb801d07d2257a00ec001143d005e168806b004a003401780170aba04d44fb8a1d0052016cb5e8857119e00041548021142e0074041805712b500be017800d143a0094014805b00024f443ae84a100d60aa4b0e8a1f003b27dc09a96bd10b6235442e88530fa221541c9820d107e04d44fb87890356284ccf189ed019a193c96a8909011a4f1455e857b00fa188c2fc801d0d6a4bec440402f826a00344fb8a1d004a00a40d0800b0a1a26fc03f8a14805328744fb87cb140900960008a1f13ee2874b2f895e804312840064017943a27dc09a96bd10ba214c3e5800d00022844cd1850d09420084512898b2bf100364fb81ab000200344e58a19143e2694d0b92732dee257c00b99e31c724a4a00bc6a700a9005612f826f245e26fa006c9f7071e685a000c017001a272c00089f700660e3c023895e800300344e5800101a6005c00a8041004a00e44d24025801a000400a835f071605246eb4001802e008cb99800d007a0e8c4d28063043200dc00081f1011500064e5912f1bd20ad44788001064d003600b80490f2600f4006973304325eb4001801500c6280401b912f1bd20adc15a8001271600ba011c2c700a90036024800d002b00541638042802b005c50c400d802e00544b1800d1359005600b838b06be008c01e8005004a257c00a806f1bd2018c00f8028802b005c01e80cf002a041a024c017007a65ba01dc2c7137d00ce01e813f00b5009604489a28037015c03540198046006c044806f01420a2401281ab0032018c014c28901c6199c4f891590006272c036883107d6383a012c28903420d7a00dca1900be028400681a1026a25fc89c400d83560a240d0938b001a007c0bd801b00660d746e386a28037007c1448087021613f41ae400d811201bc14481a1003627c4006835f06b9003620d879302f651bc9c582890d461994102800c8037022403782890c7e000c8ac802880330684144835f011201bc6f440158aa604e40d9400f90ba1f4442c87d7042201cc007824c80270204046400f82de04cc09d80f301de02bc03b400d810e0e449c58c5102d6272a004c17300260e0c00481cd00120394009838300ba15b45f3851900325ada004c0e500260e0c02e800d0a8e27dc59c8563001200540078578802b0394009838300ba001c0068b390ada0714a46806b258208040a1856300b644cc13882a71e965e1c119808f08fe14bc36781610b69004e072801300ba001c00a90e9143a051c00c89e10782286200cc0e500ba001c8e08165024207342b68143102a6194011401580ba151c01e856d17ce5bca009c547000e04bc2c5801307360e5c4fb94e90189004e2c58007068e000c072800d00de14640098395083a2804cbf87df058e0a9cce9801502f6030a00ac1bf000e) (ReplayFast.packedGroup 3 0x267450e83c103b9003e0068005003a000c00589530012267c5c48a1d001e0e544e583d72495003e005800d000a001c16c801d0006254c5c48a1d0012267c3848219026a48ac45188cf0002546c031875f0ec2003c0b295cf238205f4016962f05020ae49a286ab02561cd4b5693bb0cda269c21292b4801f001c28c801d001a0014001800b12a600244cf870907fe04d491588a1110a2294473889311521dec0098b89001e28744d495ef0d7256a421285590056272c32789bf072a269c4f88c4b003e52ecb6f4013803a003400280030016254c004899f0e1204d491588a51076224c454877b089a267400a83832c42))) (q (ReplayFast.packedGroup 2 0x2603182a904320644042809d039e41440294003803a154400e800b000e0b64002844d001a04d400182c9020e086401b80110c7a018c154800913961ce4d098fa903da529412380e321be0274acb93ab09d210d472a40098f5e04d2001c00b001a0014003801d0006254c0008009001e004cba8817c8027) (q (ReplayFast.packedGroup 1 0x28743559106801300140038003135a01bc09a80012432002c4b1801d0ef60034ba8803f13962b2c1f686b1027a278c1c2800913de65641a088370e6d) (ReplayFast.packedGroup 0 0x800700460032000c01d000e00140008135000626b490c806f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38245 : (runProg 6 (evenMask 217) (s38245,get4 s38245 0) p38245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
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
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h76 h84 h88 h94 h98 h102 h104 h106 h118 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4217 u20 20) u38 38) u84 84) u102 102)
  have u81 := (R (R (R (R Z4218 u20 20) u38 38) u84 84) u102 102)
  have u33 := (R (R (R (R Z4219 u20 20) u38 38) u84 84) u102 102)
  have u97 := (R (R (R (R Z4220 u20 20) u38 38) u84 84) u102 102)
  have u12 := (R (R (R (R (R Z4928 u20 20) u38 38) u76 76) u84 84) u102 102)
  have u42 := (R (R (R (R (R Z5278 u20 20) u38 38) u84 84) u102 102) u106 106)
  have good : Claims4 f s38245 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,Z7572,(R u1 Z4 1)⟩,⟨(R u79 Z757 79),(R (R Z5266 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6242,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2671 u20 20),(R Z6936 u98 98),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u1 Z212 1),Z3668,(R (R Z7694 u94 94) u98 98),(R u1 Z212 1)⟩,⟨(R Z1071 u81 81),Z5408,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R (R Z1918 u97 97) u102 102),(R (R Z6550 u44 44) u98 98),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u104 Z2902 104),Z7062,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u104 Z392 104),Z3881,(R (R Z7845 u44 44) u122 122),(R u104 Z392 104)⟩,⟨Z1264,Z5731,Z1264,Z1264⟩,⟨Z2235,Z6714,Z2235,Z2235⟩,⟨(R Z3123 u122 122),Z7159,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u15 Z620 15),Z5128,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1393,Z6051,Z1393,Z1393⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6830 u94 94),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3269 63),(R Z7290 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3539,Z7602,(R u1 Z38 1)⟩,⟨(R u79 Z794 79),(R (R Z5286 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1655 u94 94),(R Z6310 u98 98),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2700,(R Z6977 u44 44),Z2700,Z2700⟩⟩,⟨⟨Z261,Z3758,(R Z7727 u94 94),Z261⟩,⟨(R u88 Z1105 88),Z5519,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u104 Z2061 104),Z6590,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z2961 u122 122),(R Z7096 u94 94),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4779 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1293,(R (R Z5803 u38 38) u102 102),Z1293,Z1293⟩,⟨Z2295,(R Z6737 u94 94),Z2295,Z2295⟩,⟨Z3177,Z7190,Z3177,Z3177⟩⟩,⟨⟨Z671,(R (R Z5197 u20 20) u84 84),Z671,Z671⟩,⟨(R Z1443 u76 76),(R Z6095 u118 118),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u49 Z2514 49),(R Z6851 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3316,(R (R Z7361 u98 98) u122 122),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,(R (R Z7641 u94 94) u118 118),(R u1 Z90 1)⟩,⟨(R Z915 u81 81),Z5327,(R Z915 u81 81),(R Z915 u81 81)⟩,⟨Z1809,(R Z6450 u94 94),Z1809,Z1809⟩,⟨Z2775,(R (R Z6999 u98 98) u118 118),Z2775,Z2775⟩⟩,⟨⟨(R Z298 u102 102),Z3799,(R Z7756 u98 98),(R Z298 u102 102)⟩,⟨Z1171,(R (R Z5555 u38 38) u102 102),Z1171,Z1171⟩,⟨(R u42 Z2084 42),(R Z6655 u44 44),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3036 63),Z7114,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z491,Z4855,Z491,Z491⟩,⟨Z1311,Z5958,Z1311,Z1311⟩,⟨Z2344,(R Z6759 u44 44),Z2344,Z2344⟩,⟨(R (R Z3224 u118 118) u122 122),Z7229,(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨Z706,(R (R Z5214 u20 20) u84 84),Z706,Z706⟩,⟨Z1493,Z6139,Z1493,Z1493⟩,⟨(R u49 Z2546 49),(R Z6880 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,(R Z7432 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3620,(R Z7676 u118 118),(R u12 Z146 12)⟩,⟨Z1025,Z5363,Z1025,Z1025⟩,⟨Z1853,(R Z6502 u94 94),Z1853,Z1853⟩,⟨(R u127 Z2847 127),(R Z7034 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3848,(R (R Z7790 u44 44) u122 122),(R u79 Z344 79)⟩,⟨(R u88 Z1232 88),Z5659,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u42 Z2154 42),(R (R Z6685 u44 44) u122 122),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3094 u44 44),(R (R Z7132 u44 44) u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5067 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1356,Z6015,Z1356,Z1356⟩,⟨Z2390,(R Z6808 u98 98),Z2390,Z2390⟩,⟨(R u127 Z3250 127),(R (R Z7256 u98 98) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z733 15),(R (R (R (R Z5238 u20 20) u38 38) u84 84) u102 102),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1512,Z6182,Z1512,Z1512⟩,⟨(R u113 Z2622 113),Z6905,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3451,Z7458,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,(R (R Z7583 u44 44) u94 94),(R u1 Z12 1)⟩,⟨(R u15 Z762 15),(R (R Z5272 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6255 u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2679,Z6943,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z226 65),Z3684,(R Z7702 u94 94),(R u65 Z226 65)⟩,⟨Z1076,Z5417,Z1076,Z1076⟩,⟨(R Z1923 u97 97),(R Z6556 u98 98),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2912,Z7069,Z2912,Z2912⟩⟩,⟨⟨(R u104 Z397 104),Z3886,(R Z7849 u118 118),(R u104 Z397 104)⟩,⟨Z1273,Z5752,Z1273,Z1273⟩,⟨Z2240,(R Z6721 u98 98),Z2240,Z2240⟩,⟨(R u63 Z3128 63),(R Z7163 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z634 15),Z5138,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u12 Z1400 12),(R Z6062 u98 98),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6835 u94 94),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3273 63),(R Z7332 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3553,(R Z7623 u44 44),(R u1 Z42 1)⟩,⟨(R (R Z886 u17 17) u20 20),(R (R Z5302 u20 20) u84 84),(R (R Z886 u17 17) u20 20),(R (R Z886 u17 17) u20 20)⟩,⟨Z1771,Z6338,Z1771,Z1771⟩,⟨(R u49 Z2719 49),(R (R Z6982 u94 94) u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3762,(R (R Z7731 u94 94) u122 122),(R Z271 u38 38)⟩,⟨Z1129,(R (R Z5523 u38 38) u102 102),Z1129,Z1129⟩,⟨(R u104 Z2065 104),(R Z6597 u122 122),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u42 Z2971 42),Z7101,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u65 Z449 65),Z4787,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1297,(R (R Z5811 u38 38) u102 102),Z1297,Z1297⟩,⟨Z2326,Z6742,Z2326,Z2326⟩,⟨Z3190,(R Z7197 u44 44),Z3190,Z3190⟩⟩,⟨⟨Z685,(R (R Z5202 u20 20) u84 84),Z685,Z685⟩,⟨Z1447,Z6106,Z1447,Z1447⟩,⟨(R u113 Z2525 113),(R Z6858 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,(R (R Z7390 u44 44) u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3598,(R (R Z7647 u44 44) u98 98),(R u1 Z104 1)⟩,⟨(R (R Z938 u17 17) u20 20),(R (R Z5331 u38 38) u102 102),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R Z1815 u97 97),Z6462,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2779 u38 38),(R Z7008 u122 122),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u15 Z305 15),Z3814,(R (R Z7760 u44 44) u98 98),(R u15 Z305 15)⟩,⟨(R u88 Z1211 88),Z5581,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6662,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u127 Z3050 127),(R (R Z7118 u94 94) u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4872 u38 38) u102 102),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1322,Z5970,Z1322,Z1322⟩,⟨(R u42 Z2349 42),(R Z6768 u94 94),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R (R (R Z3228 u94 94) u118 118) u122 122),(R (R Z7238 u94 94) u98 98),(R (R (R Z3228 u94 94) u118 118) u122 122),(R (R (R Z3228 u94 94) u118 118) u122 122)⟩⟩,⟨⟨Z715,(R (R Z5225 u20 20) u84 84),Z715,Z715⟩,⟨(R Z1497 u94 94),(R Z6151 u44 44),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2550 49),Z6884,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3380,(R Z7440 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z174,Z3637,(R (R Z7680 u44 44) u118 118),Z174⟩,⟨(R Z1046 u17 17),Z5371,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1864,(R Z6518 u94 94),Z1864,Z1864⟩,⟨Z2855,Z7041,Z2855,Z2855⟩⟩,⟨⟨Z354,Z3861,(R Z7809 u44 44),Z354⟩,⟨Z1236,(R (R Z5679 u38 38) u102 102),Z1236,Z1236⟩,⟨Z2205,(R Z6694 u118 118),Z2205,Z2205⟩,⟨Z3105,(R (R Z7136 u98 98) u122 122),Z3105,Z3105⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5072 u20 20) u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1370,(R Z6023 u118 118),Z1370,Z1370⟩,⟨(R Z2398 u102 102),(R Z6817 u122 122),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3254 127),(R Z7264 u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5247 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1516,(R Z6195 u98 98),Z1516,Z1516⟩,⟨(R u113 Z2633 113),(R Z6912 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3456,(R Z7478 u122 122),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R Z7588 u98 98),(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R (R Z5276 u20 20) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1619,Z6278,Z1619,Z1619⟩,⟨Z2687,(R Z6961 u98 98),Z2687,Z2687⟩⟩,⟨⟨(R u65 Z237 65),Z3718,(R (R Z7718 u44 44) u94 94),(R u65 Z237 65)⟩,⟨Z1084,Z5453,Z1084,Z1084⟩,⟨(R u104 Z2004 104),(R (R Z6563 u98 98) u118 118),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2927 49),Z7073,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4767,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1285 u81 81),(R (R Z5758 u38 38) u102 102),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2276,Z6727,Z2276,Z2276⟩,⟨(R u127 Z3153 127),Z7167,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5164 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u12 Z1410 12),Z6071,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u104 Z2494 104),(R Z6840 u98 98),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3293 127),(R (R Z7348 u44 44) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3560,(R Z7631 u122 122),(R u65 Z62 65)⟩,⟨Z907,(R (R Z5309 u20 20) u84 84),Z907,Z907⟩,⟨(R Z1789 u33 33),Z6402,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2744 113),(R (R Z6990 u94 94) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z281,Z3767,(R Z7737 u98 98),Z281⟩,⟨(R Z1154 u24 24),Z5538,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2075 104),(R Z6610 u44 44),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u42 Z2984 42),(R Z7105 u118 118),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u12 Z460 12),Z4795,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1301,(R (R Z5815 u38 38) u102 102),Z1301,Z1301⟩,⟨Z2330,(R Z6746 u118 118),Z2330,Z2330⟩,⟨Z3196,Z7215,Z3196,Z3196⟩⟩,⟨⟨Z691,(R (R Z5206 u20 20) u84 84),Z691,Z691⟩,⟨Z1464,Z6122,Z1464,Z1464⟩,⟨(R u113 Z2531 113),Z6870,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,(R Z7413 u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3604,(R (R Z7651 u98 98) u122 122),(R u65 Z118 65)⟩,⟨Z960,(R (R Z5343 u38 38) u102 102),Z960,Z960⟩,⟨Z1822,(R Z6475 u44 44),Z1822,Z1822⟩,⟨(R u63 Z2815 63),Z7023,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3826,(R (R Z7764 u98 98) u118 118),(R u15 Z320 15)⟩,⟨(R u88 Z1218 88),Z5605,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2135 u97 97),(R Z6670 u122 122),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3061 127),(R (R Z7123 u44 44) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z512,Z4902,Z512,Z512⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5990 u98 98),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u42 Z2360 42),(R Z6783 u98 98),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3234 63),(R (R Z7246 u94 94) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5230 u20 20) u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1504,Z6158,Z1504,Z1504⟩,⟨Z2594,(R Z6890 u94 94),Z2594,Z2594⟩,⟨Z3397,(R Z7444 u98 98),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3644,(R Z7685 u118 118),(R (R Z191 u76 76) u84 84)⟩,⟨Z1052,Z5380,Z1052,Z1052⟩,⟨(R (R Z1892 u33 33) u38 38),(R (R Z6530 u94 94) u122 122),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R Z2880 u40 40),(R Z7048 u44 44),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3866,(R Z7833 u44 44),(R (R Z377 u24 24) u40 40)⟩,⟨Z1248,Z5706,Z1248,Z1248⟩,⟨Z2217,(R Z6700 u122 122),Z2217,Z2217⟩,⟨Z3115,(R Z7143 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u12 Z586 12),Z5087,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1377,Z6031,Z1377,Z1377⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6821,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7282 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5256 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1520,(R Z6214 u44 44),Z1520,Z1520⟩,⟨Z2645,(R Z6916 u122 122),Z2645,Z2645⟩,⟨Z3463,(R Z7484 u118 118),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3524,(R Z7593 u98 98),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u79 Z787 79),(R (R (R (R Z5281 u20 20) u38 38) u84 84) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1631 u24 24),(R Z6291 u122 122),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2696 u84 84),(R Z6971 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z247,Z3733,(R (R Z7723 u44 44) u94 94),Z247⟩,⟨Z1094,Z5509,Z1094,Z1094⟩,⟨(R u104 Z2010 104),Z6579,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2953 113),Z7079,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4772 u20 20) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1289,Z5785,Z1289,Z1289⟩,⟨(R (R Z2291 u76 76) u106 106),Z6732,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3164 127),(R Z7171 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5193 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1427,(R Z6083 u44 44),Z1427,Z1427⟩,⟨Z2499,(R Z6845 u98 98),Z2499,Z2499⟩,⟨(R u127 Z3297 127),(R Z7354 u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,(R Z7637 u94 94),(R u65 Z67 65)⟩,⟨(R (R Z911 u81 81) u84 84),Z5313,(R (R Z911 u81 81) u84 84),(R (R Z911 u81 81) u84 84)⟩,⟨Z1798,(R Z6430 u44 44),Z1798,Z1798⟩,⟨Z2757,(R Z6995 u98 98),Z2757,Z2757⟩⟩,⟨⟨Z294,Z3774,(R Z7745 u98 98),Z294⟩,⟨(R u88 Z1161 88),(R (R Z5542 u38 38) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z6623 u118 118),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u63 Z3024 63),Z7109,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u42 (R u12 Z472 12) 42),Z4837,(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨Z1305,Z5871,Z1305,Z1305⟩,⟨Z2340,Z6752,Z2340,Z2340⟩,⟨Z3200,(R Z7222 u44 44),Z3200,Z3200⟩⟩,⟨⟨Z696,(R (R Z5210 u20 20) u84 84),Z696,Z696⟩,⟨Z1471,(R Z6130 u98 98),Z1471,Z1471⟩,⟨(R u49 Z2542 49),(R (R Z6876 u44 44) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3341,(R Z7424 u98 98),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,(R Z7659 u122 122),(R u65 Z129 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z5352,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u104 Z1849 104),(R Z6490 u122 122),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u127 Z2837 127),(R (R Z7030 u44 44) u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3831,(R (R (R Z7768 u98 98) u118 118) u122 122),(R u79 Z335 79)⟩,⟨(R u88 Z1228 88),(R (R Z5619 u38 38) u102 102),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u42 Z2144 42),(R Z6678 u44 44),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3073,(R (R Z7127 u94 94) u122 122),Z3073,Z3073⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5061 u20 20) u84 84),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1343,Z6006,Z1343,Z1343⟩,⟨(R Z2372 u38 38),(R Z6791 u118 118),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3244 63),(R (R Z7252 u44 44) u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5234 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1508,(R Z6166 u122 122),Z1508,Z1508⟩,⟨(R u49 Z2598 49),Z6898,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3436,(R Z7449 u98 98),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3654,(R (R Z7689 u94 94) u98 98),(R u1 Z199 1)⟩,⟨Z1059,(R (R Z5386 u38 38) u102 102),Z1059,Z1059⟩,⟨(R Z1897 u33 33),(R Z6538 u98 98),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7056,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z386 104),Z3875,(R Z7839 u122 122),(R u104 Z386 104)⟩,⟨(R Z1257 u17 17),(R (R Z5721 u38 38) u102 102),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2224,(R Z6707 u122 122),Z2224,Z2224⟩,⟨(R Z3119 u122 122),Z7149,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R (R u12 Z590 12) u44 44),Z5105,(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨Z1388,Z6039,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6826,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),(R (R Z7286 u44 44) u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5260 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1526,(R Z6226 u118 118),Z1526,Z1526⟩,⟨Z2658,(R Z6930 u118 118),Z2658,Z2658⟩,⟨Z3488,(R (R Z7488 u118 118) u122 122),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,(R Z7573 u44 44),(R u1 Z5 1)⟩,⟨(R u15 (R u12 Z759 12) 15),(R (R Z5267 u20 20) u84 84),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6246,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2672 u20 20),Z6937,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u1 Z213 1),Z3670,(R (R (R Z7695 u94 94) u98 98) u118 118),(R u1 Z213 1)⟩,⟨(R Z1072 u81 81),Z5413,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R (R Z1919 u97 97) u102 102),(R (R Z6551 u44 44) u98 98),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u88 Z2903 88),Z7065,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u88 Z393 88),Z3882,(R (R Z7846 u44 44) u118 118),(R u88 Z393 88)⟩,⟨Z1265,Z5747,Z1265,Z1265⟩,⟨Z2236,Z6716,Z2236,Z2236⟩,⟨Z3124,Z7160,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z621 15),Z5130,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1394,Z6054,Z1394,Z1394⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6831 u94 94),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3270 63),(R (R Z7292 u118 118) u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3540,(R Z7604 u122 122),(R u1 Z39 1)⟩,⟨(R Z810 u76 76),(R (R Z5288 u20 20) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1735 u33 33) u38 38),(R Z6311 u98 98),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u49 Z2706 49),Z6979,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z268,Z3759,(R (R Z7728 u94 94) u118 118),Z268⟩,⟨Z1108,Z5520,Z1108,Z1108⟩,⟨(R u104 Z2062 104),Z6591,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2966,(R Z7097 u98 98),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4780 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1294,(R (R Z5806 u38 38) u102 102),Z1294,Z1294⟩,⟨Z2314,(R Z6738 u98 98),Z2314,Z2314⟩,⟨Z3182,(R Z7191 u94 94),Z3182,Z3182⟩⟩,⟨⟨Z676,(R (R Z5198 u20 20) u84 84),Z676,Z676⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z6098 u122 122),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2515 49),Z6852,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R Z7365 u44 44),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3593,(R (R Z7642 u94 94) u122 122),(R u1 Z91 1)⟩,⟨Z917,Z5328,Z917,Z917⟩,⟨(R Z1812 u97 97),(R Z6454 u98 98),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2776 u38 38),(R (R Z7000 u98 98) u122 122),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z299 u102 102),Z3800,(R (R Z7757 u98 98) u118 118),(R Z299 u102 102)⟩,⟨Z1174,(R (R Z5558 u38 38) u102 102),Z1174,Z1174⟩,⟨(R u42 Z2086 42),Z6658,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u63 Z3037 63),Z7115,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z502,Z4858,Z502,Z502⟩,⟨Z1314,Z5959,Z1314,Z1314⟩,⟨Z2345,Z6761,Z2345,Z2345⟩,⟨(R (R (R Z3225 u94 94) u118 118) u122 122),(R Z7233 u44 44),(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R (R Z3225 u94 94) u118 118) u122 122)⟩⟩,⟨⟨Z708,(R (R Z5222 u20 20) u84 84),Z708,Z708⟩,⟨(R Z1494 u94 94),Z6146,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2547 49),(R Z6881 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3372,(R Z7433 u122 122),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3632,(R Z7677 u122 122),(R u12 Z152 12)⟩,⟨Z1038,(R (R Z5364 u38 38) u102 102),Z1038,Z1038⟩,⟨(R u104 Z1861 104),(R Z6511 u94 94),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u127 Z2849 127),(R Z7035 u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3854,Z7791,(R u79 Z346 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5662,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u42 Z2155 42),(R (R Z6686 u44 44) u122 122),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z3095 u44 44),(R Z7133 u98 98),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5069 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1364,Z6018,Z1364,Z1364⟩,⟨(R (R Z2395 u102 102) u106 106),Z6809,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3251 127),(R Z7260 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5243 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1513,Z6186,Z1513,Z1513⟩,⟨(R u113 Z2623 113),(R Z6906 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3452,(R Z7459 u118 118),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3503,(R Z7585 u94 94),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u15 (R u12 Z763 12) 15),(R (R Z5273 u20 20) u84 84),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6258,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2681,(R Z6944 u118 118),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z227 65),Z3686,(R (R Z7704 u94 94) u122 122),(R u65 Z227 65)⟩,⟨Z1081,Z5418,Z1081,Z1081⟩,⟨Z1977,(R Z6558 u98 98),Z1977,Z1977⟩,⟨(R u49 Z2914 49),Z7070,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4751 u20 20) u84 84),(R Z7850 u122 122),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1274,(R (R Z5753 u38 38) u102 102),Z1274,Z1274⟩,⟨Z2241,Z6722,Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R Z7164 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z643,Z5147,Z643,Z643⟩,⟨Z1401,(R Z6063 u98 98),Z1401,Z1401⟩,⟨(R u104 Z2491 104),(R Z6836 u94 94),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u63 Z3274 63),(R Z7338 u44 44),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3555,(R (R Z7625 u44 44) u118 118),(R u1 Z43 1)⟩,⟨(R (R Z887 u17 17) u20 20),(R (R Z5303 u20 20) u84 84),(R (R Z887 u17 17) u20 20),(R (R Z887 u17 17) u20 20)⟩,⟨(R Z1786 u33 33),(R Z6342 u118 118),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2738 113),(R (R Z6987 u44 44) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3763,(R (R (R Z7732 u94 94) u118 118) u122 122),(R Z272 u38 38)⟩,⟨Z1141,Z5531,Z1141,Z1141⟩,⟨(R u104 Z2066 104),(R Z6598 u122 122),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u42 Z2977 42),(R Z7102 u44 44),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u65 Z450 65),Z4788,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1298,(R (R Z5812 u38 38) u102 102),Z1298,Z1298⟩,⟨Z2327,(R Z6743 u44 44),Z2327,Z2327⟩,⟨Z3192,Z7198,Z3192,Z3192⟩⟩,⟨⟨Z688,(R (R Z5203 u20 20) u84 84),Z688,Z688⟩,⟨Z1452,Z6110,Z1452,Z1452⟩,⟨(R u113 Z2526 113),Z6860,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3321,(R (R Z7391 u44 44) u122 122),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3601,(R Z7648 u98 98),(R u65 Z115 65)⟩,⟨(R (R Z940 u17 17) u20 20),Z5336,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z1817 u97 97),Z6470,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u63 Z2808 63),(R Z7011 u44 44),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3816,(R (R (R Z7761 u44 44) u98 98) u118 118),(R u15 Z308 15)⟩,⟨(R u88 Z1212 88),Z5587,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R (R Z2131 u97 97) u106 106),Z6663,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u127 Z3051 127),(R Z7119 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4874 u38 38) u102 102),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1328,Z5978,Z1328,Z1328⟩,⟨Z2352,Z6776,Z2352,Z2352⟩,⟨(R (R (R Z3229 u94 94) u118 118) u122 122),(R (R Z7243 u44 44) u94 94),(R (R (R Z3229 u94 94) u118 118) u122 122),(R (R (R Z3229 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R Z718 u94 94),(R (R (R (R Z5226 u20 20) u38 38) u84 84) u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1501,Z6154,Z1501,Z1501⟩,⟨(R u49 Z2551 49),Z6886,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3392,(R Z7441 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3639,(R (R Z7681 u44 44) u122 122),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1048 u17 17),Z5372,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z1868 u98 98),(R Z6519 u94 94),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2859,(R Z7042 u94 94),Z2859,Z2859⟩⟩,⟨⟨Z364,Z3862,(R (R Z7811 u44 44) u122 122),Z364⟩,⟨Z1239,Z5698,Z1239,Z1239⟩,⟨(R Z2211 u44 44),(R Z6695 u118 118),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3106,(R Z7140 u44 44),Z3106,Z3106⟩⟩,⟨⟨(R u12 Z573 12),Z5074,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1371,(R Z6026 u122 122),Z1371,Z1371⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6818 u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3255 127),(R Z7267 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5248 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1517,Z6198,Z1517,Z1517⟩,⟨(R u113 Z2634 113),Z6913,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3458,(R Z7479 u44 44),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3519,(R Z7589 u98 98),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),(R (R (R (R Z5277 u20 20) u38 38) u84 84) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1627 u24 24),Z6282,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2690,(R Z6966 u44 44),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z238 65),Z3719,(R Z7719 u94 94),(R u65 Z238 65)⟩,⟨Z1085,Z5456,Z1085,Z1085⟩,⟨(R u104 Z2006 104),(R (R Z6566 u98 98) u122 122),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2930 49),Z7074,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4768 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1286 u81 81),(R (R Z5759 u38 38) u102 102),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2285,Z6728,Z2285,Z2285⟩,⟨(R u127 Z3154 127),(R Z7168 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z648 79),Z5188,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u12 Z1413 12),Z6078,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u104 Z2495 104),(R Z6842 u98 98),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3294 127),(R Z7350 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3561,(R (R Z7632 u118 118) u122 122),(R u65 Z63 65)⟩,⟨Z908,(R (R Z5310 u20 20) u84 84),Z908,Z908⟩,⟨(R Z1791 u33 33),(R Z6410 u98 98),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2745 113),(R (R Z6991 u94 94) u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z284,Z3769,(R (R Z7739 u98 98) u118 118),Z284⟩,⟨(R u88 Z1156 88),Z5539,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2076 104),(R Z6611 u44 44),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2987,(R Z7106 u122 122),Z2987,Z2987⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),Z4798,(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,⟨Z1302,(R (R Z5816 u38 38) u102 102),Z1302,Z1302⟩,⟨Z2331,(R Z6747 u122 122),Z2331,Z2331⟩,⟨Z3197,(R Z7216 u94 94),Z3197,Z3197⟩⟩,⟨⟨Z693,(R (R Z5207 u20 20) u84 84),Z693,Z693⟩,⟨Z1465,(R Z6125 u94 94),Z1465,Z1465⟩,⟨(R u113 Z2534 113),(R Z6873 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,(R Z7421 u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R Z7655 u44 44),(R u65 Z126 65)⟩,⟨Z961,Z5348,Z961,Z961⟩,⟨Z1828,(R Z6476 u44 44),Z1828,Z1828⟩,⟨(R u63 Z2824 63),(R Z7026 u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3828,(R (R Z7765 u98 98) u122 122),(R u79 Z328 79)⟩,⟨(R u88 Z1222 88),Z5606,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u42 Z2141 42),(R Z6671 u122 122),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3062 127),(R Z7124 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z5057 u20 20) u84 84),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5991 u98 98),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u42 Z2361 42),Z6784,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3237 63),(R (R Z7247 u94 94) u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5231 u20 20) u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1505,(R Z6162 u118 118),Z1505,Z1505⟩,⟨(R u49 Z2595 49),(R Z6891 u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3399,(R Z7445 u98 98),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3645,(R Z7686 u122 122),(R (R Z192 u76 76) u84 84)⟩,⟨Z1053,Z5381,Z1053,Z1053⟩,⟨(R (R Z1893 u33 33) u38 38),(R (R Z6531 u94 94) u122 122),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7052 u122 122),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3868,(R (R Z7835 u44 44) u118 118),(R (R Z378 u24 24) u40 40)⟩,⟨Z1251,Z5707,Z1251,Z1251⟩,⟨Z2218,(R Z6702 u118 118),Z2218,Z2218⟩,⟨Z3116,(R Z7144 u122 122),Z3116,Z3116⟩⟩,⟨⟨(R (R u12 Z587 12) u44 44),Z5102,(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,⟨Z1381,Z6034,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6823,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7283 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5257 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1521,Z6218,Z1521,Z1521⟩,⟨Z2647,(R Z6921 u94 94),Z2647,Z2647⟩,⟨Z3464,(R Z7485 u122 122),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3525,(R Z7594 u98 98),Z35⟩,⟨(R u79 Z788 79),(R (R (R (R Z5282 u20 20) u38 38) u84 84) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u88 Z1649 88),Z6298,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2697 u84 84),(R Z6972 u98 98),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z249,Z3735,(R (R Z7724 u44 44) u94 94),Z249⟩,⟨Z1095,Z5510,Z1095,Z1095⟩,⟨(R u104 Z2013 104),(R Z6582 u44 44),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2955 113),(R Z7080 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4773 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1290,(R (R Z5791 u38 38) u102 102),Z1290,Z1290⟩,⟨(R (R Z2292 u76 76) u106 106),Z6733,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3165 127),(R (R Z7172 u118 118) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5194 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1433,Z6087,Z1433,Z1433⟩,⟨Z2503,(R (R Z6846 u98 98) u118 118),Z2503,Z2503⟩,⟨(R u127 Z3298 127),(R Z7356 u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,(R (R Z7638 u44 44) u94 94),(R u65 Z69 65)⟩,⟨(R (R Z912 u81 81) u84 84),Z5314,(R (R Z912 u81 81) u84 84),(R (R Z912 u81 81) u84 84)⟩,⟨Z1799,Z6438,Z1799,Z1799⟩,⟨Z2764,(R (R Z6996 u44 44) u98 98),Z2764,Z2764⟩⟩,⟨⟨(R Z295 u102 102),Z3793,(R (R Z7746 u98 98) u118 118),(R Z295 u102 102)⟩,⟨(R u88 Z1162 88),Z5547,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6626 u122 122),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u63 Z3025 63),Z7110,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u42 (R u12 Z474 12) 42),Z4838,(R u42 (R u12 Z474 12) 42),(R u42 (R u12 Z474 12) 42)⟩,⟨Z1306,Z5872,Z1306,Z1306⟩,⟨Z2341,(R Z6753 u94 94),Z2341,Z2341⟩,⟨Z3201,(R Z7226 u122 122),Z3201,Z3201⟩⟩,⟨⟨Z697,(R (R Z5211 u20 20) u84 84),Z697,Z697⟩,⟨Z1490,(R Z6131 u98 98),Z1490,Z1490⟩,⟨(R u49 Z2543 49),(R (R Z6877 u44 44) u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,Z7426,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3617,(R Z7662 u44 44),(R u65 Z130 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z5353,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 Z1850 104),(R (R Z6494 u94 94) u98 98),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2840 127),Z7031,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3832,(R Z7782 u44 44),(R u79 Z340 79)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z5621 u38 38) u102 102),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u42 Z2145 42),(R Z6679 u44 44),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3082,(R Z7128 u98 98),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5062 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1349,Z6007,Z1349,Z1349⟩,⟨Z2377,(R Z6792 u122 122),Z2377,Z2377⟩,⟨(R u63 Z3247 63),(R Z7253 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5235 u20 20) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1509,(R Z6167 u122 122),Z1509,Z1509⟩,⟨(R u49 Z2609 49),(R Z6899 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3437,(R Z7450 u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3661,(R (R Z7691 u94 94) u98 98),(R u1 Z200 1)⟩,⟨Z1063,(R (R Z5387 u38 38) u102 102),Z1063,Z1063⟩,⟨Z1912,(R Z6539 u98 98),Z1912,Z1912⟩,⟨(R u104 Z2891 104),(R Z7057 u94 94),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3878,(R Z7841 u122 122),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1259 u17 17),(R (R Z5722 u38 38) u102 102),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2225,(R (R Z6710 u118 118) u122 122),Z2225,Z2225⟩,⟨(R Z3120 u122 122),(R Z7150 u118 118),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R u12 Z591 12) u44 44),Z5114,(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,⟨Z1389,Z6042,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6827 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),Z7287,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5262 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1553,(R Z6230 u122 122),Z1553,Z1553⟩,⟨Z2664,(R Z6931 u122 122),Z2664,Z2664⟩,⟨Z3489,(R Z7567 u94 94),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3498,(R Z7577 u122 122),(R u1 Z8 1)⟩,⟨(R u15 Z760 15),(R (R (R (R Z5268 u20 20) u38 38) u84 84) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6250 u94 94),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2673 u20 20),(R Z6941 u44 44),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u65 Z221 65),Z3680,(R (R (R Z7696 u94 94) u98 98) u122 122),(R u65 Z221 65)⟩,⟨(R Z1074 u81 81),Z5414,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6554 u98 98),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7066 u118 118),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 Z394 104),Z3883,(R (R Z7847 u44 44) u122 122),(R u104 Z394 104)⟩,⟨Z1267,Z5749,Z1267,Z1267⟩,⟨Z2237,Z6719,Z2237,Z2237⟩,⟨(R u63 Z3125 63),(R Z7161 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z622 15),Z5136,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u12 Z1397 12),(R Z6058 u94 94),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R Z2477 u44 44),(R Z6833 u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3271 63),(R Z7296 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3542,(R Z7611 u122 122),(R u1 Z40 1)⟩,⟨Z864,(R (R Z5291 u20 20) u84 84),Z864,Z864⟩,⟨Z1765,Z6314,Z1765,Z1765⟩,⟨(R u49 Z2707 49),(R Z6980 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3760,(R (R Z7729 u94 94) u122 122),(R Z269 u38 38)⟩,⟨(R u88 Z1114 88),Z5521,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u104 Z2063 104),(R Z6594 u118 118),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u42 Z2968 42),Z7098,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4782 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1295,(R (R Z5807 u38 38) u102 102),Z1295,Z1295⟩,⟨Z2318,Z6739,Z2318,Z2318⟩,⟨Z3186,(R Z7192 u98 98),Z3186,Z3186⟩⟩,⟨⟨Z679,(R (R (R (R Z5199 u20 20) u38 38) u84 84) u102 102),Z679,Z679⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6099 u122 122),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2518 49),(R Z6854 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,(R Z7387 u122 122),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,(R Z7643 u98 98),(R u1 Z92 1)⟩,⟨Z934,Z5329,Z934,Z934⟩,⟨(R Z1813 u97 97),(R Z6455 u98 98),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R Z2777 u38 38),Z7006,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z300,Z3810,(R (R Z7758 u98 98) u122 122),Z300⟩,⟨Z1181,Z5565,Z1181,Z1181⟩,⟨Z2102,Z6659,Z2102,Z2102⟩,⟨(R u127 Z3045 127),(R Z7116 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4859 u38 38) u102 102),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1316,Z5962,Z1316,Z1316⟩,⟨Z2347,(R Z6762 u118 118),Z2347,Z2347⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z7236 u118 118),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨Z710,(R (R Z5223 u20 20) u84 84),Z710,Z710⟩,⟨(R Z1495 u94 94),Z6147,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2548 49),(R Z6882 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,(R (R Z7434 u94 94) u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3633,(R Z7678 u44 44),(R u12 Z159 12)⟩,⟨(R Z1044 u17 17),Z5369,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R u104 Z1862 104),(R (R Z6514 u44 44) u94 94),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u127 Z2850 127),(R (R Z7036 u118 118) u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z349,Z3858,(R Z7794 u118 118),Z349⟩,⟨(R u88 (R Z1234 u84 84) 88),Z5671,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R u42 Z2156 42),(R (R Z6687 u44 44) u122 122),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3096 u44 44),(R Z7134 u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5070 u20 20) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1366,Z6019,Z1366,Z1366⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6813 u44 44),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3252 127),Z7262,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5245 u20 20) u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1514,(R Z6190 u94 94),Z1514,Z1514⟩,⟨(R u113 Z2624 113),(R Z6907 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3454,(R Z7460 u122 122),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R (R Z7586 u94 94) u118 118),(R u65 Z19 65)⟩,⟨(R u15 (R u12 Z764 12) 15),(R (R Z5274 u20 20) u84 84),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1606,Z6270,Z1606,Z1606⟩,⟨Z2684,(R Z6945 u122 122),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z232 65),Z3688,(R Z7709 u94 94),(R u65 Z232 65)⟩,⟨Z1082,Z5427,Z1082,Z1082⟩,⟨(R Z2001 u40 40),(R Z6559 u98 98),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2920 49),(R Z7071 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4757,(R (R Z7851 u118 118) u122 122),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1282 u81 81),(R (R Z5755 u38 38) u102 102),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2273,Z6725,Z2273,Z2273⟩,⟨(R u127 Z3151 127),(R (R Z7165 u44 44) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5148 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u12 Z1404 12),Z6067,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2492,(R (R Z6837 u94 94) u118 118),Z2492,Z2492⟩,⟨(R u127 Z3291 127),(R Z7341 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3557,(R (R Z7626 u44 44) u122 122),(R u1 Z44 1)⟩,⟨(R (R Z888 u17 17) u20 20),(R (R Z5307 u20 20) u84 84),(R (R Z888 u17 17) u20 20),(R (R Z888 u17 17) u20 20)⟩,⟨(R Z1787 u33 33),(R Z6346 u122 122),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2739 113),(R Z6988 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3764,(R Z7735 u98 98),(R Z273 u38 38)⟩,⟨Z1142,Z5532,Z1142,Z1142⟩,⟨(R u104 Z2073 104),(R Z6599 u122 122),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2978,Z7103,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z452 65),Z4789,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1299,(R (R Z5813 u38 38) u102 102),Z1299,Z1299⟩,⟨Z2328,Z6744,Z2328,Z2328⟩,⟨Z3194,Z7199,Z3194,Z3194⟩⟩,⟨⟨Z689,(R (R Z5204 u20 20) u84 84),Z689,Z689⟩,⟨Z1454,Z6111,Z1454,Z1454⟩,⟨(R u113 Z2527 113),(R Z6862 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3322,(R Z7393 u118 118),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3602,(R Z7649 u98 98),(R u65 Z116 65)⟩,⟨(R (R Z941 u17 17) u20 20),Z5339,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1818,(R Z6473 u44 44),Z1818,Z1818⟩,⟨(R u63 Z2811 63),(R Z7015 u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3817,(R (R (R Z7762 u44 44) u98 98) u122 122),(R u15 Z309 15)⟩,⟨(R u88 Z1216 88),(R (R Z5589 u38 38) u102 102),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6666 u118 118),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u127 Z3056 127),(R Z7120 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4875 u38 38) u102 102),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1335 u94 94),Z5982,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u42 Z2354 42),Z6781,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3232 63),(R Z7244 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5227 u20 20) u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1502,Z6155,Z1502,Z1502⟩,⟨(R u113 Z2571 113),Z6888,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3394,(R (R Z7442 u94 94) u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3641,(R Z7683 u118 118),(R Z189 u76 76)⟩,⟨(R Z1049 u17 17),(R (R Z5373 u38 38) u102 102),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z1871,(R Z6522 u94 94),Z1871,Z1871⟩,⟨Z2860,(R Z7043 u98 98),Z2860,Z2860⟩⟩,⟨⟨(R Z375 u40 40),Z3863,Z7812,(R Z375 u40 40)⟩,⟨Z1242,Z5700,Z1242,Z1242⟩,⟨(R Z2212 u44 44),(R Z6698 u122 122),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3107,Z7141,Z3107,Z3107⟩⟩,⟨⟨(R u12 Z576 12),Z5078,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨Z1375,(R Z6027 u122 122),Z1375,Z1375⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6819 u98 98),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3256 127),(R Z7278 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z5249 u20 20) u38 38) u84 84) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1518,Z6202,Z1518,Z1518⟩,⟨(R u113 Z2635 113),Z6914,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3460,(R (R Z7481 u44 44) u118 118),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R Z7591 u98 98),(R u65 Z25 65)⟩,⟨(R u15 Z768 15),(R (R (R (R Z5279 u20 20) u38 38) u84 84) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1629,(R Z6286 u118 118),Z1629,Z1629⟩,⟨Z2694,(R Z6969 u118 118),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z239 65),Z3721,(R Z7720 u94 94),(R u65 Z239 65)⟩,⟨Z1086,Z5484,Z1086,Z1086⟩,⟨(R u104 Z2007 104),(R (R Z6567 u98 98) u122 122),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2932 49),(R Z7077 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4770 u20 20) u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1287 u81 81),(R (R Z5760 u38 38) u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2289 u106 106),(R Z6729 u118 118),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3162 127),(R Z7169 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z656 79),Z5191,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1421,Z6079,Z1421,Z1421⟩,⟨(R u104 Z2497 104),(R (R Z6843 u44 44) u98 98),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3295 127),(R (R Z7351 u94 94) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3566,(R (R Z7633 u94 94) u98 98),(R u65 Z64 65)⟩,⟨Z909,(R (R Z5311 u20 20) u84 84),Z909,Z909⟩,⟨Z1796,(R Z6411 u98 98),Z1796,Z1796⟩,⟨(R Z2750 u118 118),(R Z6992 u98 98),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z287,Z3771,(R (R Z7740 u98 98) u122 122),Z287⟩,⟨(R u88 Z1158 88),Z5540,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6615,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u63 Z3019 63),(R Z7107 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z4804 u38 38) u102 102),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1303,Z5824,Z1303,Z1303⟩,⟨Z2338,Z6749,Z2338,Z2338⟩,⟨Z3198,(R Z7217 u98 98),Z3198,Z3198⟩⟩,⟨⟨Z694,(R (R Z5208 u20 20) u84 84),Z694,Z694⟩,⟨Z1467,(R Z6126 u94 94),Z1467,Z1467⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z6874 u44 44),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨Z3327,(R Z7422 u122 122),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,Z7657,(R u65 Z127 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z5350,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1834,Z6478,Z1834,Z1834⟩,⟨(R u63 Z2826 63),(R Z7028 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3829,(R (R Z7766 u98 98) u118 118),(R u79 Z331 79)⟩,⟨(R u88 Z1223 88),(R (R Z5608 u38 38) u102 102),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u42 Z2142 42),(R Z6674 u44 44),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3063 127),(R Z7125 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z5059 u20 20) u84 84),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5994,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2364,(R Z6788 u44 44),Z2364,Z2364⟩,⟨(R u63 Z3238 63),(R Z7248 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5232 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1506,(R Z6163 u118 118),Z1506,Z1506⟩,⟨(R u49 Z2596 49),Z6895,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3432,(R Z7447 u98 98),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3649,(R (R Z7687 u118 118) u122 122),(R (R Z193 u76 76) u84 84)⟩,⟨Z1057,(R (R Z5382 u38 38) u102 102),Z1057,Z1057⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6534 u98 98),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7053,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3873,(R (R Z7836 u44 44) u122 122),(R (R Z379 u24 24) u40 40)⟩,⟨Z1254,(R (R Z5708 u38 38) u102 102),Z1254,Z1254⟩,⟨Z2219,(R Z6703 u118 118),Z2219,Z2219⟩,⟨Z3117,(R Z7147 u44 44),Z3117,Z3117⟩⟩,⟨⟨(R (R u12 Z588 12) u44 44),Z5103,(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨Z1382,Z6035,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6824 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7284 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5258 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1522,Z6219,Z1522,Z1522⟩,⟨Z2652,(R Z6922 u98 98),Z2652,Z2652⟩,⟨Z3465,(R Z7486 u118 118),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3536,(R (R Z7595 u98 98) u118 118),(R u1 Z36 1)⟩,⟨(R u79 Z792 79),(R (R (R (R Z5283 u20 20) u38 38) u84 84) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u88 Z1650 88),Z6302,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2698 u84 84),Z6973,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨Z250,Z3742,(R (R (R Z7725 u44 44) u94 94) u118 118),Z250⟩,⟨Z1096,Z5517,Z1096,Z1096⟩,⟨Z2016,(R Z6583 u44 44),Z2016,Z2016⟩,⟨(R u113 Z2956 113),(R Z7081 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4774 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1291,(R (R Z5794 u38 38) u102 102),Z1291,Z1291⟩,⟨(R Z2293 u76 76),Z6735,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u127 Z3166 127),(R Z7177 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5195 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6090,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2509 49),(R (R Z6847 u98 98) u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3299 127),(R (R Z7357 u44 44) u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3577,(R Z7639 u94 94),(R Z87 u98 98)⟩,⟨(R (R Z913 u81 81) u84 84),Z5316,(R (R Z913 u81 81) u84 84),(R (R Z913 u81 81) u84 84)⟩,⟨Z1800,(R Z6442 u118 118),Z1800,Z1800⟩,⟨Z2768,(R Z6997 u98 98),Z2768,Z2768⟩⟩,⟨⟨(R Z296 u102 102),Z3794,(R (R Z7754 u44 44) u98 98),(R Z296 u102 102)⟩,⟨Z1167,Z5550,Z1167,Z1167⟩,⟨(R u104 Z2081 104),(R Z6627 u122 122),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u63 Z3030 63),Z7112,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z4841,(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨Z1307,Z5887,Z1307,Z1307⟩,⟨Z2342,(R Z6754 u98 98),Z2342,Z2342⟩,⟨Z3202,(R Z7227 u94 94),Z3202,Z3202⟩⟩,⟨⟨Z702,(R (R Z5212 u20 20) u84 84),Z702,Z702⟩,⟨Z1491,Z6135,Z1491,Z1491⟩,⟨(R u49 Z2544 49),Z6878,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,Z7428,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3618,(R Z7673 u44 44),Z139⟩,⟨(R Z969 u81 81),(R (R Z5354 u38 38) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 Z1851 104),(R (R Z6495 u94 94) u98 98),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2841 127),(R Z7032 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3842,(R Z7788 u44 44),(R u79 Z341 79)⟩,⟨(R u88 (R Z1230 u84 84) 88),Z5651,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R u42 Z2146 42),(R (R Z6682 u44 44) u118 118),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3086,(R Z7129 u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5063 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1350,(R Z6010 u44 44),Z1350,Z1350⟩,⟨Z2378,Z6806,Z2378,Z2378⟩,⟨(R u127 Z3248 127),(R Z7254 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5236 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1510,Z6170,Z1510,Z1510⟩,⟨(R u49 Z2610 49),(R Z6900 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3445,(R (R Z7451 u98 98) u118 118),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3663,(R (R (R Z7692 u44 44) u94 94) u98 98),(R u1 Z201 1)⟩,⟨Z1064,(R (R Z5388 u38 38) u102 102),Z1064,Z1064⟩,⟨Z1913,(R Z6546 u98 98),Z1913,Z1913⟩,⟨(R u88 Z2892 88),(R Z7058 u98 98),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z390,Z3879,(R (R Z7842 u118 118) u122 122),Z390⟩,⟨(R Z1260 u17 17),(R (R Z5723 u38 38) u102 102),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2230,(R (R Z6711 u118 118) u122 122),Z2230,Z2230⟩,⟨(R Z3121 u122 122),(R Z7151 u122 122),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z618,Z5115,Z618,Z618⟩,⟨Z1390,Z6043,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6828 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),(R Z7288 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5264 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6231 u122 122),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2669 u20 20),Z6934,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3491,(R Z7568 u98 98),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3500,(R (R Z7578 u94 94) u98 98),(R u1 Z9 1)⟩,⟨(R u15 Z761 15),(R (R Z5269 u20 20) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6254 u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2678,Z6942,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z225 65),Z3683,(R (R Z7700 u44 44) u94 94),(R u65 Z225 65)⟩,⟨(R Z1075 u81 81),Z5416,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6555 u98 98),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7067 u122 122),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3885,(R (R (R Z7848 u44 44) u118 118) u122 122),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1268,Z5751,Z1268,Z1268⟩,⟨Z2238,(R Z6720 u94 94),Z2238,Z2238⟩,⟨(R u63 Z3127 63),(R Z7162 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z630 15),Z5137,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1398,(R Z6059 u94 94),Z1398,Z1398⟩,⟨(R Z2478 u40 40),(R (R Z6834 u44 44) u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3272 63),(R Z7331 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3543,(R Z7622 u122 122),(R u1 Z41 1)⟩,⟨(R (R Z885 u17 17) u20 20),(R (R Z5299 u20 20) u84 84),(R (R Z885 u17 17) u20 20),(R (R Z885 u17 17) u20 20)⟩,⟨Z1770,(R Z6330 u44 44),Z1770,Z1770⟩,⟨(R u49 Z2718 49),(R Z6981 u122 122),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3761,(R (R Z7730 u94 94) u118 118),(R Z270 u38 38)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5522,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u104 Z2064 104),(R Z6595 u118 118),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2969,Z7099,Z2969,Z2969⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4783 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1296,(R (R Z5810 u38 38) u102 102),Z1296,Z1296⟩,⟨Z2319,Z6740,Z2319,Z2319⟩,⟨Z3188,Z7193,Z3188,Z3188⟩⟩,⟨⟨Z683,(R (R Z5200 u20 20) u84 84),Z683,Z683⟩,⟨(R (R Z1446 u76 76) u84 84),Z6102,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z6855 u122 122),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨Z3319,(R Z7389 u44 44),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3596,(R Z7646 u98 98),(R u1 Z102 1)⟩,⟨Z935,Z5330,Z935,Z935⟩,⟨(R Z1814 u97 97),Z6458,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R Z2778 u38 38),(R Z7007 u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u15 Z302 15),Z3813,(R (R Z7759 u44 44) u98 98),(R u15 Z302 15)⟩,⟨(R u88 Z1210 88),Z5576,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2121,Z6660,Z2121,Z2121⟩,⟨(R u127 Z3049 127),(R Z7117 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4868 u38 38) u102 102),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1317,Z5966,Z1317,Z1317⟩,⟨Z2348,(R Z6763 u122 122),Z2348,Z2348⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7237 u122 122),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z712,(R (R Z5224 u20 20) u84 84),Z712,Z712⟩,⟨(R Z1496 u94 94),(R Z6150 u44 44),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2549 49),(R (R Z6883 u118 118) u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3378,(R (R Z7439 u44 44) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3635,(R Z7679 u44 44),(R Z164 u20 20)⟩,⟨(R Z1045 u17 17),Z5370,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R u104 Z1863 104),(R (R Z6515 u44 44) u94 94),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2852 127),Z7040,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z353,Z3860,(R Z7795 u122 122),Z353⟩,⟨Z1235,(R (R Z5676 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2189,Z6691,Z2189,Z2189⟩,⟨(R Z3097 u44 44),(R (R Z7135 u98 98) u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5071 u20 20) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1369,(R Z6022 u118 118),Z1369,Z1369⟩,⟨(R Z2397 u106 106),Z6815,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3253 127),(R Z7263 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5246 u20 20) u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1515,(R Z6194 u98 98),Z1515,Z1515⟩,⟨(R u113 Z2632 113),Z6908,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3455,(R Z7467 u122 122),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R (R Z7587 u94 94) u122 122),(R u65 Z20 65)⟩,⟨(R u15 (R u12 Z765 12) 15),(R (R Z5275 u20 20) u84 84),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1618,(R Z6274 u44 44),Z1618,Z1618⟩,⟨Z2685,(R Z6960 u94 94),Z2685,Z2685⟩⟩,⟨⟨(R u65 Z233 65),Z3716,(R (R Z7711 u94 94) u122 122),(R u65 Z233 65)⟩,⟨Z1083,Z5442,Z1083,Z1083⟩,⟨(R Z2002 u40 40),(R (R Z6562 u98 98) u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2921 49),(R Z7072 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z406,(R (R Z4759 u38 38) u102 102),(R (R Z7852 u118 118) u122 122),Z406⟩,⟨(R Z1283 u81 81),(R (R Z5757 u38 38) u102 102),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2274,(R Z6726 u44 44),Z2274,Z2274⟩,⟨(R u127 Z3152 127),(R (R Z7166 u44 44) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z646 79),Z5156,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u12 Z1406 12),Z6070,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2493,(R (R Z6838 u94 94) u122 122),Z2493,Z2493⟩,⟨(R u127 Z3292 127),(R (R Z7343 u94 94) u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3559,(R Z7629 u122 122),(R u1 Z45 1)⟩,⟨(R Z889 u17 17),(R (R Z5308 u20 20) u84 84),(R Z889 u17 17),(R Z889 u17 17)⟩,⟨(R Z1788 u33 33),(R Z6347 u122 122),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2743 113),(R Z6989 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z275,Z3765,(R (R Z7736 u44 44) u98 98),Z275⟩,⟨(R Z1153 u24 24),(R (R Z5533 u38 38) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2074 104),Z6607,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u42 Z2981 42),Z7104,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨Z459,(R (R Z4790 u38 38) u102 102),Z459,Z459⟩,⟨Z1300,(R (R Z5814 u38 38) u102 102),Z1300,Z1300⟩,⟨Z2329,Z6745,Z2329,Z2329⟩,⟨Z3195,(R Z7200 u118 118),Z3195,Z3195⟩⟩,⟨⟨Z690,(R (R Z5205 u20 20) u84 84),Z690,Z690⟩,⟨Z1455,Z6118,Z1455,Z1455⟩,⟨(R u113 Z2530 113),(R Z6869 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R Z7412 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3603,(R (R Z7650 u98 98) u118 118),(R u65 Z117 65)⟩,⟨(R Z943 u17 17),Z5341,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z1821,(R Z6474 u44 44),Z1821,Z1821⟩,⟨(R u63 Z2814 63),(R Z7022 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3823,(R Z7763 u98 98),(R u15 Z314 15)⟩,⟨(R u88 Z1217 88),Z5597,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z6667 u118 118),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u127 Z3057 127),(R Z7122 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4900,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5986 u94 94),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2358,(R Z6782 u94 94),Z2358,Z2358⟩,⟨(R u63 Z3233 63),(R Z7245 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z5229 u20 20) u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1503,Z6156,Z1503,Z1503⟩,⟨(R (R (R Z2593 u98 98) u118 118) u122 122),Z6889,(R (R (R Z2593 u98 98) u118 118) u122 122),(R (R (R Z2593 u98 98) u118 118) u122 122)⟩,⟨Z3395,(R (R Z7443 u94 94) u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3642,(R Z7684 u122 122),(R Z190 u84 84)⟩,⟨Z1051,Z5378,Z1051,Z1051⟩,⟨Z1887,(R (R Z6526 u94 94) u118 118),Z1887,Z1887⟩,⟨Z2870,Z7047,Z2870,Z2870⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3864,(R (R Z7817 u118 118) u122 122),(R (R Z376 u24 24) u40 40)⟩,⟨Z1247,Z5704,Z1247,Z1247⟩,⟨(R Z2214 u44 44),(R Z6699 u122 122),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3114,Z7142,Z3114,Z3114⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z5079 u38 38) u102 102),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1376,Z6030,Z1376,Z1376⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6820,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),Z7279,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5254 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1519,Z6210,Z1519,Z1519⟩,⟨(R u113 Z2636 113),(R Z6915 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3462,(R (R Z7482 u44 44) u122 122),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3522,(R (R Z7592 u44 44) u98 98),(R u65 Z28 65)⟩,⟨(R u79 Z786 79),(R (R (R (R Z5280 u20 20) u38 38) u84 84) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1630 u24 24),(R Z6290 u122 122),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2695 u84 84),(R Z6970 u122 122),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z244,Z3722,(R (R Z7722 u94 94) u122 122),Z244⟩,⟨Z1093,Z5486,Z1093,Z1093⟩,⟨(R u104 Z2009 104),Z6571,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2952 113),Z7078,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4771 u20 20) u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1288,Z5779,Z1288,Z1288⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6730 u122 122),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3163 127),(R Z7170 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z657 79),Z5192,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1424,(R Z6082 u44 44),Z1424,Z1424⟩,⟨(R u104 Z2498 104),(R Z6844 u98 98),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3296 127),(R (R Z7352 u94 94) u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3570,(R Z7634 u94 94),(R u65 Z66 65)⟩,⟨Z910,(R (R Z5312 u20 20) u84 84),Z910,Z910⟩,⟨Z1797,Z6414,Z1797,Z1797⟩,⟨Z2755,(R Z6993 u98 98),Z2755,Z2755⟩⟩,⟨⟨Z290,Z3773,(R (R Z7743 u44 44) u98 98),Z290⟩,⟨(R u88 Z1159 88),Z5541,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6618,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u63 Z3023 63),(R Z7108 u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u12 Z471 12),Z4825,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1304,Z5869,Z1304,Z1304⟩,⟨Z2339,Z6751,Z2339,Z2339⟩,⟨Z3199,Z7218,Z3199,Z3199⟩⟩,⟨⟨Z695,(R (R Z5209 u20 20) u84 84),Z695,Z695⟩,⟨Z1470,(R Z6127 u94 94),Z1470,Z1470⟩,⟨Z2541,(R Z6875 u44 44),Z2541,Z2541⟩,⟨Z3328,(R Z7423 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,(R Z7658 u118 118),(R u65 Z128 65)⟩,⟨(R (R Z965 u81 81) u84 84),Z5351,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z6486 u118 118),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u127 Z2834 127),(R (R Z7029 u44 44) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3830,(R (R Z7767 u98 98) u122 122),(R u79 Z334 79)⟩,⟨(R u88 Z1224 88),Z5611,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u42 Z2143 42),(R Z6675 u44 44),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3071,(R (R Z7126 u94 94) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5060 u20 20) u84 84),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1341,Z5998,Z1341,Z1341⟩,⟨(R u42 Z2367 42),Z6790,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3241 63),(R Z7251 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5233 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1507,(R Z6165 u122 122),Z1507,Z1507⟩,⟨(R u49 Z2597 49),(R Z6896 u44 44),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3434,(R (R Z7448 u44 44) u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z194,Z3651,(R (R Z7688 u94 94) u98 98),Z194⟩,⟨Z1058,(R (R Z5384 u38 38) u102 102),Z1058,Z1058⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6535 u98 98),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7055,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z382 88),Z3874,Z7837,(R u88 Z382 88)⟩,⟨(R Z1256 u17 17),Z5716,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2223,(R Z6706 u122 122),Z2223,Z2223⟩,⟨(R Z3118 u122 122),Z7148,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R (R u12 Z589 12) u44 44),Z5104,(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨Z1387,Z6038,Z1387,Z1387⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6825,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),(R (R Z7285 u44 44) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R (R Z5259 u20 20) u38 38) u84 84) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1525,Z6222,Z1525,Z1525⟩,⟨Z2655,(R Z6927 u44 44),Z2655,Z2655⟩,⟨Z3467,(R Z7487 u122 122),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3538,(R (R Z7596 u98 98) u122 122),(R u1 Z37 1)⟩,⟨(R u79 Z793 79),(R (R (R (R Z5284 u20 20) u38 38) u84 84) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u88 Z1652 88),(R Z6306 u94 94),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R Z2699 u84 84),Z6976,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z258,Z3756,(R (R (R Z7726 u44 44) u94 94) u122 122),Z258⟩,⟨(R u88 Z1103 88),Z5518,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2029,Z6587,Z2029,Z2029⟩,⟨(R u113 Z2958 113),Z7095,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z4775 u20 20) u38 38) u84 84) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1292,(R (R Z5795 u38 38) u102 102),Z1292,Z1292⟩,⟨(R (R Z2294 u76 76) u106 106),Z6736,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3175,(R Z7183 u44 44),Z3175,Z3175⟩⟩,⟨⟨Z669,(R (R Z5196 u20 20) u84 84),Z669,Z669⟩,⟨(R Z1442 u84 84),(R Z6094 u118 118),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2510 49),Z6848,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3300 127),(R (R Z7360 u98 98) u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R Z7640 u94 94),Z88⟩,⟨(R (R Z914 u81 81) u84 84),(R (R Z5318 u38 38) u102 102),(R (R Z914 u81 81) u84 84),(R (R Z914 u81 81) u84 84)⟩,⟨Z1808,(R Z6446 u122 122),Z1808,Z1808⟩,⟨(R Z2774 u38 38),(R Z6998 u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z297 u102 102),Z3795,(R Z7755 u98 98),(R Z297 u102 102)⟩,⟨Z1168,(R (R Z5554 u38 38) u102 102),Z1168,Z1168⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z6654 u44 44),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u63 Z3031 63),(R Z7113 u44 44),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u42 Z478 42),Z4848,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1308,(R Z5915 u98 98),Z1308,Z1308⟩,⟨Z2343,Z6755,Z2343,Z2343⟩,⟨Z3203,(R Z7228 u98 98),Z3203,Z3203⟩⟩,⟨⟨Z704,(R (R (R (R Z5213 u20 20) u38 38) u84 84) u102 102),Z704,Z704⟩,⟨Z1492,Z6138,Z1492,Z1492⟩,⟨(R u49 Z2545 49),(R Z6879 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,(R Z7429 u44 44),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3619,Z7674,Z141⟩,⟨Z1023,Z5362,Z1023,Z1023⟩,⟨Z1852,(R Z6498 u94 94),Z1852,Z1852⟩,⟨(R u127 Z2846 127),(R Z7033 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3847,(R (R Z7789 u44 44) u118 118),(R u79 Z343 79)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5653,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u42 Z2153 42),(R (R Z6683 u44 44) u118 118),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R Z3092 u44 44),(R Z7131 u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R (R Z5064 u20 20) u38 38) u84 84) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1355,(R Z6011 u44 44),Z1355,Z1355⟩,⟨Z2384,(R Z6807 u94 94),Z2384,Z2384⟩,⟨(R u127 Z3249 127),(R (R Z7255 u98 98) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5237 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1511,Z6174,Z1511,Z1511⟩,⟨(R u113 Z2621 113),Z6902,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3446,(R (R Z7452 u98 98) u122 122),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3665,(R (R Z7693 u94 94) u98 98),(R u1 Z211 1)⟩,⟨(R Z1070 u81 81),(R (R Z5389 u38 38) u102 102),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z1917,(R Z6547 u98 98),Z1917,Z1917⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7060,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u88 Z391 88),Z3880,(R (R Z7844 u44 44) u118 118),(R u88 Z391 88)⟩,⟨Z1262,(R (R Z5724 u38 38) u102 102),Z1262,Z1262⟩,⟨Z2231,Z6713,Z2231,Z2231⟩,⟨Z3122,(R Z7158 u44 44),Z3122,Z3122⟩⟩,⟨⟨(R u15 Z619 15),Z5127,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1392,Z6050,Z1392,Z1392⟩,⟨Z2454,(R (R Z6829 u94 94) u98 98),Z2454,Z2454⟩,⟨(R u63 Z3268 63),(R Z7289 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5265 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6234,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2670 u20 20),(R Z6935 u94 94),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3493,Z7569,Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38245 ok38245)
