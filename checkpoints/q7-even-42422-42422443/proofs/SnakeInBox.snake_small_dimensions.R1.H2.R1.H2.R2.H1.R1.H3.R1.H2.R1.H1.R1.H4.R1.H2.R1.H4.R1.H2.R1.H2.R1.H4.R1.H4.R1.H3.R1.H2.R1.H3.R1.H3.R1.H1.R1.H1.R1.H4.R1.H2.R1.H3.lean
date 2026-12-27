import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s36851 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408207) (lf 14094426194) (lf 57349)) (node (lf 10805813393) (lf 1116992774085738550) (lf 882798990016725030) (lf 10805813393)) (node (lf 1062970472097415308) (lf 927851479636181016) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584211051) (lf 8855337974269622157364) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624254603) (lf 3506553) (lf 972870983906312200) (lf 13624254603)) (node (lf 102816619602099) (lf 119857706909780) (lf 120959433146436) (lf 102816619602099)) (node (lf 8191327264458147414166) (lf 8264952078723155656732) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130743) (lf 9150566947541339553850) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570256915) (lf 112163272884248) (lf 6567806579146423091212) (lf 5570256915)) (node (lf 16845856939) (lf 1080943082922672144) (lf 16845856939) (lf 16845856939)) (node (lf 53332555767837) (lf 1080959575597105196) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023663) (lf 1080976068271833164) (lf 2023663) (lf 2023663))) (node (node (lf 14698111115) (lf 119859854393388) (lf 8707745989688981749780) (lf 14698111115)) (node (lf 7896134315035445444742) (lf 1116978477548142616) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693605) (lf 6715425586424339398702) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 1062926485121654796) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335431) (lf 3178841) (lf 1004421478253002834) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 1008913531397734458) (lf 1098993765584617510) (lf 88255274414894044026257412)) (node (lf 102158438020456222141603906) (lf 117653516222488) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8855513644349823500462) (lf 9150548929844295155764) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 81000834017453136196747268) (lf 734172510832263184) (lf 972886377069330440) (lf 81000834017453136196747268)) (node (lf 64324987412517) (lf 1080983768276009050) (lf 118760544075846) (lf 64324987412517)) (node (lf 66526963769429) (lf 7527136358968959959068) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956283609) (lf 8855355995265201438784) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 29139004497941) (lf 878297595318222876) (lf 9002893890470824935436) (lf 29139004497941)) (node (lf 516151) (lf 8855247882485865283600) (lf 516151) (lf 516151)) (node (lf 14832738461) (lf 918834384642424876) (lf 14832738461) (lf 14832738461)) (node (lf 2105537) (lf 981902372551442516) (lf 2105537) (lf 2105537))) (node (node (lf 121506572230797) (lf 900827139535339566) (lf 8117540251321749930004) (lf 121506572230797)) (node (lf 14564270277) (lf 837765192095219736) (lf 14564270277) (lf 14564270277)) (node (lf 16040911047) (lf 7527136368864564609070) (lf 16040911047) (lf 16040911047)) (node (lf 3391789) (lf 1098983322371915796) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 909804095508938760) (lf 2483200005)) (node (lf 8633913991695749628042) (lf 1008911880586788928) (lf 115460130095146) (lf 8633913991695749628042)) (node (lf 51132995625029) (lf 819740897712635932) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846332147) (lf 900819986669961270) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973579) (lf 918841536031588368) (lf 990910671452045320) (lf 1140973579)) (node (lf 30239992635415) (lf 900799095143333904) (lf 9003074068540780544074) (lf 30239992635415)) (node (lf 1117015867454570696) (lf 918820091528314908) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846332125) (lf 8855446067257749012544) (lf 16846332125) (lf 16846332125))) (node (node (lf 1237015) (lf 107212853379100) (lf 8117540246923703418892) (lf 1237015)) (node (lf 1630403) (lf 900799095949033488) (lf 1630403) (lf 1630403)) (node (lf 12987084341976450662432) (lf 1080969471201902636) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3482023) (lf 9150666044325327929434) (lf 3482023) (lf 3482023))) (node (node (lf 778273) (lf 837768497676632116) (lf 972870983906312228) (lf 778273)) (node (lf 129206509461643) (lf 1008905279020367896) (lf 129206509461643) (lf 129206509461643)) (node (lf 1925227) (lf 1116988373153251374) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 801734198536060970) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133315338245) (lf 3408241) (lf 107756703219720) (lf 40133315338245)) (node (lf 1071961176664260750) (lf 927853686511222860) (lf 115460666966066) (lf 1071961176664260750)) (node (lf 1761367) (lf 7379481341585722294300) (lf 1761367) (lf 1761367)) (node (lf 13724918087123332661300) (lf 8043645209526441345082) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 7600842263877932630150) (lf 10939105304) (lf 76968364376076) (lf 7600842263877932630150)) (node (lf 8120705049) (lf 7600761199080276983824) (lf 9003074072938827055186) (lf 8120705049)) (node (lf 121510733373595) (lf 1116978477548601372) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 1117002666804412488) (lf 1056879) (lf 1056879))) (node (node (lf 5972893717) (lf 107214597963820) (lf 945837291111497748) (lf 5972893717)) (node (lf 1630279) (lf 8855419019271705673744) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 113255335444524) (lf 1925349) (lf 1925349)) (node (lf 3490065) (lf 134153237331976) (lf 3490065) (lf 3490065))) (node (node (lf 1564823) (lf 1116999922052169780) (lf 972888576092618788) (lf 1564823)) (node (lf 59929625468941) (lf 918836583665713176) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722662989) (lf 9150422829054728552500) (lf 62129722662989) (lf 62129722662989)) (node (lf 3293509) (lf 1004418178778546244) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548869) (lf 3539279) (lf 14496292952) (lf 548869)) (node (lf 1008911880453062800) (lf 900822190994817082) (lf 13153894438) (lf 1008911880453062800)) (node (lf 12322920488879339913230) (lf 1080973869248479256) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449960527) (lf 8265060178308352278580) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624369291) (lf 3359103) (lf 1062947375842476040) (lf 13624369291)) (node (lf 133603213631667) (lf 131952334995540) (lf 8117513256112264724548) (lf 133603213631667)) (node (lf 1777753) (lf 7527091322972686172188) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 7527172407557188288576) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 117658683621400) (lf 7969759128750899150860) (lf 12013707411)) (node (lf 12953542837) (lf 7084333429808762830864) (lf 12953542837) (lf 12953542837)) (node (lf 105180088500219139439820828) (lf 864790088797028396) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1958079) (lf 9150548943038434689100) (lf 1958079) (lf 1958079))) (node (node (lf 15944730714125) (lf 131954482479148) (lf 8117459186528457113620) (lf 15944730714125)) (node (lf 1646665) (lf 105557411594264) (lf 1646665) (lf 1646665)) (node (lf 1941733) (lf 8264952088618760306734) (lf 1941733) (lf 1941733)) (node (lf 3227941) (lf 860285395295158292) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3391835) (lf 1099000918718709842) (lf 1597579)) (node (lf 10847144912192639614982) (lf 1116999922454822970) (lf 97867943788586) (lf 10847144912192639614982)) (node (lf 102158438020456222074355730) (lf 136347495596056) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1657395039200723052) (lf 9150666023434607001652) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 112710479093899) (lf 783715955024183312) (lf 972888576092618760) (lf 112710479093899)) (node (lf 7852171285) (lf 1080987066810892384) (lf 8707809067571555745862) (lf 7852171285)) (node (lf 66526426865689) (lf 8043645193033766928412) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056315) (lf 9150512907644345892928) (lf 2056315) (lf 2056315))) (node (node (lf 46732801187861) (lf 878301993364799516) (lf 8117477196528920117260) (lf 46732801187861)) (node (lf 1564855) (lf 819734302656217104) (lf 1564855) (lf 1564855)) (node (lf 778331) (lf 1116992771199516716) (lf 778331) (lf 778331)) (node (lf 17248821441) (lf 1008926169741606996) (lf 17248821441) (lf 17248821441))) (node (node (lf 121506840682645) (lf 95668451049518) (lf 9003001981259928535060) (lf 121506840682645)) (node (lf 58829174317131) (lf 927837185984806936) (lf 58829174317131) (lf 58829174317131)) (node (lf 16711999689) (lf 8855301942174068244526) (lf 16711999689) (lf 16711999689)) (node (lf 3408175) (lf 1564708) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 81366276538376) (lf 13221601413)) (node (lf 59926403915789) (lf 1116998271643877440) (lf 134151828045866) (lf 59926403915789)) (node (lf 46734814781461) (lf 918820090991181852) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 8265060179407863906358) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154239499) (lf 107212048072720) (lf 1098999263142838280) (lf 3154239499)) (node (lf 135252682399922) (lf 981863889643962384) (lf 134154512400466) (lf 135252682399922)) (node (lf 1117015867454570696) (lf 8855355975473992138780) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17248985325) (lf 918844280784126024) (lf 17248985325) (lf 17248985325))) (node (node (lf 12282159251) (lf 1008895937198424092) (lf 9003001976861882023948) (lf 12282159251)) (node (lf 46734412161093) (lf 918813494458548240) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764448) (lf 963880277192015916) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260681) (lf 122605478772744) (lf 3260681) (lf 3260681))) (node (node (lf 778255) (lf 918833290969448500) (lf 11945787428) (lf 778255)) (node (lf 8634058123378647646346) (lf 864791188308672536) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040960235) (lf 7084369478396991160372) (lf 16040960235) (lf 16040960235)) (node (lf 3350935) (lf 990896932791222314) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205138888510980100) (lf 3506545) (lf 118753161674760) (lf 9740205138888510980100)) (node (lf 12953444497) (lf 1008918479804039244) (lf 134152364916786) (lf 12953444497)) (node (lf 103366625961301253300994070) (lf 8043564128240474112028) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712114405) (lf 7527172404258653405242) (lf 16712114405) (lf 16712114405))) (node (node (lf 1224988445433233416) (lf 95668450738200) (lf 891789696731217932) (lf 1224988445433233416)) (node (lf 1405189058732654616) (lf 9150287701274697891856) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 8191345281055680184474) (lf 8265123215508996046876) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974959) (lf 8265123239698251857992) (lf 974959) (lf 974959))) (node (node (lf 1269787) (lf 107215269134380) (lf 7305676346494193844244) (lf 1269787)) (node (lf 98530627489893313900199942) (lf 85764859985944) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925351) (lf 119852807913516) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 1004396184787566604) (lf 3293461) (lf 3293461))) (node (node (lf 8191210140627507527822) (lf 878307492667850806) (lf 14496235556) (lf 8191210140627507527822)) (node (lf 130306960629963) (lf 1080966172666970136) (lf 130306960629963) (lf 130306960629963)) (node (lf 13429734148749317144620) (lf 864790090139303988) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3227975) (lf 1062972120760156228) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 14967079004) (lf 77978150488493595035746308)) (node (lf 352291) (lf 927843788759089210) (lf 13288128550) (lf 352291)) (node (lf 1071978770998051014) (lf 963882476215304216) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194343) (lf 8043708256622689763380) (lf 16175194343) (lf 16175194343))) (node (node (lf 15944059559941) (lf 3473791) (lf 13153894408) (lf 15944059559941)) (node (lf 8929043885775664726162) (lf 981902379597906006) (lf 8707836088069808390212) (lf 8929043885775664726162)) (node (lf 48934106603545) (lf 7084387479601361141788) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147509) (lf 8265042170506912530496) (lf 8121147509) (lf 8121147509))) (node (node (lf 12013756563) (lf 123158389325848) (lf 8707664920497642422284) (lf 12013756563)) (node (lf 1532061) (lf 6862999522521609830416) (lf 1532061) (lf 1532061)) (node (lf 15101305051) (lf 963869282075574316) (lf 15101305051) (lf 15101305051)) (node (lf 8658034785) (lf 9150593979034708475980) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127537679366701088780) (lf 878300895061114926) (lf 115458653700116) (lf 85837127537679366701088780)) (node (lf 48933166948361) (lf 5637505048) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676933) (lf 819750795330633774) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 12819005460) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3178845) (lf 1062970471157170268) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 918841539252813888) (lf 107763548586026) (lf 90068884478223274941366282)) (node (lf 981902380672499858) (lf 1117010363385823256) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1974511) (lf 7379562420672666271798) (lf 1974511) (lf 1974511))) (node (node (lf 112710479093893) (lf 819744752043212816) (lf 14496235528) (lf 112710479093893)) (node (lf 134702322573461) (lf 1117024659922944112) (lf 115462277578826) (lf 134702322573461)) (node (lf 66526426767385) (lf 7527172387765978988572) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056411) (lf 1080969471202066496) (lf 2056411) (lf 2056411))) (node (node (lf 83418980840616371454885892) (lf 878307490923020316) (lf 118756651761676) (lf 83418980840616371454885892)) (node (lf 1581217) (lf 9150422809263519252496) (lf 1581217) (lf 1581217)) (node (lf 1827035) (lf 1008908577555300396) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 1117015860944044116) (lf 3219847) (lf 3219847))) (node (node (lf 10537312397) (lf 981891932828155950) (lf 311332) (lf 10537312397)) (node (lf 99740291233316286277107722) (lf 1116988373152940056) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16711983305) (lf 8265042160611307880494) (lf 16711983305) (lf 16711983305)) (node (lf 3277107) (lf 122610042732580) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 9932275720) (lf 2617319431)) (node (lf 1433647) (lf 109964249694280) (lf 9003074050948594499626) (lf 1433647)) (node (lf 51133264076821) (lf 981870486713892892) (lf 51133264076821) (lf 51133264076821)) (node (lf 9224480056519836713138) (lf 1008906378532257846) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956871) (lf 981891930814890000) (lf 7231790286609372577804) (lf 9731956871)) (node (lf 3691421721) (lf 702640709660016656) (lf 129757136912476) (lf 3691421721)) (node (lf 67626206978123) (lf 8043708243428550230044) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105565) (lf 8855355999663247949896) (lf 2105565) (lf 2105565))) (node (node (lf 14429905047) (lf 1116982328255512604) (lf 882786895388770324) (lf 14429905047)) (node (lf 97926681115943859833552900) (lf 9150503874056812068880) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 1117002666804314156) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 107758515421192) (lf 3244301) (lf 3244301))) (node (node (lf 1319055) (lf 963877534721294388) (lf 13153894436) (lf 1319055)) (node (lf 59928551710789) (lf 100061195714584) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 8264961099116549947444) (lf 16040943819) (lf 16040943819)) (node (lf 3473729) (lf 12819251250) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1812045835) (lf 3277173) (lf 107756703236104) (lf 1812045835)) (node (lf 1974417) (lf 963883583041880142) (lf 108864805060676) (lf 1974417)) (node (lf 135804250415315) (lf 6715425576528734748700) (lf 135804250415315) (lf 135804250415315)) (node (lf 1117027414004498612) (lf 8855337977568157040698) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 9731956877) (lf 100066497314840) (lf 972854491231846412) (lf 9731956877)) (node (lf 67623924883483) (lf 837748699420786704) (lf 67623924883483) (lf 67623924883483)) (node (lf 1810525) (lf 9150593952646429409308) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 9150593976835685220424) (lf 2105591) (lf 2105591))) (node (node (lf 6107127827) (lf 112163272884268) (lf 7231925398996240449556) (lf 6107127827)) (node (lf 118211393167559) (lf 837755296490422296) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990891) (lf 1008923970718318636) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 9395757068) (lf 3391773) (lf 3391773))) (node (node (lf 4362346525) (lf 100066497560630) (lf 972892974139195428) (lf 4362346525)) (node (lf 121509793800333) (lf 927847081589604376) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429734148748914294828) (lf 8855301945472603127860) (lf 13429734148748914294828) (lf 13429734148748914294828)) (node (lf 3424585) (lf 13288333382) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 15839518828) (lf 1335429)) (node (lf 10773132750418740527108) (lf 963877535123947578) (lf 14496235558) (lf 10773132750418740527108)) (node (lf 8781650092016033906830) (lf 1117004865827602456) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 1008905279020630068) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740957888517) (lf 107215269134371) (lf 1062957271447273480) (lf 24740957888517)) (node (lf 3557187621) (lf 1117010366271782998) (lf 9003074065242245660740) (lf 3557187621)) (node (lf 66526426882121) (lf 8264979100320919928860) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130805) (lf 918839882737614912) (lf 16712130805) (lf 16712130805))) (node (node (lf 1220629) (lf 136352529055768) (lf 7748515293456293724172) (lf 1220629)) (node (lf 1482909) (lf 7600869285471334072336) (lf 1482909) (lf 1482909)) (node (lf 14832853149) (lf 1116991671687872556) (lf 14832853149) (lf 14832853149)) (node (lf 8657838145) (lf 1008919572671791182) (lf 8657838145) (lf 8657838145))) (node (node (lf 10478164982626875768844) (lf 878304193596047406) (lf 134150351650836) (lf 10478164982626875768844)) (node (lf 1477229061188648968) (lf 131948911886360) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 6912794663) (lf 8264979110216524578862) (lf 6912794663) (lf 6912794663)) (node (lf 3326247) (lf 972882532805312532) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3293533) (lf 76968364179464) (lf 4630585349)) (node (lf 837765199679471754) (lf 107215269298240) (lf 7748524317148222898218) (lf 837765199679471754)) (node (lf 51133264076883) (lf 1117015860944044056) (lf 51133264076883) (lf 51133264076883)) (node (lf 7852679251) (lf 8043645207327418089526) (lf 7852679251) (lf 7852679251))) (node (node (lf 918820095555379338) (lf 864780748316999696) (lf 972892974139195400) (lf 918820095555379338)) (node (lf 3691405351) (lf 783705503086870544) (lf 134153975529546) (lf 3691405351)) (node (lf 123709622509769) (lf 8265042150715703230492) (lf 123709622509769) (lf 123709622509769)) (node (lf 16846250203) (lf 9150548936441364922432) (lf 16846250203) (lf 16846250203))) (node (node (lf 98966516703378) (lf 918841536836894748) (lf 7969939272735994298380) (lf 98966516703378)) (node (lf 581699) (lf 8265006115321614434320) (lf 581699) (lf 581699)) (node (lf 12987084341976450695256) (lf 927847081589604396) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3293443) (lf 9150593984532266614870) (lf 3293443) (lf 3293443))) (node (node (lf 8117288054694580748428) (lf 1116988376039227438) (lf 891806189405683748) (lf 8117288054694580748428)) (node (lf 113813212455051) (lf 918833285130780696) (lf 113813212455051) (lf 113813212455051)) (node (lf 2040049) (lf 9150503890549486485550) (lf 2040049) (lf 2040049)) (node (lf 3211577) (lf 134155384815652) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13355901063) (lf 3260781) (lf 1098959680723648520) (lf 13355901063)) (node (lf 11745452175) (lf 1080973872671359048) (lf 108863597101106) (lf 11745452175)) (node (lf 64327672045637) (lf 6641611578635998052380) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724918087124272316468) (lf 9150593966940080570422) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13892706443) (lf 1080971122617221136) (lf 7969660049559096819724) (lf 13892706443)) (node (lf 8120623129) (lf 6862891436130552741904) (lf 8707836095766389784658) (lf 8120623129)) (node (lf 121510733439179) (lf 963856087936303132) (lf 121510733439179) (lf 121510733439179)) (node (lf 1941725) (lf 963880277192114248) (lf 1941725) (lf 1941725))) (node (node (lf 1677910025) (lf 98966985670700) (lf 1062930883167944724) (lf 1677910025)) (node (lf 918844288368394372) (lf 981863889644453904) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 942183) (lf 981896874993221676) (lf 942183) (lf 942183)) (node (lf 3375377) (lf 1826824) (lf 3375377) (lf 3375377))) (node (node (lf 1269903) (lf 1008913530995081268) (lf 1098986069003108388) (lf 1269903)) (node (lf 59928551710733) (lf 1080963973643681816) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 7527109350565335220276) (lf 15772246187) (lf 15772246187)) (node (lf 3178821) (lf 13153894463) (lf 3178821) (lf 3178821)))) (node (node (node (lf 5033517067) (lf 3375481) (lf 134148203528200) (lf 5033517067)) (node (lf 32439284441139) (lf 1080977171206242382) (lf 8707773037675025088580) (lf 32439284441139)) (node (lf 118211661586583) (lf 7527082315773431414812) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 981886979388637242) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 105564055535640) (lf 882782497342275596) (lf 1812111379)) (node (lf 12550824107) (lf 79170474704912) (lf 12550824107) (lf 12550824107)) (node (lf 51133398294605) (lf 864786790262095916) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056439) (lf 9150512914241415659596) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 13086916652) (lf 107762072190996) (lf 14698127515)) (node (lf 118210990497927) (lf 927827290380009496) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990819) (lf 1080983764853276716) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 945860934504169484) (lf 3522845) (lf 3522845))) (node (node (lf 6509830169) (lf 981891933365026870) (lf 1062968266563715108) (lf 6509830169)) (node (lf 990904631520952460) (lf 1008911876090232856) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175177933) (lf 900818887158333492) (lf 16175177933) (lf 16175177933)) (node (lf 3244363) (lf 14966931530) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 90117) (lf 3440975) (lf 14093639762) (lf 90117)) (node (lf 15100813469) (lf 1116999922186387510) (lf 891806189405683750) (lf 15100813469)) (node (lf 1695823) (lf 109956800512024) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 7600977391653600460852) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476787339) (lf 3187075) (lf 1062942977795899400) (lf 11476787339)) (node (lf 100617462112403) (lf 119859854393428) (lf 129755526299716) (lf 100617462112403)) (node (lf 9076798002144061571222) (lf 8855247889082935050268) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 8855446063959214129210) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570453523) (lf 113262784528408) (lf 7231889365801174908940) (lf 5570453523)) (node (lf 102816351084699) (lf 1116971880478507024) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555702301) (lf 1116988373152940076) (lf 53332555702301) (lf 53332555702301)) (node (lf 2023647) (lf 1117004865827668044) (lf 2023647) (lf 2023647))) (node (node (lf 14698373275) (lf 123156241842220) (lf 9002893894868871446548) (lf 14698373275)) (node (lf 8486430125394151096454) (lf 95660598984728) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 7084360467899201519662) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 1062972117002059788) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597575) (lf 3211609) (lf 990907379560972370) (lf 1597575)) (node (lf 56628540137479) (lf 1080966176089964602) (lf 1099008059235991590) (lf 56628540137479)) (node (lf 102157552558725185994768402) (lf 119852807913496) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1974385) (lf 9150566944242804670516) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017453136398098436) (lf 878287698908119056) (lf 1098987168514752520) (lf 81000834017453136398098436)) (node (lf 64324987412501) (lf 1080983770423492698) (lf 120959567364166) (lf 64324987412501)) (node (lf 53332287332377) (lf 7600923335263932383260) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712114393) (lf 9150503900445091135552) (lf 16712114393) (lf 16712114393))) (node (node (lf 46731190542357) (lf 810737553593761820) (lf 108861046964236) (lf 46731190542357)) (node (lf 516143) (lf 9150395787665754980368) (lf 516143) (lf 516143)) (node (lf 1008927827197264028) (lf 100061195714604) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 17249018081) (lf 1008923970718318676) (lf 17249018081) (lf 17249018081))) (node (node (lf 14832345243) (lf 918829992434565166) (lf 8707836061681529323540) (lf 14832345243)) (node (lf 118760746303684) (lf 864786790262095896) (lf 118760746303684) (lf 118760746303684)) (node (lf 16577781959) (lf 864786791604420654) (lf 16577781959) (lf 16577781959)) (node (lf 3457325) (lf 1099000914557960212) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 9395339272) (lf 4630683653)) (node (lf 24741897609229) (lf 1008913531800387648) (lf 118758665027626) (lf 24741897609229)) (node (lf 64327672045651) (lf 837755296490553372) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662547) (lf 8265042165009354391606) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973575) (lf 927831143100301328) (lf 1062968266563715080) (lf 1140973575)) (node (lf 65424633159703) (lf 918813493921251344) (lf 118761349382226) (lf 65424633159703)) (node (lf 123159866687688) (lf 7896125283639350624284) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056437) (lf 9150593972437638709312) (lf 2056437) (lf 2056437))) (node (node (lf 3691192343) (lf 963877533110681628) (lf 8707836057283482812428) (lf 3691192343)) (node (lf 1663171) (lf 8265042144118633463824) (lf 1663171) (lf 1663171)) (node (lf 141302345474265) (lf 1116998268757737516) (lf 141302345474265) (lf 141302345474265)) (node (lf 3383707) (lf 9150666047623862812768) (lf 3383707) (lf 3383707))) (node (node (lf 221207) (lf 878304193998700596) (lf 1062942977795899428) (lf 221207)) (node (lf 8634058124478226456770) (lf 1080962874132037656) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7315742795) (lf 8855446057362144362542) (lf 7315742795) (lf 7315742795)) (node (lf 3440955) (lf 12819185706) (lf 3440955) (lf 3440955)))) (node (node (node (lf 40133852209157) (lf 3441009) (lf 108856349065224) (lf 40133852209157)) (node (lf 1581231) (lf 112163272949836) (lf 118759201898546) (lf 1581231)) (node (lf 48934106587207) (lf 7527055294175667142684) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712114419) (lf 8265006138411358617658) (lf 16712114419) (lf 16712114419))) (node (node (lf 1187857) (lf 4496654360) (lf 765688905285795852) (lf 1187857)) (node (lf 1405158271735988248) (lf 702640712344371216) (lf 8707854113463434182744) (lf 1405158271735988248)) (node (lf 138003407855819) (lf 8043744272225569259548) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056863) (lf 8265105225299742343240) (lf 1056863) (lf 1056863))) (node (node (lf 2214797321) (lf 102265520603180) (lf 1098959680723795988) (lf 2214797321)) (node (lf 47834058006599) (lf 8855446040869469945872) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990885) (lf 1080977167783411756) (lf 1990885) (lf 1990885)) (node (lf 3522833) (lf 860268902083624972) (lf 3522833) (lf 3522833))) (node (node (lf 1826967) (lf 837769597188259894) (lf 1062960569982205988) (lf 1826967)) (node (lf 121509793849541) (lf 102260219002904) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129722662957) (lf 7379562419573154644020) (lf 62129722662957) (lf 62129722662957)) (node (lf 3342661) (lf 972885278027612228) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 90119) (lf 3162451) (lf 14967046232) (lf 90119)) (node (lf 1335331) (lf 900827140340645946) (lf 945863679390810150) (lf 1335331)) (node (lf 131405532717255) (lf 1117002666804314136) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449927727) (lf 8855355988668131672116) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624500363) (lf 3383707) (lf 1098976173398310920) (lf 13624500363)) (node (lf 133602945163411) (lf 131954482479188) (lf 8707809066472044118084) (lf 133602945163411)) (node (lf 53332287348821) (lf 819740899725983772) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577650871) (lf 7600959383852160712768) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 117660831105048) (lf 8707628891700623392780) (lf 14161191059)) (node (lf 1581243) (lf 783705505637187600) (lf 1581243) (lf 1581243)) (node (lf 12839366271999406604316) (lf 900818886352863276) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 9445859000902036996286) (lf 8265123241897275113548) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51129237069837) (lf 136350381572140) (lf 111060607123476) (lf 51129237069837)) (node (lf 48933166964805) (lf 109955994976280) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007269) (lf 8855247898978539700270) (lf 2007269) (lf 2007269)) (node (lf 3260709) (lf 882810540257738772) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3473755) (lf 990910678095855704) (lf 1335443)) (node (lf 1400875) (lf 900825489529700416) (lf 8707664936990316838954) (lf 1400875)) (node (lf 133605361377491) (lf 981902372551442456) (lf 133605361377491) (lf 133605361377491)) (node (lf 202318730371182) (lf 7379535399074901999670) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 86321394720901) (lf 878297594512916496) (lf 990902974870536200) (lf 86321394720901)) (node (lf 64324987297813) (lf 1080987068958376032) (lf 8707854103567829532742) (lf 64324987297813)) (node (lf 66526963769417) (lf 8265006121918684200988) (lf 66526963769417) (lf 66526963769417)) (node (lf 8255135803) (lf 963875879145603136) (lf 8255135803) (lf 8255135803))) (node (node (lf 83417800140907063963435012) (lf 837759151358033948) (lf 8707773006888699510796) (lf 83417800140907063963435012)) (node (lf 1564847) (lf 9150404794865009737744) (lf 1564847) (lf 1564847)) (node (lf 778327) (lf 864793387331960876) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 1080983764853276756) (lf 3162371) (lf 3162371))) (node (node (lf 10805813389) (lf 107214061338670) (lf 9003074038853966594068) (lf 10805813389)) (node (lf 99740291233317385855918146) (lf 95663149137944) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2040039) (lf 9150449847353957941294) (lf 2040039) (lf 2040039)) (node (lf 3457327) (lf 778276) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 801722100888010760) (lf 13221666949)) (node (lf 1351139264859291684) (lf 1116999922857476160) (lf 8707809052178392956970) (lf 1351139264859291684)) (node (lf 64327135158293) (lf 927827290380140572) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315731) (lf 8855355989767643299894) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154239495) (lf 963859940119330832) (lf 666609713080860684) (lf 3154239495)) (node (lf 1107989974220161174) (lf 1008885487810838544) (lf 120960775323736) (lf 1107989974220161174)) (node (lf 136354476007624) (lf 9150503880653881835548) (lf 136354476007624) (lf 136354476007624)) (node (lf 17248985309) (lf 7896125307828606435400) (lf 17248985309) (lf 17248985309))) (node (node (lf 14429642899) (lf 1008913529384468508) (lf 9003074034455920082956) (lf 14429642899)) (node (lf 55531042054213) (lf 7896125277042280857616) (lf 55531042054213) (lf 55531042054213)) (node (lf 9445746397716005191840) (lf 981894675969933356) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293449) (lf 6375653384) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572614215221262) (lf 918841538447507508) (lf 972875381952888868) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 900819985864507416) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846266603) (lf 7379517383576880857140) (lf 16846266603) (lf 16846266603)) (node (lf 3375425) (lf 1062972119015325738) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205143286557491204) (lf 3539313) (lf 129749620129800) (lf 9740205143286557491204)) (node (lf 16174669969) (lf 1080976073842098252) (lf 8117540267814424346674) (lf 16174669969)) (node (lf 103367511432038939215151126) (lf 8264925057125391384604) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114357) (lf 900822185693216826) (lf 16712114357) (lf 16712114357))) (node (node (lf 1224996691971784716) (lf 95662008287256) (lf 909804095509135372) (lf 1224996691971784716)) (node (lf 1531963) (lf 783705503087034384) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 8855419025868775440412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 909407) (lf 8855419050058031251528) (lf 909407) (lf 909407))) (node (node (lf 3959660571) (lf 109962102112300) (lf 93468420816916) (lf 3959660571)) (node (lf 98531217785703672605851654) (lf 783712100156669976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990887) (lf 123151745450028) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 860285394758287372) (lf 3424537) (lf 3424537))) (node (node (lf 1318945) (lf 900827140072210486) (lf 14764703780) (lf 1318945)) (node (lf 121509793849485) (lf 1116994970222805016) (lf 121509793849485) (lf 121509793849485)) (node (lf 110016382146554406048989228) (lf 7896071253637961613364) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3260743) (lf 1098986074036666436) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 15838576703) (lf 1106053)) (node (lf 417827) (lf 927848738104918074) (lf 972886377069330470) (lf 417827)) (node (lf 999912930287337614) (lf 981896874993221656) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194319) (lf 8265069185507607035956) (lf 16175194319) (lf 16175194319))) (node (node (lf 24740957921293) (lf 3506559) (lf 945863679390810120) (lf 24740957921293)) (node (lf 8929061900174174208146) (lf 1008923975214694486) (lf 9002983993249698086980) (lf 8929061900174174208146)) (node (lf 53332287348809) (lf 7379535384781250838556) (lf 53332287348809) (lf 53332287348809)) (node (lf 8658034805) (lf 8855337980866691924032) (lf 8658034805) (lf 8658034805))) (node (node (lf 14161240211) (lf 131952334995480) (lf 9002812825677532119052) (lf 14161240211)) (node (lf 12953493661) (lf 7084360451406527102992) (lf 12953493661) (lf 12953493661)) (node (lf 123709890977949) (lf 981883680853491756) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034753) (lf 9150666036628746534988) (lf 8658034753) (lf 8658034753))) (node (node (lf 10478164982626875818004) (lf 819750800632234030) (lf 118757188632596) (lf 10478164982626875818004)) (node (lf 1477229061188665412) (lf 117653515894808) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 16443547845) (lf 9150404811357684154414) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 9932890132) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3195229) (lf 1098999268176199772) (lf 872488965)) (node (lf 90068884532266470469812234) (lf 927847087293972544) (lf 7969876238833885413418) (lf 90068884532266470469812234)) (node (lf 1089988771729391762) (lf 1080983764853276696) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1974509) (lf 7527136373262611120182) (lf 1974509) (lf 1974509))) (node (node (lf 702640716170477700) (lf 878301992559493136) (lf 14764703752) (lf 702640716170477700)) (node (lf 16443154581) (lf 1117024662070427760) (lf 118760812511306) (lf 16443154581)) (node (lf 103972048137830297584173128) (lf 7600959364060951412764) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2056379) (lf 1116998268757901376) (lf 2056379) (lf 2056379))) (node (node (lf 83418980840616371656237060) (lf 900809546141335580) (lf 120955675049996) (lf 83418980840616371656237060)) (node (lf 2105537) (lf 7379562399781945344016) (lf 2105537) (lf 2105537)) (node (lf 1827031) (lf 1080966172666970156) (lf 1827031) (lf 1827031)) (node (lf 3227907) (lf 1117024657037197396) (lf 3227907) (lf 3227907))) (node (node (lf 121506572181645) (lf 1008901984982138926) (lf 129749620146212) (lf 121506572181645)) (node (lf 99740291233317385788735498) (lf 819754091852234776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040037) (lf 8855337970971087274030) (lf 2040037) (lf 2040037)) (node (lf 3309875) (lf 120959097602084) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 945837291111350280) (lf 4764803079)) (node (lf 11142328850567594852390) (lf 963880284506996808) (lf 107764085456946) (lf 11142328850567594852390)) (node (lf 64327403610181) (lf 1008892084880769052) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 1080963973643927606) (lf 2007157) (lf 2007157))) (node (node (lf 11745239183) (lf 1008895936393117712) (lf 7453151215494289850380) (lf 11745239183)) (node (lf 8120623157) (lf 6420169578360718196752) (lf 134155183489116) (lf 8120623157)) (node (lf 51133398212635) (lf 8265069172313467502620) (lf 51133398212635) (lf 51133398212635)) (node (lf 16443613405) (lf 9150503904843137646664) (lf 16443613405) (lf 16443613405))) (node (node (lf 963870385950048390) (lf 1116999920441557020) (lf 9932406804) (lf 963870385950048390)) (node (lf 125907840344261) (lf 927820693713305616) (lf 125907840344261) (lf 125907840344261)) (node (lf 876645) (lf 927853678659469356) (lf 876645) (lf 876645)) (node (lf 3260685) (lf 111063492804616) (lf 3260685) (lf 3260685))) (node (node (lf 1564833) (lf 981883685752750132) (lf 945863679390810148) (lf 1564833)) (node (lf 42336231399437) (lf 963870381587218456) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 8855256909476329340980) (lf 16040943787) (lf 16040943787)) (node (lf 3506497) (lf 11946156082) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2885787659) (lf 3309941) (lf 311304) (lf 2885787659)) (node (lf 16174817425) (lf 981897981551394894) (lf 8707755023276515573828) (lf 16174817425)) (node (lf 119311441748119) (lf 6862999529118679597084) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 918836584202731578) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 107214597963800) (lf 1062926485121433612) (lf 10805715085)) (node (lf 11584834533905444192282) (lf 864770297587662864) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332555817045) (lf 9150666010240467468316) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105583) (lf 9150666034429723279432) (lf 2105583) (lf 2105583))) (node (node (lf 3959644171) (lf 113260637044780) (lf 97866467393556) (lf 3959644171)) (node (lf 127007486189767) (lf 864776894657298456) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925315) (lf 1080981565829988396) (lf 1925315) (lf 1925315)) (node (lf 3440925) (lf 12818939916) (lf 3440925) (lf 3440925))) (node (node (lf 6509830173) (lf 107214598209590) (lf 1062964968028782628) (lf 6509830173)) (node (lf 130305886822541) (lf 105558753935384) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177963) (lf 9150449850652492824628) (lf 16175177963) (lf 16175177963)) (node (lf 3490121) (lf 14966898758) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 16376127604) (lf 1597573)) (node (lf 10773348927599370608674) (lf 981886984287633466) (lf 14764703782) (lf 10773348927599370608674)) (node (lf 1728595) (lf 113255335444504) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 1080962874132299828) (lf 16040911055) (lf 16040911055))) (node (node (lf 42334217805837) (lf 109964249595939) (lf 1098986069003108360) (lf 42334217805837)) (node (lf 3557187605) (lf 1117010368419266646) (lf 111063962566726) (lf 3557187605)) (node (lf 48934106505241) (lf 8855274910680699322396) (lf 48934106505241) (lf 48934106505241)) (node (lf 136905775554777) (lf 7896125303430559924288) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 15944596496403) (lf 89620667007004) (lf 7969876222341210996748) (lf 15944596496403)) (node (lf 105565599989916) (lf 810727103401459728) (lf 105565599989916) (lf 105565599989916)) (node (lf 15101305037) (lf 837769590141796396) (lf 15101305037) (lf 15101305037)) (node (lf 2105593) (lf 8265123242996786741326) (lf 2105593) (lf 2105593))) (node (node (lf 86322065875085) (lf 864786796906020910) (lf 7969939277134040809492) (lf 86322065875085)) (node (lf 119310502125765) (lf 136347495268376) (lf 119310502125765) (lf 119310502125765)) (node (lf 1958119) (lf 8855274920576303972398) (lf 1958119) (lf 1958119)) (node (lf 3162411) (lf 1004421474092253204) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3342685) (lf 765688905285599240) (lf 1409392645)) (node (lf 1053944579064422562) (lf 963877535526600768) (lf 8707755008982864412714) (lf 1053944579064422562)) (node (lf 48933972369477) (lf 1117024657037197336) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852679219) (lf 8265006136212335362102) (lf 7852679219) (lf 7852679219))) (node (node (lf 918820095354028164) (lf 878307490117713936) (lf 990907372917112840) (lf 918820095354028164)) (node (lf 3691405335) (lf 810727101253746704) (lf 8117513259410799607882) (lf 3691405335)) (node (lf 136904298930391) (lf 8855337961075482624028) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846250171) (lf 8265123235300205346880) (lf 16846250171) (lf 16846250171))) (node (node (lf 98966046916740) (lf 927831143905607708) (lf 8117513225325939146764) (lf 98966046916740)) (node (lf 614467) (lf 8855301925681393827856) (lf 614467) (lf 614467)) (node (lf 12986944728738600517664) (lf 105558753935404) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3318163) (lf 9150666042126304673878) (lf 3318163) (lf 3318163))) (node (node (lf 270363) (lf 1116999921649516590) (lf 909820588183601188) (lf 270363)) (node (lf 129207314784459) (lf 927840484519739416) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974473) (lf 981880382318870574) (lf 1974473) (lf 1974473)) (node (lf 3277113) (lf 93464864047142) (lf 3277113) (lf 3277113)))) (node (node (node (lf 108861718642823) (lf 3342701) (lf 2550431752) (lf 108861718642823)) (node (lf 16040452267) (lf 1080973874818842696) (lf 8707755013380910923826) (lf 16040452267)) (node (lf 51132995510293) (lf 6715398554930970476572) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724918087124272185396) (lf 9150666024534118629430) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 11745222791) (lf 1116982327450206224) (lf 8117234002149041668108) (lf 11745222791)) (node (lf 4362510361) (lf 7084252365015470014480) (lf 9002984000946279481426) (lf 4362510361)) (node (lf 138003542139091) (lf 981870486714220572) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058959936815324) (lf 981894675970031688) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 2214797333) (lf 98960543219756) (lf 1098959680723779604) (lf 2214797333)) (node (lf 8412634141899923931268) (lf 1008885487811330064) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942187) (lf 1008918473160097836) (lf 942187) (lf 942187)) (node (lf 3408145) (lf 115461539381256) (lf 3408145) (lf 3408145))) (node (node (lf 1564827) (lf 1080962877555081268) (lf 13288128548) (lf 1564827)) (node (lf 59929625468997) (lf 1116992771199516696) (lf 59929625468997) (lf 59929625468997)) (node (lf 9224444023324234301610) (lf 837768492375031860) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195205) (lf 13154902084) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9597722763) (lf 3424633) (lf 801734195516096520) (lf 9597722763)) (node (lf 32439284424723) (lf 1080977173353726030) (lf 9002920942854914785348) (lf 32439284424723)) (node (lf 135804116164759) (lf 7600869292068403839004) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130803) (lf 1008908577555513402) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 107215269134360) (lf 9395552268) (lf 3422724115)) (node (lf 12550824091) (lf 963849490866208784) (lf 12550824091) (lf 12550824091)) (node (lf 51133398294557) (lf 900815587817930796) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056431) (lf 963882476215369804) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 117658683621420) (lf 7748515297854340235284) (lf 12550627475)) (node (lf 127008023109831) (lf 85767544340504) (lf 127008023109831) (lf 127008023109831)) (node (lf 8929278100447367282850) (lf 1080987063388209196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 1004418175020449804) (lf 3359007) (lf 3359007))) (node (node (lf 4362346513) (lf 1008913531129298998) (lf 1098997064119549988) (lf 4362346513)) (node (lf 1062962225558880396) (lf 1080969471201902616) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906676941) (lf 7896107282434980642868) (lf 15906676941) (lf 15906676941)) (node (lf 3260747) (lf 1004421477716131914) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 155653) (lf 3457359) (lf 14966997074) (lf 155653)) (node (lf 15100813457) (lf 864793393975787578) (lf 972870983906312230) (lf 15100813457)) (node (lf 43435743043599) (lf 963880277192015896) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 918833285667848244) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624270987) (lf 3219847) (lf 11945787400) (lf 13624270987)) (node (lf 133602945179827) (lf 123156241842260) (lf 134153572876356) (lf 133602945179827)) (node (lf 9076798002144061472918) (lf 9150395794262824747036) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 9150593969139103825978) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659219) (lf 10939432984) (lf 7305676342096147333132) (lf 10134659219)) (node (lf 138001260109995) (lf 6641611572038928285712) (lf 138001260109995) (lf 138001260109995)) (node (lf 51132995575837) (lf 819754091852234796) (lf 51132995575837) (lf 51132995575837)) (node (lf 2023615) (lf 8265105227498765598796) (lf 2023615) (lf 2023615))) (node (node (lf 8043618171440365453450) (lf 123158389325868) (lf 108861583835156) (lf 8043618171440365453450)) (node (lf 8486466154191170060422) (lf 98959536521240) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 7527082325669036064814) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 122605478903828) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 3277145) (lf 1062972121699680338) (lf 1204363)) (node (lf 10846928735012479320070) (lf 1080971125435793466) (lf 7231925411090868355114) (lf 10846928735012479320070)) (node (lf 102158438002440724053245970) (lf 123151745450008) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1657395039200723052) (lf 8855446060660679245876) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 86321394720907) (lf 89619861700624) (lf 13556596744) (lf 86321394720907)) (node (lf 3557072917) (lf 1117012565295038554) (lf 129755660517446) (lf 3557072917)) (node (lf 66526426865737) (lf 864776895999770652) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018073) (lf 8265069192104676802624) (lf 17249018073) (lf 17249018073))) (node (node (lf 46730922074117) (lf 878300893853155356) (lf 8707754992490189996044) (lf 46730922074117)) (node (lf 1581247) (lf 6863008529720864587792) (lf 1581247) (lf 1581247)) (node (lf 1826911) (lf 1008906378532012076) (lf 1826911) (lf 1826911)) (node (lf 17249018049) (lf 1080981565829988436) (lf 17249018049) (lf 17249018049))) (node (node (lf 88521223348365) (lf 918841538044854318) (lf 9002983966861419020308) (lf 88521223348365)) (node (lf 1663051) (lf 900815587817930776) (lf 1663051) (lf 1663051)) (node (lf 16175128777) (lf 8043645202929371578414) (lf 16175128777) (lf 16175128777)) (node (lf 3522861) (lf 122606955348004) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 972854491231649800) (lf 4630814725)) (node (lf 59926403964965) (lf 1080969474624847936) (lf 120957688315946) (lf 59926403964965)) (node (lf 51132995624981) (lf 864776894657429532) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662515) (lf 8855337975369133785142) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 927848735286345744) (lf 1098997064119549960) (lf 3154255887)) (node (lf 135801968418967) (lf 927820693310210064) (lf 120960372670546) (lf 135801968418967)) (node (lf 136354476007638) (lf 8043699236229295472668) (lf 136354476007638) (lf 136354476007638)) (node (lf 2056429) (lf 9150666030031676768320) (lf 2056429) (lf 2056429))) (node (node (lf 5838675991) (lf 981874339434151964) (lf 9002983962463372509196) (lf 5838675991)) (node (lf 1728707) (lf 8855337954478412857360) (lf 1728707) (lf 1728707)) (node (lf 123709890961569) (lf 918844280247222316) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178761) (lf 105012755791880) (lf 3178761) (lf 3178761))) (node (node (lf 221199) (lf 864790095440904244) (lf 1098971775351734308) (lf 221199)) (node (lf 8043708269824413548682) (lf 1116991671687872536) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742763) (lf 9150593962542034059310) (lf 7315742763) (lf 7315742763)) (node (lf 3473723) (lf 11409285162) (lf 3473723) (lf 3473723)))) (node (node (node (lf 40133852274697) (lf 3457393) (lf 294920) (lf 40133852274697)) (node (lf 1433745) (lf 963882483530252364) (lf 120958225186866) (lf 1433745)) (node (lf 65426915254343) (lf 7600842270470639566876) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641320629) (lf 8855301948771138011194) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10035172900632860393480) (lf 13086588952) (lf 801717702841630732) (lf 10035172900632860393480)) (node (lf 1405189058732671028) (lf 8264843985735028801552) (lf 9003002018643323879512) (lf 1405189058732671028)) (node (lf 120410684874907) (lf 8265105201110486532124) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007735) (lf 8855401035659521736776) (lf 1007735) (lf 1007735))) (node (node (lf 5972893705) (lf 107214866432044) (lf 6567806583544469602324) (lf 5972893705)) (node (lf 56630687948871) (lf 9150593946049359642640) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876163) (lf 1117005965339246636) (lf 1876163) (lf 1876163)) (node (lf 3178773) (lf 122604942032908) (lf 3178773) (lf 3178773))) (node (node (lf 1564815) (lf 878304194132918326) (lf 1098989367538040868) (lf 1564815)) (node (lf 130305886871749) (lf 981886979388424216) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 7527136372163099492404) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162439) (lf 1004421477313478724) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155655) (lf 3195219) (lf 14765514844) (lf 155655)) (node (lf 303139) (lf 918836589504331834) (lf 1062957271447273510) (lf 303139)) (node (lf 131405532717199) (lf 927853678659469336) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449731119) (lf 9150503893848021368884) (lf 7449731119) (lf 7449731119))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 891820483057057800) (lf 7453250302387237781643)) (node (lf 6863008549520194945170) (lf 136350381572180) (lf 9002956971651933814852) (lf 6863008549520194945170)) (node (lf 48934106603593) (lf 8264961085922410414108) (lf 48934106603593) (lf 48934106603593)) (node (lf 9150697582724241866934) (lf 900825484228100160) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013723795) (lf 119859854393368) (lf 9002776796880513089548) (lf 12013723795)) (node (lf 12550840477) (lf 9150368766067990708240) (lf 12550840477) (lf 12550840477)) (node (lf 12839352759550854397980) (lf 918833285130780716) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2105473) (lf 9150566957436944203852) (lf 2105473) (lf 2105473))) (node (node (lf 51129237020685) (lf 136352529055788) (lf 7748542319452104507412) (lf 51129237020685)) (node (lf 40136939708425) (lf 112155286667288) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876165) (lf 9150395804158429397038) (lf 1876165) (lf 1876165)) (node (lf 3309861) (lf 891817739512496148) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3490139) (lf 1062972122102333528) (lf 1597587)) (node (lf 32438747504683) (lf 900827140743299136) (lf 9002812842170206535722) (lf 32438747504683)) (node (lf 133605092909203) (lf 1008923970718318616) (lf 133605092909203) (lf 133605092909203)) (node (lf 202318730371180) (lf 837769591886659638) (lf 202318730371180) (lf 202318730371180))) (node (node (lf 112709673787525) (lf 810737552788455440) (lf 1062960569982205960) (lf 112709673787525)) (node (lf 12148170901) (lf 1117015863829921888) (lf 9003002008747719229510) (lf 12148170901)) (node (lf 53332287234073) (lf 8855301932278463594524) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056435) (lf 981890277923520576) (lf 2056435) (lf 2056435))) (node (node (lf 83418980840616371656237074) (lf 878304192388087836) (lf 9002920912068589207564) (lf 83418980840616371656237074)) (node (lf 1581121) (lf 7527109330774125920272) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 918836583665713196) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 1117012562409111636) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682637) (lf 963877534318641198) (lf 93461307244580) (lf 121506840682637)) (node (lf 99739700883462732043010058) (lf 1008901980485435416) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1892553) (lf 7527172397661583638574) (lf 1892553) (lf 1892553)) (node (lf 3506479) (lf 1826852) (lf 3506479) (lf 3506479)))) (node (node (node (lf 107762072780933) (lf 3162467) (lf 882786895388639240) (lf 107762072780933)) (node (lf 1351139264859291660) (lf 918844288233209928) (lf 8117540263416377835562) (lf 1351139264859291660)) (node (lf 51133264076869) (lf 85767544471580) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846315699) (lf 9150503894947532996662) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301985295) (lf 963877532305375248) (lf 6272559594774731063308) (lf 5301985295)) (node (lf 135252682399894) (lf 1080943082922508304) (lf 129756868477016) (lf 135252682399894)) (node (lf 1794139) (lf 927827290783072284) (lf 1794139) (lf 1794139)) (node (lf 2105589) (lf 8043699260418551283784) (lf 2105589) (lf 2105589))) (node (node (lf 12282159239) (lf 1080953531236483100) (lf 765693303332306964) (lf 12282159239)) (node (lf 97926681079912863791333380) (lf 8043699229632225706000) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564941984) (lf 1008916274136809516) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326217) (lf 97862910623752) (lf 3326217) (lf 3326217))) (node (node (lf 1319067) (lf 927848737702264884) (lf 1062947375842476068) (lf 1319067)) (node (lf 1679437) (lf 918834384642424856) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 819754093865517108) (lf 15906726091) (lf 15906726091)) (node (lf 3408193) (lf 1098983323848310826) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205143287027277830) (lf 3178869) (lf 134148203511816) (lf 9740205143287027277830)) (node (lf 1581201) (lf 1117004870861127756) (lf 8707836078174203740210) (lf 1581201)) (node (lf 103367511432038939215052822) (lf 8855220867485170778140) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641205941) (lf 8043681238323460374586) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1224996691971784712) (lf 107214061027352) (lf 9395535884) (lf 1224996691971784712)) (node (lf 32439015923739) (lf 810727101253910544) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029609626) (lf 9150566931048665137180) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138689183988937637950) (lf 9150566955237920948296) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107144219) (lf 109964249595948) (lf 7969759133148945661972) (lf 6107144219)) (node (lf 98531217821732469624815622) (lf 810733698323546136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 131948912214060) (lf 1892547) (lf 1892547)) (node (lf 3473689) (lf 1004410478438940684) (lf 3473689) (lf 3473689))) (node (node (lf 2214830105) (lf 918841538581725238) (lf 15838576676) (lf 2214830105)) (node (lf 130305886871693) (lf 900825483422728216) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429734148749316948012) (lf 8043645206227906461748) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3293511) (lf 1099000917779185732) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 15839256684) (lf 1138821)) (node (lf 1400995) (lf 107214866645050) (lf 1062958370958917670) (lf 1400995)) (node (lf 1071978770998050958) (lf 1008918473160097816) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194287) (lf 9150512901047276126260) (lf 16175194287) (lf 16175194287))) (node (node (lf 42333143965709) (lf 3539327) (lf 972885277557686280) (lf 42333143965709)) (node (lf 8929061901273685835922) (lf 1008923977362178134) (lf 8707854102468317904964) (lf 8929061901273685835922)) (node (lf 66526963769431) (lf 7527109337371195686940) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121131097) (lf 9150485886046581620800) (lf 8121131097) (lf 8121131097))) (node (node (lf 14161436819) (lf 131954482479128) (lf 7453367388276404027404) (lf 14161436819)) (node (lf 1581237) (lf 7379508356586416799760) (lf 1581237) (lf 1581237)) (node (lf 14832853197) (lf 1008905279020367916) (lf 14832853197) (lf 14832853197)) (node (lf 8657969249) (lf 963883575726997582) (lf 8657969249) (lf 8657969249))) (node (node (lf 10478164982626875817996) (lf 878301994572759086) (lf 120956211920916) (lf 10478164982626875817996)) (node (lf 12101460469257547055112) (lf 119852807585816) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1892455) (lf 837765193840148526) (lf 1892455) (lf 1892455)) (node (lf 3260711) (lf 14966489108) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3244381) (lf 666609712007053320) (lf 1409359877)) (node (lf 129205167055019) (lf 927848738507571264) (lf 8707746001783609655338) (lf 129205167055019)) (node (lf 1089990970752647314) (lf 1117012562409111576) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2105585) (lf 7600923349557583544374) (lf 2105585) (lf 2105585))) (node (node (lf 7526974222789667537028) (lf 837759150552727568) (lf 15838576648) (lf 7526974222789667537028)) (node (lf 134152566751380) (lf 702640708586242064) (lf 120959835799626) (lf 134152566751380)) (node (lf 103971162662587912732344344) (lf 900805693018800156) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16846315739) (lf 8265105220901695832128) (lf 16846315739) (lf 16846315739))) (node (node (lf 810733704834072708) (lf 900827138327379996) (lf 129751768203276) (lf 810733704834072708)) (node (lf 1597507) (lf 7527136352371890192400) (lf 1597507) (lf 1597507)) (node (lf 1827023) (lf 900825483422728236) (lf 1827023) (lf 1827023)) (node (lf 3260675) (lf 9150566962934502342742) (lf 3260675) (lf 3260675))) (node (node (lf 14832345237) (lf 1008913530592428078) (lf 801734195516096548) (lf 14832345237)) (node (lf 120410416455883) (lf 864790088797028376) (lf 120410416455883) (lf 120410416455883)) (node (lf 1876169) (lf 9150485876150976970798) (lf 1876169) (lf 1876169)) (node (lf 3326259) (lf 122610311200804) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4765048839) (lf 3178861) (lf 972858889278226440) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 981894683016511560) (lf 8707746006181656166450) (lf 11142328850567594852366)) (node (lf 48933972254741) (lf 1080949679992438812) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528305913909) (lf 1116992771199762486) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13892722831) (lf 1008913528579162128) (lf 81373255860236) (lf 13892722831)) (node (lf 4362526745) (lf 6641530507245635469328) (lf 134156257230956) (lf 4362526745)) (node (lf 104576584825608357357961242) (lf 8855364982673246896156) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2007277) (lf 927851480038883400) (lf 2007277) (lf 2007277))) (node (node (lf 13745439023113) (lf 95668450738220) (lf 945837291111481364) (lf 13745439023113)) (node (lf 112713432342661) (lf 8043708236831480463376) (lf 112713432342661) (lf 112713432342661)) (node (lf 942181) (lf 112155823800364) (lf 942181) (lf 942181)) (node (lf 3293453) (lf 1564680) (lf 3293453) (lf 3293453))) (node (node (lf 1826977) (lf 981891933230809140) (lf 972885277557686308) (lf 1826977)) (node (lf 59929625469003) (lf 981884780365135896) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250187) (lf 9150404814656219037748) (lf 16846250187) (lf 16846250187)) (node (lf 3522881) (lf 990896933328093234) (lf 3522881) (lf 3522881)))) (node (node (node (lf 5033271307) (lf 3342709) (lf 115454224154632) (lf 5033271307)) (node (lf 131954281660560) (lf 1008919577168183374) (lf 111063828348996) (lf 131954281660560)) (node (lf 135804250415303) (lf 7084360458003596869660) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147479) (lf 8265060181606887161914) (lf 8121147479) (lf 8121147479))) (node (node (lf 87970662170764) (lf 102265520603160) (lf 1098955282677268492) (lf 87970662170764)) (node (lf 11585104751532957909018) (lf 900799095143497744) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332555817037) (lf 810743593928343596) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105567) (lf 8265069198701746569292) (lf 2105567) (lf 2105567))) (node (node (lf 6107389979) (lf 113262784528428) (lf 7969795161945964691476) (lf 6107389979)) (node (lf 113812943986823) (lf 900805692213133336) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925283) (lf 1117010363385823276) (lf 1925283) (lf 1925283)) (node (lf 3473693) (lf 9396019212) (lf 3473693) (lf 3473693))) (node (node (lf 2214797329) (lf 963870386754863158) (lf 1098993765584617508) (lf 2214797329)) (node (lf 130306960629901) (lf 963875879145439256) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726093) (lf 7527172400960118521908) (lf 15906726093) (lf 15906726093)) (node (lf 3162443) (lf 13557555274) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138823) (lf 3473751) (lf 16375513183) (lf 1138823)) (node (lf 10773348923200854310916) (lf 981891933633462330) (lf 15838576678) (lf 10773348923200854310916)) (node (lf 50033618231379) (lf 981897974504865816) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911023) (lf 1116991671688134708) (lf 16040911023) (lf 16040911023))) (node (node (lf 80999653353768227677749252) (lf 89619861536784) (lf 13288128520) (lf 80999653353768227677749252)) (node (lf 7852171315) (lf 1008926174237950042) (lf 8707773038774536716358) (lf 7852171315)) (node (lf 66526426882073) (lf 9150422815860589019164) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130777) (lf 8043699256020504772672) (lf 16712130777) (lf 16712130777))) (node (node (lf 46730922074131) (lf 107212853051420) (lf 8117450174931155845132) (lf 46730922074131)) (node (lf 532543) (lf 8043591143241168617488) (lf 532543) (lf 532543)) (node (lf 123709890863261) (lf 864791188308672556) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105585) (lf 8855419053356566134862) (lf 2105585) (lf 2105585))) (node (node (lf 121506572230805) (lf 878307492130979886) (lf 8117513229723985657876) (lf 121506572230805)) (node (lf 13490512069) (lf 810743593928343576) (lf 13490512069) (lf 13490512069)) (node (lf 2023655) (lf 9150422825756193669166) (lf 2023655) (lf 2023655)) (node (lf 3195179) (lf 990896931314827284) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 801717702841434120) (lf 2483134469)) (node (lf 1053937981793255562) (lf 981890282822516800) (lf 9002902914162754109482) (lf 1053937981793255562)) (node (lf 64327403610195) (lf 783712100156801052) (lf 64327403610195) (lf 64327403610195)) (node (lf 7718199347) (lf 8855301946572114755638) (lf 7718199347) (lf 7718199347))) (node (node (lf 918820095555379332) (lf 900827137522073616) (lf 1062964968028782600) (lf 918820095555379332)) (node (lf 3691307031) (lf 819734300642705424) (lf 8707836091368343273546) (lf 3691307031)) (node (lf 136903762043081) (lf 9150485866255372320796) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846119099) (lf 8855419045659984740416) (lf 16846119099) (lf 16846119099))) (node (node (lf 810733704834072708) (lf 927848736091652124) (lf 8707809035685718540300) (lf 810733704834072708)) (node (lf 680003) (lf 9150449830861283524624) (lf 680003) (lf 680003)) (node (lf 106390194929471084095537184) (lf 981890277923356716) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326211) (lf 8855446081551400173658) (lf 3326211) (lf 3326211))) (node (node (lf 270359) (lf 819754099167117364) (lf 11408850980) (lf 270359)) (node (lf 120410282221707) (lf 98961684070424) (lf 120410282221707) (lf 120410282221707)) (node (lf 2040009) (lf 1008901980485746734) (lf 2040009) (lf 2040009)) (node (lf 3309881) (lf 1564710) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13745036271623) (lf 3285391) (lf 93461307228168) (lf 13745036271623)) (node (lf 16040452239) (lf 1117002671837872200) (lf 111062620389426) (lf 16040452239)) (node (lf 64327672045589) (lf 6862972507520915324956) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434528969722038816768052) (lf 7379562422871689527354) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13892706439) (lf 1116999919636250640) (lf 8707529812508821061644) (lf 13892706439)) (node (lf 8120705077) (lf 7379400270195359711248) (lf 8707854110164899299410) (lf 8120705077)) (node (lf 121510733439131) (lf 1008892084881096732) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056891) (lf 1008916274136907848) (lf 1056891) (lf 1056891))) (node (node (lf 1677893641) (lf 107214463729708) (lf 882786895388786708) (lf 1677893641)) (node (lf 1026930679425286276) (lf 1080943082922999824) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 106994141370981130044981282) (lf 1080976068271767596) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440913) (lf 122610042732552) (lf 3440913) (lf 3440913))) (node (node (lf 1826971) (lf 1080971125033140276) (lf 1062958370958917668) (lf 1826971)) (node (lf 51132458639373) (lf 864793387331960856) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 8264979113515059462196) (lf 1941613) (lf 1941613)) (node (lf 3227973) (lf 13154115652) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10403029131) (lf 3449251) (lf 882798990016725000) (lf 10403029131)) (node (lf 92487031319406406334308386) (lf 1117005970372755534) (lf 115461874925636) (lf 92487031319406406334308386)) (node (lf 135804116066455) (lf 810733700471226396) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 1080966172667183162) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 109964249595928) (lf 972854491231862796) (lf 5570207763)) (node (lf 16845856947) (lf 981863889644126224) (lf 16845856947) (lf 16845856947)) (node (lf 51133398229021) (lf 95663149137964) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056415) (lf 981896874993287244) (lf 2056415) (lf 2056415))) (node (node (lf 14698111123) (lf 117660831105068) (lf 7969876226739257507860) (lf 14698111123)) (node (lf 118211393151111) (lf 1008892084880637976) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852630117) (lf 1117015860944044076) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 1004421473555382284) (lf 3408159) (lf 3408159))) (node (node (lf 6509830161) (lf 1080963977066709046) (lf 1099008059235991588) (lf 6509830161)) (node (lf 1062970472097464460) (lf 1116998268757737496) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1080994218402152652) (lf 8043681235024925491252) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3342667) (lf 990902981514461258) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 286725) (lf 3490127) (lf 14497079384) (lf 286725)) (node (lf 15101075617) (lf 878307492936286266) (lf 1062942977795899430) (lf 15101075617)) (node (lf 12322920488879339945998) (lf 1008916274136809496) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584210991) (lf 8043699249423435006004) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476885643) (lf 3416479) (lf 972875381952888840) (lf 11476885643)) (node (lf 102816619585683) (lf 123158389325908) (lf 7969939303522319876164) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 7084369465202851627036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 9150666026733141884986) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 13086916632) (lf 93467883945996) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 6862972500923845558288) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12839366271999406669900) (lf 837768490630152236) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 1958111) (lf 8855401037858544992332) (lf 1958111) (lf 1958111))) (node (node (lf 1286173) (lf 131952334995500) (lf 7969885233938512265236) (lf 1286173)) (node (lf 8486466157489704943750) (lf 100059182366744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6778560549) (lf 810743596075876398) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 860280997248581652) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3359067) (lf 1098993770618060882) (lf 1335435)) (node (lf 10847144907794593103878) (lf 1116994973108994106) (lf 7305712387385840779306) (lf 10847144907794593103878)) (node (lf 102158438020455122562727954) (lf 131948912214040) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 202317723713644) (lf 9150593965840568942644) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 112709673787531) (lf 107212047745040) (lf 945866977925742600) (lf 112709673787531)) (node (lf 7852171301) (lf 1117012567442522202) (lf 134153707094086) (lf 7852171301)) (node (lf 48933972287513) (lf 7896071240443822080028) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153058410315284696) (lf 8855365002464456196160) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 46732801155093) (lf 819744752848519196) (lf 111060070252556) (lf 46732801155093)) (node (lf 1564859) (lf 7084369458605781860368) (lf 1564859) (lf 1564859)) (node (lf 794719) (lf 1080963973643681836) (lf 794719) (lf 794719)) (node (lf 17248952545) (lf 1117010363385823316) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805813397) (lf 927848737299611694) (lf 8707854076080038838292) (lf 10805813397)) (node (lf 50033081294923) (lf 918829986595848216) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974503) (lf 8265006131814288850990) (lf 1974503) (lf 1974503)) (node (lf 3359023) (lf 122609103093796) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 1062926485121237000) (lf 10000375941)) (node (lf 59926403964941) (lf 1080971125838446656) (lf 129753781469226) (lf 59926403964941)) (node (lf 64327135158341) (lf 900805692213264412) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 9150485880549023481910) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 89619862028304) (lf 1062970465587003400) (lf 5301739535)) (node (lf 104465887019158) (lf 79170474541072) (lf 129756465823826) (lf 104465887019158)) (node (lf 136354006221000) (lf 8265060165114212745244) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056413) (lf 7600977402648716738632) (lf 2056413) (lf 2056413))) (node (node (lf 5838921751) (lf 981891931620196380) (lf 8707854071681992327180) (lf 5838921751)) (node (lf 1613893) (lf 9150485859658302554128) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942040) (lf 109956800512044) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211529) (lf 81370235961352) (lf 3211529) (lf 3211529))) (node (node (lf 188431) (lf 900827139937992756) (lf 882803388063301668) (lf 188431)) (node (lf 8634004080183119200394) (lf 837769590141796376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7181262891) (lf 9150666020136072118318) (lf 7181262891) (lf 7181262891)) (node (lf 3506491) (lf 14966669354) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9739988966106397196292) (lf 3482023) (lf 115454224138248) (lf 9739988966106397196292)) (node (lf 1974447) (lf 981896882039767116) (lf 129754318340146) (lf 1974447)) (node (lf 48934106488855) (lf 783712102706954268) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662517) (lf 9150449853951027707962) (lf 16443662517) (lf 16443662517))) (node (node (lf 10035172900632860393480) (lf 95660598911000) (lf 882782497342259212) (lf 10035172900632860393480)) (node (lf 1405189058061565976) (lf 8855139796094808195088) (lf 9003074076237361938520) (lf 1405189058061565976)) (node (lf 9224371956933029675210) (lf 8855401011470265925660) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007727) (lf 9150548940839411433544) (lf 1007727) (lf 1007727))) (node (node (lf 84628054144109948558278664) (lf 105564055535660) (lf 7231889370199221420052) (lf 84628054144109948558278664)) (node (lf 98531217821735768226848834) (lf 9150666003643397701648) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876131) (lf 117653516222508) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 765688908842614796) (lf 3277077) (lf 3277077))) (node (node (lf 1826959) (lf 864791194952532022) (lf 14093533220) (lf 1826959)) (node (lf 112713566560397) (lf 1008908577555300376) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429734148749317144652) (lf 7600923348458071916596) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3211591) (lf 1062957277017636932) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155659) (lf 3227987) (lf 14764728412) (lf 155659)) (node (lf 319523) (lf 918841538850160698) (lf 1098986069003108390) (lf 319523)) (node (lf 131405532684431) (lf 112155823800344) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194347) (lf 927840484922605620) (lf 16175194347) (lf 16175194347))) (node (node (lf 1155085) (lf 3441023) (lf 909834881834975240) (lf 1155085)) (node (lf 8929061901273753084066) (lf 136352529055828) (lf 8117540277710028996676) (lf 8929061901273753084066)) (node (lf 66526426882133) (lf 9150404801462079504412) (lf 66526426882133) (lf 66526426882133)) (node (lf 2039929) (lf 7896107289032050409536) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 123156241842200) (lf 97865930522636) (lf 14161207443)) (node (lf 1532085) (lf 6715425569931664982032) (lf 1532085) (lf 1532085)) (node (lf 123709890977997) (lf 98961684070444) (lf 123709890977997) (lf 123709890977997)) (node (lf 8658034801) (lf 8855446073854818779212) (lf 8658034801) (lf 8658034801))) (node (node (lf 10477894764999764770828) (lf 810743601377476654) (lf 8707773011286746021908) (lf 10477894764999764770828)) (node (lf 48933166964745) (lf 113254932512792) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443613413) (lf 7084369475098456277038) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 909832138022010900) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 1099000919121363032) (lf 7158066364012550996100)) (node (lf 90068884532267570048622626) (lf 918839888039215168) (lf 7305793452179133595690) (lf 90068884532267570048622626)) (node (lf 1089990970954113218) (lf 1080981565829988376) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16175194349) (lf 8264979114614571089974) (lf 16175194349) (lf 16175194349))) (node (node (lf 112710479126669) (lf 878300893047848976) (lf 14093533192) (lf 112710479126669)) (node (lf 16443154611) (lf 1117015865977405536) (lf 9003074066341757288518) (lf 16443154611)) (node (lf 66526963769369) (lf 9150449837458353291292) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056427) (lf 1008911876090396736) (lf 2056427) (lf 2056427))) (node (node (lf 83418980840614172431630340) (lf 864780749122306076) (lf 115458116829196) (lf 83418980840614172431630340)) (node (lf 1441222253865320480) (lf 837748701165731856) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1843423) (lf 102260219002924) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 1080987063388209236) (lf 3195139) (lf 3195139))) (node (node (lf 14832378013) (lf 981880387217866798) (lf 108856349081636) (lf 14832378013)) (node (lf 99740291179273090748661770) (lf 1080959575597105176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974501) (lf 900815588623450158) (lf 1974501) (lf 1974501)) (node (lf 3162419) (lf 122609640030244) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1105927) (lf 3195235) (lf 909808493555515400) (lf 1105927)) (node (lf 1351139264859242508) (lf 927851487487967304) (lf 8707836073776157229098) (lf 1351139264859242508)) (node (lf 64327672078421) (lf 963856087935975452) (lf 64327672078421) (lf 64327672078421)) (node (lf 16309182643) (lf 9150512902146787754038) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956875) (lf 981874338628845584) (lf 6567707499954620760076) (lf 9731956875)) (node (lf 4362526773) (lf 1116971880478343184) (lf 134154915053656) (lf 4362526773)) (node (lf 51133398278219) (lf 7896134290838605381660) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105581) (lf 8265060189303468556360) (lf 2105581) (lf 2105581))) (node (node (lf 14429642887) (lf 1080971123422527516) (lf 801722100888141844) (lf 14429642887)) (node (lf 97926681115941660810297348) (lf 8855355968876922372112) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564909216) (lf 1080973869248479276) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178765) (lf 107764957872136) (lf 3178765) (lf 3178765))) (node (node (lf 1319063) (lf 98966985932852) (lf 909834881834975268) (lf 1319063)) (node (lf 51132458688581) (lf 927841584031383576) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726059) (lf 7896026217641687826484) (lf 15906726059) (lf 15906726059)) (node (lf 3440961) (lf 882810542271004722) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205143287027277828) (lf 3195253) (lf 93461307244552) (lf 9740205143287027277828)) (node (lf 1974465) (lf 113262784577614) (lf 9002983983354093436978) (lf 1974465)) (node (lf 119311441748167) (lf 9150368772665060474908) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443547829) (lf 8265042167208377647162) (lf 16443547829) (lf 16443547829))) (node (node (lf 1224996691971768328) (lf 107214463729688) (lf 945832893064970252) (lf 1224996691971768328)) (node (lf 67623924949035) (lf 819734300642869264) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956382669815962) (lf 8855446047466539712540) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 8855446071655795523656) (lf 2105595) (lf 2105595))) (node (node (lf 3959644179) (lf 112161125400620) (lf 8707628896098669903892) (lf 3959644179)) (node (lf 98531217821735768159698950) (lf 819740897712504856) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892515) (lf 136347495596076) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 1004413776973873164) (lf 3375389) (lf 3375389))) (node (node (lf 2214830097) (lf 927848737836482614) (lf 16375513124) (lf 2214830097)) (node (lf 130306960629957) (lf 918839882200645656) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429720636300764741676) (lf 8265006135112823734324) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3342663) (lf 13289119814) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 15838576735) (lf 1204357)) (node (lf 1466531) (lf 963872585778118714) (lf 14093533222) (lf 1466531)) (node (lf 1071978770998018190) (lf 1080976068271767576) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943823) (lf 981883680853753908) (lf 16040943823) (lf 16040943823))) (node (node (lf 42334217707533) (lf 89619861889040) (lf 990899676335603720) (lf 42334217707533)) (node (lf 1482805) (lf 1080981571400237142) (lf 9003002007648207601732) (lf 1482805)) (node (lf 53332287348761) (lf 837755298235498524) (lf 53332287348761) (lf 53332287348761)) (node (lf 13872528070710259515480) (lf 7600977398250670227520) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 7748434236364146507923) (lf 136350381572120) (lf 107761535320076) (lf 7748434236364146507923)) (node (lf 1581213) (lf 7527082309176361648144) (lf 1581213) (lf 1581213)) (node (lf 121510733389981) (lf 1080962874132037676) (lf 121510733389981) (lf 121510733389981)) (node (lf 8657969217) (lf 981897974504915022) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478164980977407000588) (lf 837765199141748782) (lf 129752305074196) (lf 10478164980977407000588)) (node (lf 1477229061188665352) (lf 123151745122328) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 7449927719) (lf 8043618181331607306286) (lf 7449927719) (lf 7449927719)) (node (lf 3309863) (lf 945860935041040404) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3277149) (lf 76968229961736) (lf 2483101701)) (node (lf 129204361715851) (lf 105564055699520) (lf 108863060230186) (lf 129204361715851)) (node (lf 8929206034056095482002) (lf 1080987063388209176) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1990771) (lf 864791189650931766) (lf 1990771) (lf 1990771))) (node (node (lf 918813498284261508) (lf 878304191582781456) (lf 16375513096) (lf 918813498284261508)) (node (lf 1499191) (lf 79167790186512) (lf 129755928952906) (lf 1499191)) (node (lf 103972048137830297584173080) (lf 8043681221830785957916) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 16846315707) (lf 8855401031261475225664) (lf 16846315707) (lf 16846315707))) (node (node (lf 85771907383428) (lf 918823944650850332) (lf 134149814779916) (lf 85771907383428)) (node (lf 565315) (lf 864770298930003984) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 918839882200645676) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 8855446079352376918102) (lf 3285391) (lf 3285391))) (node (node (lf 14832345229) (lf 1080971124630487086) (lf 882798990016725028) (lf 14832345229)) (node (lf 129206509478091) (lf 900818886352863256) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712081609) (lf 8855355985369596788782) (lf 16712081609) (lf 16712081609)) (node (lf 3178809) (lf 129757338239012) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 990873288056143880) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 1008916280780783688) (lf 9002893911361545863218) (lf 11142328850567594819598)) (node (lf 64327403610133) (lf 1116978477548273692) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724918087124272316500) (lf 8855446061760190873654) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11745222795) (lf 1080953530431176720) (lf 7748299120674179547148) (lf 11745222795)) (node (lf 8120705079) (lf 6715317483540607893520) (lf 8117540285406610391122) (lf 8120705079)) (node (lf 104576584825608357357895706) (lf 9150512887853136592924) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2007261) (lf 8855365006862502707272) (lf 2007261) (lf 2007261))) (node (node (lf 1677910037) (lf 107214061027372) (lf 972858889278357524) (lf 1677910037)) (node (lf 1026932878649893058) (lf 8265069165716397735952) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 876647) (lf 963882476215304236) (lf 876647) (lf 876647)) (node (lf 3326221) (lf 778248) (lf 3326221) (lf 3326221))) (node (node (lf 1269911) (lf 1008905283517022260) (lf 1062957271447273508) (lf 1269911)) (node (lf 51132458688525) (lf 1008906378532012056) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250155) (lf 7084387492795500675124) (lf 16846250155) (lf 16846250155)) (node (lf 3547567) (lf 1098983324385181746) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2885902347) (lf 3252619) (lf 118753161691144) (lf 2885902347)) (node (lf 1466419) (lf 1008919579315667022) (lf 8117477227315245695044) (lf 1466419)) (node (lf 119311441649815) (lf 7379508363183486566428) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147447) (lf 9150503897146556252218) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 107214866432024) (lf 765688905285812236) (lf 1204243)) (node (lf 11585104751532957843482) (lf 918813493921415184) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332555816989) (lf 837765192095219756) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 8855365009061525962828) (lf 2105535) (lf 2105535))) (node (node (lf 10537361547) (lf 10939433004) (lf 7453367392674450538516) (lf 10537361547)) (node (lf 127008023060679) (lf 918820090991050776) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990851) (lf 1008926169741606956) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 14966423564) (lf 3490077) (lf 3490077))) (node (node (lf 4362346521) (lf 963877534855512118) (lf 990910671452045348) (lf 4362346521)) (node (lf 1062970472097464516) (lf 981890277923356696) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175177957) (lf 7600959377255090946100) (lf 16175177957) (lf 16175177957)) (node (lf 3195211) (lf 13556768842) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 16376389748) (lf 1204359)) (node (lf 10773348927598900822020) (lf 1008908582051905594) (lf 16375513126) (lf 10773348927598900822020)) (node (lf 47834460741651) (lf 1117005965339246616) (lf 47834460741651) (lf 47834460741651)) (node (lf 16040714415) (lf 8265105214304626065460) (lf 16040714415) (lf 16040714415))) (node (node (lf 81000834017446539126980612) (lf 107212047581200) (lf 945864778902454280) (lf 81000834017446539126980612)) (node (lf 29140480991253) (lf 1008926176385433690) (lf 115462009143366) (lf 29140480991253)) (node (lf 53332287332425) (lf 7379562406379015110684) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018101) (lf 8265060184905422045248) (lf 17249018101) (lf 17249018101))) (node (node (lf 46731190509587) (lf 783715955829489692) (lf 8707745985290935238668) (lf 46731190509587)) (node (lf 516155) (lf 8264952072126085890064) (lf 516155) (lf 516155)) (node (lf 15101304989) (lf 900819985864507436) (lf 15101304989) (lf 15101304989)) (node (lf 2105569) (lf 8855446074954330406990) (lf 2105569) (lf 2105569))) (node (node (lf 10537361549) (lf 900815593925050414) (lf 9002956945263654748180) (lf 10537361549)) (node (lf 14564270279) (lf 819750793317302296) (lf 14564270279) (lf 14564270279)) (node (lf 1892551) (lf 7379562416274619760686) (lf 1892551) (lf 1892551)) (node (lf 3375405) (lf 1062954525352886292) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 882782497342062600) (lf 4630618117)) (node (lf 1053944578863022218) (lf 981891934036115520) (lf 9002920928561263624234) (lf 1053944578863022218)) (node (lf 48933972369429) (lf 810733698323677212) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577896691) (lf 9150449851752004452406) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 918823943845543952) (lf 1098993765584617480) (lf 1171471)) (node (lf 7986405415) (lf 864770297587499024) (lf 8707854105766852788298) (lf 7986405415)) (node (lf 136904298930377) (lf 7600977378459460927516) (lf 136904298930377) (lf 136904298930377)) (node (lf 16846332141) (lf 9150566950839874437184) (lf 16846332141) (lf 16846332141))) (node (node (lf 98966516703364) (lf 89620667334684) (lf 9002956940865608237068) (lf 98966516703364)) (node (lf 1614019) (lf 7527172381168909221904) (lf 1614019) (lf 1614019)) (node (lf 12987084341976450695200) (lf 1008911876090232876) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3350935) (lf 9150593986731289870426) (lf 3350935) (lf 3350935))) (node (node (lf 270351) (lf 878301994975412276) (lf 945849385739436068) (lf 270351)) (node (lf 129206375243915) (lf 963869282075574296) (lf 129206375243915) (lf 129206375243915)) (node (lf 1117024664420122824) (lf 1080959575597416494) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3359035) (lf 778278) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13745036271621) (lf 3375473) (lf 97859890610184) (lf 13745036271621)) (node (lf 131403384971407) (lf 927853684363739212) (lf 7969903264829696196658) (lf 131403384971407)) (node (lf 64327135043605) (lf 7084333436405832597532) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724904574675183108148) (lf 7527136375461634375738) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 13892968591) (lf 107212852920344) (lf 9002677717688710758412) (lf 13892968591)) (node (lf 8120606745) (lf 7526974222785304559632) (lf 9003002015344788996178) (lf 8120606745)) (node (lf 138003542139083) (lf 1080949679992766492) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056887) (lf 1080973869248577608) (lf 1056887) (lf 1056887))) (node (node (lf 48929945329673) (lf 100066497314860) (lf 9932423188) (lf 48929945329673)) (node (lf 1026932878448541828) (lf 1116971880478834704) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892581) (lf 1117004865827602476) (lf 1892581) (lf 1892581)) (node (lf 3457297) (lf 120959097602056) (lf 3457297) (lf 3457297))) (node (node (lf 1237135) (lf 1116991674574110772) (lf 13556596772) (lf 1237135)) (node (lf 59928551661581) (lf 900822184887795736) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722712109) (lf 8855274923874838855732) (lf 62129722712109) (lf 62129722712109)) (node (lf 3260741) (lf 14966882372) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11476770955) (lf 3473785) (lf 11408850952) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 117660831105108) (lf 118760409858116) (lf 92487031301390908245950482)) (node (lf 9076798002144061571270) (lf 8043591149838238384156) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 1116994970223018042) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422740499) (lf 112161125400600) (lf 1062926485121449996) (lf 3422740499)) (node (lf 12550758555) (lf 1008885487811002384) (lf 12550758555) (lf 12550758555)) (node (lf 53332555767885) (lf 1008901980485435436) (lf 53332555767885) (lf 53332555767885)) (node (lf 2056383) (lf 1008918473160163404) (lf 2056383) (lf 2056383))) (node (node (lf 12550627467) (lf 119857706909740) (lf 8117450179329202356244) (lf 12550627467)) (node (lf 8486466157489772093634) (lf 1080949679992307736) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315693637) (lf 1117024657037197356) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 990896930777956364) (lf 3473695) (lf 3473695))) (node (node (lf 6510092321) (lf 1080971125167358006) (lf 801734195516096550) (lf 6510092321)) (node (lf 8707854107422429315212) (lf 918844280247222296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 8265042163909842763828) (lf 1957999) (lf 1957999)) (node (lf 3359055) (lf 1062972121162809418) (lf 3359055) (lf 3359055)))))))
set_option maxRecDepth 524288 in
private def p36851 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x207a8b1c7e110e545768ae9162a8030964041823ca7ff085c35986ad0529036e06d80d7005d4ff69c693ea869f0cdc1a753fb8a4e1c6429e520b8e32128c280812327d64e349fb5161a2c210f422b845322f545868b0844b088e45f28b0d19b08be4a1a219c345086545768ae916108be482a8aec44b088e45729fcc50127c14fde0f8816b03254fd62259288837b1c4429593ef083a209c414888b110e20fc40c81bd27714fce0b5852b27de107441388291116221c3b78819032606f60de846aa7e31c44250850127d61de60f9884b03261f5c3bc53e183fe4f829f7c1750d56107426a53ed81264dec0c845418a4e1502308c4a90942123c616460f8c22183c2bd487b90fa21ea9f5c52703e6140429e53e99d623adc20e8ebca7cf0f441ef912ca7cb460c949843f25194f8e8d4929708924b7a910c6f10df21b6a219c64f0865483e299868706ee12128b1d163244211249074433822a10ca79fc4fb0a023cfa9f0c5270e3214f49b5832ea7bf0d0c2ec857aa7bb011c994435f80920d7a9ecc10b08693ed69ec8fb4a7b714cc29784c4a7b33ebc21c8fb0a7af14c4299842e84ff084c13f53d5868a042c21953d3a7a642ec21f90c0a7a7114422290b8a63b0d14219474b907a1d2a3d3d31d0f4d4f460628256a79f1764045823ea79b187430c857aa797084403982328a9f1c9c2a75147967e32c40498d44a25712c47715129893a125c24d8ef0a22b2e045678093173537560b2815d21b1372616882d318312f6e5ed8dc9223a0f448a34dc997b637241e7911e9b930f545edd12b22520f6c88a4bb397b62ecc9e58dc905c237529e5c2d505b237ca5d9cbdb178a2ecc16b8bb4a7930c9c3208645060d4f1e1eb83d325294f1601f93c38afe0d423f0c83d0fc14f0607e80410556112c99a93bfa65e04ba3b4c83d0ed14ef631a86310e154eee0948192a773128429e53b78e5215329dac6070646031412a53b38a4e1c5429f53b18b0217141088073268e08c49d7c79b0f094eb69c3871b0e154ea639493a8a757098404280df078d1ebe44187aea75314bc103854ea74f035407a53a5a74a16142c09298a74b475c2be91d8a7474e8c941858325a94e8e2be857f250910de08a8436a7431d1c3ed539f80720d329cec34100ae037c1c3539ba4fe0f6c965428b805e4bfc14582caa73349fc1ef9130a72f02041e253958f964e4e44587a6a723074c0f280f4a71f149c29f8191271b21043b8c8870ee14e2e38a85270c0a10249c4c62b263a1ffa9c3c6af0d5a15ea05ec5d10c4102e605c801501794e1604083c6a7074e04941937724e94e069c083d307a244d29c0d2b707be449a9bfc5d5078e0f0c01386b50af54df684890b507a242929bdc1c501d54de60b684d6a6ef0f641e89116882b14d406f8414a6eb02041e45373a12242d41ef9042a6e34dc494183dd22694dc61ed83e1222d4dbe89992d107be4a029b6c5890b9a17f29b5c7d3108f21244235369808e018401753678d5605d417a53658a620c9c35e870aa6c7193c08a8290a6c318fc2bd867d0ce14d7e151845f01f604c29aec59900aa0db29adc21d26b301a49abc7870e8f22143a353558212011c0d88134a6a71c7436d5351836602ea9a7c8570f114d361f085eea6971cb43ec534988ba197a9a3c20d007a092411053458b8617aa9a1c34d0bde1f7442bc87710ad1cee3f0873b26831e3410e47378e6e21c432f533f8d16054416547f58fea220c3ec533d831a02821aec029002a0d7299dc5830086117c1a853398aee158c1afc3f106bd4cde22580fd02614cd62c282ab04414cce345815109054cc60f981cb0a7a1dec445883ea65f1e2c3b3c85d0ecd4cb60e58829110e1df234fc6990d3e1c2a995c04906b5028e0c683e1014504fe35884ea827304fc00b8138a65301fc05953278a5e153a992c69d0d4a1c2a2f8c343264917b62f885530bd94c962ec808b078d4c8e19f83a106b9001e003800526454c5609a802500c203cc0594061820e04140f44009818a01840638008882b187c20a53138a6a187c20c4359867e0d62004d315006e46c42c6833f0062002498952f7842e0ac497b53238c7609fa3ccc53508291cfe39f87988013002400380010b32089c1b593218f2e1fb641e87eca63f1bb43158889263b222c42f531b91061fd23f2c33f06bd1cb639687e4a6230cfc98853198b8a170c8dd479b91061e6a408c7310fed1f9e39b88108f631cdc3d847318e621f9a98bc33f06b94c5601c803723a121562f787f5110621523c9c8850f254c4e8ed839d06b94c462c9835ea61f00dc986c03321d94c2e084813c8f3b1e4c442879ca6131e8c43387748f23220c3c85307821604f2982c0ef260721143afc8670ebd4c060a5814f005d4bfe0a68149005d4bf6358817909d51d0e06280ec865f0c7419747418c0e1c5429480c503fa14fc41f88450e861d04413875f10ca135c07583d90c5138fe04980e497b72f6c71f82df05a62f2271fcbdb1c7e0b445fe4bdb85ba0b3c16d8bdaa5f7128c250848b18614be61ed90b2a5ef04243228290a5eb306478884971e110876106821ca5e7107453252e980924ba2978c04702794bbe21d844d23394bb697692ef006600dc86552efa5da412401e9034a5db00d401d8041206d4bae975914307ba4b8a975c3df07b64502974c3e706bd) (ReplayFast.packedGroup 6 0x3ac9da9497a7261d62a4ac6ab074e135aa49d2ff059952460668408a91f13c428d8195012a3832a46c6bd09dd51360f980932822513442281c50ebe03aaa45c49306c619e40a3846ca88f1814a235489818a5146197945101d5521ea2b94310c515216413876ea9070ed40c184eca9031dc43be547f8492441aa3ec1750d560bda884d1090492493aa3dc19527e603aaa3cc17509ad51de11e8306a6f74dec0ca54758b220d5aa39d451065d51c6101851f0a9951be101851d0a9951b60bc84eca8d718142035469889649f2a33c1d901e951961da84eca8c709249a39461a69e17baa2fc2050a9951360f9944ca8bb07f406386050c5221a442388070a82102424483610745516e9c9822ea8b30ed49e8c1830d7a13b2316d3d11789189e31686e10c4d515e0f89454a87b07cc281853f289221046f987712879515638b832ea8a708b411754518ec21f4aa27c719065d5136a08944ba71a0652a24c719065e4dac29f5447818e101aa22c75f01d9510e38a8605288350b4315543f90ca18aaa1ec30b1a32378404d943b82d60652a1cc081017550de0ca938d0a7d50d63028363081150ce36e832ea8631f544354e1d8a0a3872a17c09b0bca093aa16d4210a8150ae0db854ca8530e9c1b1929aa84f107426a54258c0a18aaa11c53f2843211c434541fa77203b2a0ec7ff0eb1506e3068256a83303b4a0bd3b90c55505607793f38ebe1dd29f7c7e70fbd4fb698180eca7cb031c70a53d1894638729e3c84f107d4f1639e883e8f031ce43c05305a60a50429e1c1cb10a54f06075862927731d8c43553b78c26105a9d8c39d09094eae1b88484a73f031c076538f8f7e0bd29bfc22b05ed4de608a864f0525092e3d0824aa6e3004c00f813ca62b011c98a536f89f64fca9afc1ef27d90a2e194828aa663149c9985343866e4d0a3a0c4f50e8106f633a81bca6b707cc9c7534d86864eaa9a4c03726b54cd68b093e49c7f1c449dc40a38076028a44ac57d2691224e2be934c91234dc49b7488f83de38fa445c52927dd221e1ec93c6910b0f7c9e2488386464f4243ec52f276d21de10693c090e30cdc9e1486784924ec2424c337273d20f62949378905b010499a47d786864dfa12ac04326bd08661068218845f0c8c12a4211842208ba119c211046508c6108823087670cec1d9474383f61d0a29fc5270a7d0d9e19c836686db0ce41b64229841e08a2113c20f044d0896107822484af0c8c12b43af86760eba129c32304a5087e106821e8437083410d4221841a088213ec21304f90d3619b834c86a30cdc1a84425867a10921b4c33906d10dae19c836a86df0ce41b74421867a1082214c33d0851108e19e842289af14a426b44078a5a101a3bdc7d70ef51f563eb87d48f4b1f5c3d247638fae1d8a0e5c84903951dde4248776900f212440347f3909220b23b0c8490ec11f2642487f280231f24008478f8f921e3a3abc7c90ead1d363e4874c8f6b1f243da4739907a1ce241cc83d10711d5641e8754902720f4409486590ce2192402c86710091eae43387aa8f47219c3d1481b90fa206a3f8c87d0fe120a644388288f83221c3e047a1910e1e82427c88b109d1cf6445873c904f222c41348179116205a3ffc88b0ffd1efe44587be90bb2174438483790ba20da412c85d10491eee42e87ba906b21dc41a47f990ee1fe23a8c8770ea1208e44288228f7322143dc484d91062132395c8830e55202e441880a8ddb2244376488d912a1bb2444c88d0dd9214e44986ec90a3223c376484f91121bb22aec84f0ab92136426855c8f07214c2ae478190a215720e5c78103951dfe3bf81ca8ef71e0c0e5473d8ef6072a008c73d00211ce639c80108e6b1cd400847338e660042397c72f00211cae3958010a827012c3f242f3863e0bca17ac31f05e90bde18f82f689ab14a426a446b8a5611aa234c52b08d111b6295846c881314b420443ad86760eb21d8c33b07610eae19d83aa884f0cf4213453d8a4e14f229cc5270a7114ee293853aa5df11549775401842a50029fdc1ff27f504fe298813e8a9f14bc2a7435f867e0d7a9efc21527bd4f661a293d8a82307f49d9539786864e5a21bc64f086d4dd61a19374a6770cdc99d53478b024d1a9b3c31f26cd4e161a19384a6bb0ce49ae533980924ce2995c33f2655503e2c69322a5fb146497e42618656098220cc535083108e610a8238847b085411e423b842a08ea974c34325d10d6e19f835a89cf14c42734357867e0d5a1e5c34307950f161a183c487870d0c1e144138a6a104a208c5350821105e29a841685930ca416442cd86520b32217c345085d0c1e1938306847f085411f428d842e0a32148c217052110c61a28430870b0d041c244878a66121a242c5330909120e2998482858f0ca416342cb86520b2a14ac21705290a3e10b828e8527085c1494241842a09021c3c341070d0e0e1a0838286ff0d041bf438186820e021e3c343078d0f261a183c8886b0d1421a447f8a6611fa240c5330901152e297854a89df14c427744eb8a6213aa274c53109d113b629884ec8a9314bc2a445478a5e151a2a6c52f0a994f5e1a293d6a79f08549e753338a664cca9b1c21726c54cfe194933ea81b012c988540b82463872a04c1b50271501e421876b90fa1daaa02c16d1c451df63be81caa807010c1a7481f9092)) (q (ReplayFast.packedGroup 6 0x87aa5ed4bd0325575634784caaba7059403555d18b1a504aae7c0752b9b1e343aa80a0ab9713649ba55c980f2171c1d855c780ea0282ae2c59306bd570e3c595c190ba19626c7cd8f05b22e8aadfc3f30fc956f61d08356ab770c6462255b9874256de2c68356ab6b0c9c19495b3822a193c14a55b18b1a0e8499555af8b1a56b602487e4a81f012ca0755ab90ae17a2ad4c2192b4f1d4404f55a587e60d6aad1cec505b238f2ad0c85f0c55567e193832b2b2556766a182d51a51566e193832b1be55666322828eab2f01cc05047518ea21e22acac1b325e1564e03f8238ab2316441f7835686db014c1b6558f81fa56362c2958b808204bcac4d32f043d561e195832504e9561623793d4ab0711bc1cf95818b3e0e12abfc6950c5955f631e8103084955ee085813a9b97372c5db82d51bc555e6110865d2aef21743c555758c761972ab9c64327b155c63038628aa871274aa1556f8e2e55b60fd9450aad715ac1c1842d885a121a326c41d074e13e495d46498c9a1922ab4c0410431559e393945eaacb19d424c8696aac7181c315540b819a502aa7fc1fd018e53fc2a05561818e207440b8805107e10243709544aabf00dc2c282a72abb01acaadd357043d55660c186bd09d5555e06780d1005d5556391954ca9931c7ca64487d840e21f2aa9c6890595554627a954f874e4ad2aa6c2030a95552e1029326aa931c64aa2554783fa52eaaa2c1fd0a81550e0a2867508d555063e08888aa7f161c1a7553d821e00baa9dd2ff005e0a0c16555398c0a18a29b4c07f042a4da2a9bc1f302da13dca25d44b0a7944ae24e84a91e4544a68948c39180e12646165129a25244ac79c55339afa35342588b96aa5754ac614849f181554c6a9984ad2a6154d60a88486aa6754cc77384af180954ce24a8497181554c62558493186149de5ed888724ee0f7c95f552f895e4bd2087c113021e07a2975d2eb251d54b625684a31dc154ae25584a1180554a616a8c38a9ab08f430b94d4a89f07fc3e5944eaa4f187c06f8416aa4b458c32b5523845a51f2a90c04b0275547e17b9519aa320cbaa8ec1ff2a3708b43558175289e0bdca8cc7c10f991e8e03f85cf04791e7e303822d049a1e7c3d193930fa208bc0df9454a72b4e54117551783fe513aa8ac6ab28f1346628a8d18aa2708b4126879f0f464e4c3e8822f0dc20cbaa88c6450ce1543e0b684fb2775543635594e4a91f213ca47537b83de1d843bb937aaa174c0c07554b78e2a07f4a5b5509a95e03aaa0ad415031d4f162938497028a4f142a05503aa0605f4146550780a208a2a81d3632a060a3aa82c12103da064aa81c64d09d554060a482c6a9ff101ca7ec805108953ee13c9366a9f321a431454f782120a32a7ac151090953ce1a2834309d153c624b8f34a9cb08b49da94e505ed0ef61de818109d953be434862aa9d30ed4a7454ed81264f0270ace15100553ae3bd8808a83b507407654e98dde1bcc27681d90f31539e3bb87c6a9cb1f043d454e3808e02caa70d4850329537e13b82caa9bb05b426a54db83b213b2a6cc7f90e6538761018e1ca9af022c11e54d58bb21e62a69c5a3070951963589464a9a30dd420954cf8ac215c433854cd8d5e08fa99cd19725aa117c2259283258e012499c8359097210baa65c58b0ce1532628d854ca98f048c0c854c5a606389aa61c82910815306101851d1c3952fe1978195297b1ddc3e954bb818e03aaa5cd49f069d52de30280c7278152d640b883f0a811e9e3d38628a967179431454b18c864f52a57c75f0efd52b64148800a91f217c31453e58c0e031441f884527261d7c43293b527ca03aa3a0c1750d561d02a41c5ef0eae216aa38c7ff080d50f6341870aa85b0e9ca05c60d080d1926324870aa80b183411753e5848e18a29e4c72b0f0a0882714c8430fe20e5a713c0c501d53876393854c9be7173c11d4d8d869249d24efc593262d18b66c682711b1a277c316872728e12c8e0fd809728a118b65918e271c3a37cc38c81fd0c5a513a710c22d05ed38761378d8c9c2b206c2364d8d93be3634706c71f28e1378603280ec9b1b277c7148e27062e1c546f981ff28aa18b63e988470c5a150268cc6b1190b05e4a324bc583fe51224f0d42d0c51277e6f08e2904e22c8c1338d8d018a32141378df303e20c6c68c80931c2a389ca4480eb0dc21b8c3ac875b0ebe4e4c3b8822f0456277c70680b913c2387489949e18a225014a4749df9be607c418e86b30e3e27844ef85f90a361b6c2a681cd039e4f245e28bb3059a1c0434586891c4216bc0a2857b0efe176c1dd94049bc338547138c851bc22c8c132826d294a34646c68df31c1a1794711c607290d378664281ef1bc237cca2b87d30eee1c5c5e28d19012651440e2940b031d385664281f31c2a38a4137827104ce34646f98b231b1a024c38c94889c2b1c5464281f3287a38349f28b2304ca09b418d8d8d1be61acc303945728921f4c27884f7100e388ca4181831c2a13b406694a9874a101a9f2cc850e2a50f470681f3295213c427b8e230d6237846f98d1901264f926f0cc8504c60c2c68c8d8d1bc252ae0499498a9533214a268d18a94f01241ac54878e2e521aa52c71f0a36517aa51c76b0eb94f9618d945129064f92a50c21f293f1e3c3f1549d80ca12b4077949ba6061502a4cc0c5045a) (q (ReplayFast.packedGroup 6 0xf410e5685899e58fab41c64502120ac41494f8d8b0e3e32428c69710f621421b5c0550b320daaadfc0490b2256fa39ac7e70e6944ae257912aad03170c1ea84cf075559fe2c89412acfb0f4c1a8567b86a2527c7c65623848e588ab3cc5310a6a022c2ec83caacef19141495675803a02cab39c5310a6a0f141e180150ac21f92b36c52f0a6259b2b38c2f9063559060229640acdf0f741a8545183fa031ca28566d9846309427b8b7aa80b0334a02566b87ae0634661566983e6599eb31853e8fb712d441187daa72b03343069394accb1c54a089663a84218aaa7dc6ab2a8253eaa1fd43f0fa159869ab806eacbf14cc298965ca7af190c9eb565d821610c239bc7370fbd10de1a28436acb70aac10f56598a6214d42e683c2acaf1c7cb2ac51f2a99519e2c1886d10e61ebc3f08007069d204e087931c884b0734a33412f8ed2204c097849d0849594e02a8226abcf01d41eb95e6aca30924416564f8486420a825d04b05420a8c824504ba0960aac82f564d8ab6109ab25c59f07054d063aa9340ac870be49e7502ba0560e0a9d7c04b275e4142b1cc2f9047d4ebe85b93af20c9578635884e6abbf133c77e55358ed221cc32f53af80624eba9e5c5cf0bf94ebe9d782ab2bc14ebe2c282ab2bbd40ce60784af1dfd40c62ec83c8a057100c7d0410180ea0f6404f4071867a0404038872aa047132c33f84c29fd7518410e4fe785f20a4a7ebc31105253f5615091729f4301d42e18fa08f07171412393ca8e7f1cfc3c14fcf8f261cba7d0c3d9075d3e7e212865d08c21a3c2634f9d8b8a08749d793ca9f334efc9a34f978d1654d27c6c0450441215603a85c307b221541d74f8b807a00dc81f4f89856254427c3c7930f0d3dae26c93d89ec71c6429f4f4f8b0e34a6022821e9a373ea47ad8d1b1f9e3e2c020829f01f634a47a28feb1e9e1e1410f85810daa3f9a7a7cfbd0f221ebc13f8559045201447a74f458b0a18ec10f827f0f5e1e12694cf5b1f9e0ae47de4d1b9f523d6c7de80450b0e346c7b58f63053e03ec15c821f0f0a1e443d7827f0ab208a40288f449a37590c68d8f8908b6117c7ea86d71fad346eb218587008a3e1c68d845b08b211042268fa11f2e3e642c586430d4619c414b86d51f3e09142e283db2c71346eb218f871f7a0c9c19483251f1a112422a845f1f3a40cc811902b0b16190c351867106321b5481882b9048a346c68e8c411a520bb4b22c1f10e2652fa7cec1b70dae0c9c19282b506353e367ce86d72c8a3e842298f99088e3e5c2c380451f7a087cb2587850aae16542cc931b1f1a0e7c237837f070a100c00f8431099a13647c780790765592e2c38045066e3ef4107863b0542111c10f8f970f0a21342e085c72b963e3a7e6c1f1297d3f260f88717297d3e1eacf8f8708b6117c7e486d71f99590eacf8fc32c863f42b24c63b0cbd591e319936ca943161c02294a0ac8b0a8414f8fa0ac873ef415c832706520cac7168d91045a348aac4d589026158fe081963eac831cec1a8563f8c7a109ab1ed5db10a558ee15c82e6ac73518411055cb87d6572ab1ac4d92c6a10d2af9c3db10e157c602394f7821604da99bc73f0fc53de62ac827e9eb73d6c7d44f618f22089a7adc2771eb6161c2c295f3055e3faa7add5b529ee3f6c0228f611eb63de47b180fd08920a9410f878d0ed204bc0ae8f449eb73d6caf85027802e009405b4f5bab6a3d6c22490009eb70114ada90270556087c3c687690fc24cecb1c8187266e04cc0ae8f5aa04f011481382a5043e1e343b487e102620d440c39639879a02e2b1ac017004a02d2af8d5b5064e0ca4af88f97008a3e841538447043e1e343f08351079a58c47cf80b907b606dc7ce4f61a9ee3e447de80e31fb60114ada82a5043e1e343c587690e962174b1996352c723d842248f5a9ec33ef402280e3054a087c3c6874b2c661f843b48f6106a1409e07b90269ec30f3415280452b6a0c9c1948f5b1ec203f43228131052a061c00b8025017558e6ada845f1eb603f431c812f0cba0ca4192963785b20b8471b56359f7a011407182a5043e1e343a596331e89577e31c844b2bbd58ce028815d00cd58c619583250c6609d2b17c44b2c4d53de1938329055a53daaebd5d710e958b616b82e1173d58ae8008447203558a6028806aac4f18e432f562584920872b11c5c51125579e26783b0ab2f579cacb534fa69e17aab10c5eb2bdb57b442d561f8bf209d2b0ec581006e0872b0dc013262d5866321931ca647162c991561781fa04bab0ac1652abd2bbe16a8aeeac27087ca4f834c9fdf0e347f75611836202eab07ce3105b23a52b06c6a30b7d409e07e8327065256d414a8645204d582e9d0834eac130a9c10f560785b20b8468e5605900a2072b01c1030e5558062af85690bf957fe2e69384abfb136421755fb80a601aaafcc04102ba5572afbc013003e04eaa5cd4b9043d57d6029815d00d557ce19383291fd656647e755f18c8a0abc14755ef80e6027aaf6c78f043954be2ec808b04814bd6abb88949e0b4bd4782952f182157ae60c95e3abc63932af4c0170fc94bd623092f5092a127460a55e7a01a06347c855e58dae0ad2af1c2d505b23a8aaf0c585043d30d661a84f51871577e39b878aabbb1614150821ea6af4d5c10e55db8a5a03340e555d9957a0b5c55f55d78f1e) (ReplayFast.packedGroup 6 0x4722b50d6a100d1412e825974caf5f0c2414a82b4af5b53f4b6757ab86160c541495733ae66594a70ace1508115ea620e846a9cb70b8416a8e5aaf4f07e4bc556e9829610d20bbc02502ee5ba2bcfc4b1028a5e7abd2c09b0a0650ea397c7470e5d50ee0f9943aaf4713b4273817d26395e862818f12af3f0d8cbcec67508d95e6e38a8540af3313e475d57978e2a14e2bcac51109d95e4e0e38408aab7556c0335791892e3c92bc7c04506a15df6bbe90b4af1b12b42578e94af171c544f04d6f894612bc6b75661806e5982bc4c11103d15e1e06a807d01025b8cba3841299f333e41708b82af0b1e44b29578382a20b327b0cf610f091f263e48868af0301fc83f5241888e4902bbfc4ad2a895dce0229772ab5756ac3c4577da5060e3495256538b32594abbdc1cf09095de60e79326a46f48c491b838d20fd5cdeb9b8d74ae8b0444ba2577790521f32bbac10f08695dce39d970aa68300f49a095eea42b48341c69214a097412c82c829f21155dc617c82b4832f065c0dd8198aedf05ac09493f0aedb05ac9f8576b8556117cb3d576980020d3279dcf431876125c79d4e4597fe3a241708ed2961f3a4c72282d518112af6bb48b0f15760b4c55e4b0f85b20b7c5875769965618b41688aceaecf5d943168dd305b22f0abb2d76505be0b4c5ec57659cb60b4461d576397f60b7c7624fe7855e3f9abb0c499094a30828f1d1d721e60f4c8f154b5883a52d2bafc5150db55d768f491d107224192badd74b2eb330ec79984a31e855d5e5fe8ec32eab128c759575383060c1aba8d3a100dd5d3e028971aae9b412c836572fa0ca5cbc8e8574bae9630dc2508c26ae9712bc2548f2eae934c74275574780b211dc1c2574585f60a4aa95d52d2a555d0e2f2809b21b95d06257964cae7f1bec379851b0db54f0e33b814327855cf638881f9095e1502b3ac0132ce95cee8f7829d23915ce65cb849517255cde257849d1ae135d65cd8d7d092e35d2b9ac3d1109104d602381348f3b1e7411357338f2e1fb49ae573180fa067c05d572f871a476ab96c38d2e355cae6a882e11a692e1e16b8b86ae5300d4830572789562e2ab92c36308d95c8e0848290ae4306dc05c53c78d564f1a09ac1b1026a5c7e01280b2ae3b049c62641018eaa0402b8dc03900d25c669d08848ae2f0fac9c251cfae2e473c1ec90e6ae2f0f7c1e890eaa5834a6496083d322955c560868290ae2704c400780a0ae2303ecb5c570f803e0a52b73c0372dcd1cd610987349f3300f47cc5703a7ae204a9e2c1f9278952760fa949c851715dc14553438afe4d0ab60c4f32d813d161508f44abf30a94afc542b840650aaa44c1fb291106f624a81bca69b0cac9a656ef88a65c0ab70c59b2ddd3ce60f996e08c23184479c56d183fa5b42b3dc5872cf55af627b96bca96b1254a5a5625807a5892b58c0412d6159f601f967caca30834b28566f807e59baaddc3152b75576e19195daaa5b12bca96542d819a50b2a4ac17529295c360fd8e26a89307f4a244e3f8a4e38fab85c5872e155a2e0a682cca8cb1414b454f8b808a3e2a216c6830859321628a94648a2f145c6424885866e2212416c20d10594ede06a93b6a5fb14c497e570b808a0d32b84c04907ce50e2b83c58708b659eab82c39108aa0d3ab81c58307220d3ab80c4d907910ee61dc80d9082553d634594f4adff166c2ce870aac770a64b1d56fd82f213aab7dc2030a915be615282a920d95bde2b685650b7d5bd602c8380ade7075c0e781b8aad7007c0a5956aade317441e556ef8b9216242bd56ed8b420e0ab75c05703d12b06560849f095a2b1a60dc49f095a306a560cac109462d02b74c13b0371562607d95889fab3f5414f82ab24d13f567ea9198adcf4d5c03356e58c920a4ab71c53501aa07a2b70c4f70a792426484890b0af55b7e0f881fb03ee2ad2407c835101d2a6654c849715595b76251850123415b6eb6d96dd1bd204845f956dd8252048c5da56db96e631d40938ca4a5f7107427d919c9e734bec61c92fb09223ce2b6cc5d90116148428c83c8adaf1814a1f56d58c2e15eab69c50f076a53a42a681cd03a213b437d8798ada30314a859410a97f07cc38c94bead9f031c3028408ad9b081c394854aacf70114b3d56cb80fe08fab64c6f30df61b6ab63c4f528215b1610080af274d5b0e3029664ad7b05b4b5e56c18916222ca61853aad7f07cc0c956bd83e60652b5dc1f1287554a616b9528abd310c42b195e8ad7318ec13f54b58e2207e4a5a9542ad6f03f4ac5558980825622b5ac1b127b959363889536abcf133cb2695e6ad6700041a756b1854a087ab57c3e52ce5407e22e901eabeb00d4afa56ad83624ca2b55c1b129c5596e020965aad53112c32e45e790ae179ab53c7910e8952e602294b8ad4b01fc11e56a3836204e2b50c74d0fdd577e22083cf2bbd557601b80512ab93cd62318f34ab4b164402495a49edf012498b4f699ed259e47b7530583fa4c127ffcfff099e4092b4fc025002a04dab4ec6390cb95a6e02893489f9709241218fcaad334c6c7d056978cee213ab4acce101262d7ab49c5cf047d52bea5780ecad235a44796568dad1a5a4679884f719c15a3e221901ead0b14bc29984c2a9d753ac203473586765a140818734ad1b14c4796568b8a5e14c427d85011e155a26a108628ad0f)))) (q (q (ReplayFast.packedGroup 6 0x2f42c6cd8d931b70b845eb58d98d1e54a2be7d7cf1849635e1708c06b1ab029c05692fea683090c9a058d3830a07a2c68d131031a464ac61c71305c2630a8fbc24323ed5e860e781df01e93d8e3e888651ec6633438c86292f4233cac67d8b92a2e51547a14f638fa61f4442388651ec66336c5e8f42b19709c4c64c5c9318f16242fe58c58c4a5d2ac61c8470eee14f45f393f716f93c3e79785051e1d38be389853d31865aec16b8e2eb1870b5c6465727aa6612bcb9358c18de60814c5fc6d90a9962f638b8628b1770d0419f83a2b17361fc0fb81f116f9323e64782d5170133b6bc4829499af07dc0f88b8083335aec0cc8beb024639fa64ec7f30eee62e466b8c9d1996525467658b99d02065272cd5291cb1539e67896bb1d09280e5018918a86f30a416a8e54a4f34d9ca73950e97b707f4a1b488797b649dc44383e107ba49e2a1bc0950a0650dac5bc51b080162d61d39126b1674de47cb58b180aa08a2907d20f0af551b6289946cb15f13e4c0358ad83ee07b456d58ab83fe1502c54c5032f79629ebc4802eb137626c5f658a5822a10d2c51c5110db56286c5098a3167a0b7c55f58a385b60b7456758a18c5a2c4c1708abab13f5cbc153977ba50a4a9c1c690b6abb34b3c153975c96575dec9934b279656576417082d9164d2cae59e8acf05aa2caac4ec1cd0a994d5e9ab806aaa5b54aca9684b109523b72c4dc2df1bc561ce0e782cca85361cc858490b9206240447e890b28522432beac6fb0e025f52c4ccb7305ae2dba5e3cbdd05ae2f1a479d82305ae23cac4bd157007a4362501ca4b05aa280abc4c7090e0e0434bc45895808a01048be58938ade15d4310588d8682623279dcf3b312a624c61b5895895e127479b5893892a30bac48c3d32301623e3228290b11b0d0cc0b988b81aa104ac44c7110e263b02c43cba317ea2fc45ee8bf730b70c8cc2d40d181a2016a9a4c0532691568e5ec82d717f5396e72d95a2b10b1604afc521380a6014490958839d263bcc1708c08b103140c27a8ceab0ff07fc0f981f916e561f6b45953ab0f712a424e8ed8aec3300c602848f181530c6618849b0962129c7934c31aec230a42468c30b0f3174c1205877a16249fc1c692a0b0eb3abc27d8ebab0e705748c958718b166012c37c58d30095d8ebb18df0b0db3b040fc8bfab0d716841bf5869840a152ac27c55f309d619e010801d00264bfc02d586582463ac2c31c1452bb561860c296e2b0bf462c8cb83d122f154c660382e11de144a6a989128b0bb5a2c14557e1afea5f82c2dc675300d5d0647c8a41125e2924ba08a3cb0b32fe40f68caab0af0b8416e8bb6b0ab1c4c38b8ef2abbf4acc93f92c32bbe4b2ac29c5893009614638486fb0e0e1bccb7f9805309f15843104e8182da05ac740584d8afe5c6aa9ec7090e0e1c0402d8487068a54f2c0bc56d302d612e2e883c6b09301f403d81e8b08f0124059584582220bec146584380ae0e0abc9c67506c65e4c23658418ba608f2c1fc08703d160962f29824b07b12540a3982ab077066c05d536f8cea4dbabe7c49518413c1e015857908693bde5be81291781392e7688ef71e0e5f3c72557bdaf7a50eac1cc013003a02eaa96d52d1e62129c7785837808e02ec0128136b06b12bc2548eaeb067085410b8a3d2ea62812c18c42b09cd60be00e8382b05b050416553c78a4e4f1c79c582b89ee05b499857d3afa614f26c0c2d91b0160a62e9823aa9af174ca6b5827874e4adac12c09b22854fc609193f0b04723ec16c89e8872b07d403283949007128c24f8b8a88d3201c3e9439586c60514253949110061dac3f8881b02ce0e542248468afff0d8cc118540afa3140409184a303ea019429d97ff1082070cbe85823a9fa5242c10c0210705607e0849594b03b10ac328581b8ad615c431058078a5a52543559806afe30b6c31657df8df61c041449811059558f60a186772c7935bebef8b9b1ade35f2befd7df2fe235aac0cc123069245e2c0bc5730c4160560b593bab02712fcaa5581183ae0c1ac07c37108fd6036b029434b017085c16458098ba65a92c03c829111160162cd85beb00717242fe56d58c365b52c00d06502ba454abffc501024614eca03d40702cd5ff600d80290175461e8be9187071a4152bfdc7090e0e018409b57f9808e04dabfbc2850591347e69a82d51a3d5fd61a2834108fd5676b03959cafe7085c1a2864f0af55fc6bef8d6f17215fbe47088e50af526364c5898d0af526164c189850af55fb60d080baafd70a1416551cb8546472abf4c6ab02ea1352bf3c4ad1ad55f960638e14afc75c745c28b9102522da2bf0d30109095f7e25484a1172d5f763218670afb7026cb5d57d987c2446ab74c4852dd211fabebc083047952b6a4a94ad28595f5627781d7090d5f4e420809b0ee250eabe8c7712d7d5f3e0668e15828e3852be6c7c10ef938561b186791c295f2ebe582e105ba2e12be5cb8905be3422be4c123032d5f1e28c946caf8b0be411d54fb8a5253eabe1c7110a815f0604a8c46af7f009400f80e0af7b4e3429d57bb85024cfabdcc20729915ede0a3846aaf6b1b6443e57b3af6a5ecc64157b58242048c70d57b3824e337ab8ed7b32e3a30fabd9c1210246343abd8cd7d05b23492a7dc32129f51de63bc853eae9b33c42518ce09fab3f548f791530546) (ReplayFast.packedGroup 6 0x33ae6d28ceb2eb13696ba5985b0bca5f6c863816516f92dc6a9487d30eee62e46d2985916e21794c2d97db218e469c0ae8b7ca6df0c64187827104ca09b46d486fb0de617fc36d84f12e9a369c984d76d31524dbcadd8d3b1a864c24695576dafa65db29b7d3e91cbe3a8c76289e18e2a278272fd8a927d24dbc38889e11d32328472f930982d64fc26d3d3e91cc632ac74f8da71a7e2fe47608eaf02d6026c2f2822d298e4c24126574d8de61bec6d486db29cf13c4138826d2a521f4c3e8877710ca62246b78bc5310e5d34788809b29cd621eba598871e816226136827109e254a43e888650fa662e46d293e116e26164c438c53306b2e5cc1a8d6ab10f17fcc36c5e53179616e1708be6b0b34f8466b8c151dfe60d609198c2b0471f143d59404aeaf5d5cbe9d83530454fa6c3f9858a6df3b04c3698892fa53d0660a84a91dfd3afe3ea94549d73331c730ccc109462dda482d12b120938be89892cd248647a42c093409b4b17fcc6787d127c221946be8f111e8633ae2f298cc99af4f846634b71a7c26302312ce2f04e209941368da90de617fc102954b09720c6407a854d091260dc047980909e21444c7a8b71061e1b5cc7b981b309e4e5c64e82b504ee329c3878c5f0c4a324674c8bef1cbe3a7474d812326dd1896387988703da32440b681950ede1dd43df886526ce18942f28d2a994f3a847538ebd27d261941d3918c99233ab46d28d3d1cc2048c11685e522dd317e2ff98e918be32446548ca130b6329a64eceb31d7e63c475c841d258d2f96c768b7296e313c404785ff061e63dc5b88cd7193a1f1c3e994551e8235fc74395231b8d2dc63898be516e233aac7bc61726ea0e7c20958f58e121c1cc79c10f08612dc63898b7131e60b845b458f3b1e607dc5bb8b6b2a8317943cf4ceb8e260c746758c6d18aa339c64d85290d56548c33a954097cb3f340b6816b05c22f92c79c32f31c21f4c2f287f3198233144458cc296e30b845b858e79cb630eac4cc2e13131637616b98dc9ec7006401380ba9c5f38bcc3d952b1ec5609604d85e5226927862f289e09ec709c46d486fb0de63d8cc3886da9b87370c7418f1f1af65e3611694049ec738bcc3d827104da36a42ff98e71ec65e34c7a830f31e632ac74f8d3f304a3b02c7ad87b099563cec3f8711288263bac73c20101e93d8e2788e2f30f609c413685ff31724f84a9487d11ec62194389862b31813d8e7b18d7d1e2217947a1587b840a03d2bb0d76130f63b842488ee6b1b7306416a8e4c9c5f09c4132985131ce09c4c388e2eb1af07fc0fb890e9c5f03cc138826d1b521bec37983190db60c3c26598db306e54ac7179429315138bea9584cb0c361c24c5c95290fa6211c3bb84f13072023c9f08e2f29ce63cc1c284132e1261dcc6b58f3a666054426e96e2b1b736a4c6d578daf1a63c67518ec50bca350ac6dc6f30df61b6c18c8522aa5362e4c678713065d3966a9498db1cb138be9f08e2f29cd639e13280f304e23834379854d0a22552c1878a0330a15dd638487072ee94ce62f29338ae575cac5c5586183ee07c45ba4a038e12185c30d93752f0e104c05d9747002e6182479c8f31405638e8ce844722fd61965fd9865195954b60b684f72d7d2a864a684f7154154aea95952d180e30942528c38b197161cbb95823b1ce2fe2beac2d705c22f32479c8f305c2608abaad75509895db675984a317f95d36ba68b80a84350843135755afaa148aa8dccad1cca5db47584da98632632c1328271311a1c04c6f98cb294a0994138951b04da36a42de987531c65d54c738bfcaeab12bcbaa58e3861e17742ff98f117462ff45fd8b8916e62f245ee871102d608b4c718624b1e317fc72d87150c4a21a442398f127d63acc16c8e36b1e332bcc76c2d9190d61d6c768ec29b53177437985ff0e02614c33586a7091261d4c3f830f1b525e2c5fd4da98b9208ec2ff84890bba5e9c6d48d41195a3994758822d0a021b6492258758b92166c31094a50bba17fc69f8ec117f2369c71d8cab061e398c1169874b1c717fcc78587582d607b4a528eaf024663c431286dd05ee1f1c3bb818f0326023cc719874b1e3217c9c987bf04a60ae417958e789422fcabc6cbfd1d8a3b0c0fc978d2f155f4e7508d41195a639cbe98e64b1df3a846a08cad31ce399404d97bcb1db2fe416c8e3ab1d71844759983517e55b7609196dcb1d324bcb6a8ca2b1532dcc5f78bf917122f740f998a8b1cf3a842818cacb153026cc54551b8632546ac72c2e105ae23c2c62c1ff26d71c642a0936b2a2d63061708c36955b15e42178aad15262a144a48a9d091e13ec20e92d6aa3709c4c60826d0bba17fcc62951b0b7a633c3e88865317a30ec7a18cf331ca128c79958e5a7f23cca793cf27092e30a2a8dd51b091209c4379870130a660c633586a69aa32e6c2568d50aa3709b4c6098b931960994138988d0b92177437985ff0e02637c2cd98530c4219ac35386d9061e6384c6c93e12a364fe427b86fb09862a2479596e1076a60c2a8dd5170f9a1e8464d8c6d18aa08b4a8d824d19d6023cc71c4251909638638b8625286350c4a2a58d99cae0b5461b58c584da6304c5c98cb04ca09c4c4685dd0bfe1c0438998df31b20cbc3e888653189637e166980b31aa5e82c6ec2e117b1636613698c131b20b8416b989927f2)) (q (ReplayFast.packedGroup 6 0x1c041f581993036624cc3e97fb2bca0c3c676419988260ebc1ba8c93033124164828a8c99d7212401c975099c333849489299087a4a2a670cce10876114c9704ce1a5ce111c96c4c93842e629a1d7c59b0e0216fc18785630ace61f46768199aff65792018cda90c4a529437d86f304ca09c40cc868f0cd616cc18c86db0b7a0c3c28a98290b360f3414b80e30986118472f83af281e39d487093d929ee18dcc0d80310806324c6db8ceb1b4e33846d393470492518c3c2878d0f16155c396875510ba027c32c800b06de48f26dbcdc31c2a3d04b974c939b6e33ac89b865910ea1e3c6538c92a1c31c04bd0848699c346e482e91b7071a3382841c24928c13d0679f9083246a014c2c3972c9927439c81b8f41192542f631c86589e83439c1c690e89b6f411c892911f071a36da73ac733017a0fea1d7c701052e0ad41d797a1090e1d3e32798a4875f1c04bc180e308de0ebc98b873330365c3cb76473388160fea1d7d2ed079a004c00b804d2c960a541f184030c6e0ebc73a8f410e9e46ec8d6914d237e0cec03a8fa1041e03f43fc873300a241723a7c2471b4e57bc2be874f2d3247927a0c581268e092479f878b10aa570491f4e759cea4ebc85e4e759cea47cc8d991c322b20cf407e820f00a258cc039872e9ceb3cfc8b7924b24a239d4225958e9e7f01cc12195a89d071d4410c4e7582ba45ba1d7d2ed1cea3a0c98c90ef21d6432c870903721c60cf407e8079075e083c02894d89d07160465387850f164c6c42e8659225a44342e18079075d39d689e90dd208e43cc8a580fd08960574ac64e5f8e121c1c05380f101e602b4bfd988d056a085cbc4930131a5392e020904c994f160410f419984e209946d48625294a0f3414b80e30e02132c262838908c20664bd0859b0b6a0e7c1d0848708020fec29085150ba202f4bf98403061e60a4af294f72ae600c470a8ceb19c2329c6d3905d20fa0924bb94ca7a07e40ec653903699c3324c6708da7240246dc124969a99c3440c87c8ce121cd385670a906b210642648238587268138566db8dc300a65a841b44dc3a47647749578585268136de89290f32296447c02985852e35369e2e2824700e6520c04f419984ca09c431294a50996623426280a701e203cc056819931264c041cf953c99d715fc9d24ce1848a5a6a653c2452ee506661368625294a02bc078808f04ca09c4c468da90df61bcc38086170c360dc420983b507d61b6c2da830f0cce637c2bd97412a521f4c3bb974118be323cc7294371e7e0662649c57f00722124c2687e300a601443c7821f235d32460298051242131ae7648bff09523b4a618cc312ec1317ec5c93e8940756745c44625863209c4132826d1b5218942d9859b0b7a280a621c7152cc52dc60f997bc94071bcc37d866b0db613c418787010d4e12242ff8a0318be62e49f08b7118865e841668cd731b1310e2ff848909e2317cc5c93e116e232440b5808f18865aec7e6876f0e2e4e4c6e14c5f89e2317a621c4f109121c242ff808f01e65e1c05d8047056a09dc6218c5fa7d2369cc7787152cc614f2621d8b927c231ac648816b18bd280e37d86f30cd60c3c36d87010d4e12242ff820509761444501835706fe02f462180f52f4202fc1668c9327063a5c74d8e891c2a38ca649d3831e82335c7258db69887606c2178205305213c42ff8701011e03c4c1b82b504ee33b416681411886329c6498ce11a7634d469b9819171133866288e8926723a32649cc9f18a23112621cc4303e2335c8d38c511925335e38b943f28ad324e76f8c091ce236cc091822d22d5310e6498c4318a348dcbbe82452e5d310e18e8c4b188631446248b69187a14b40668175292a07dc9964c9d89ee3bf2635cc6b198d324e6588c611976311caa08c92993305ac7e64c6b98d633bc64c954118a518961388265311a1892648ce831cea5d2c6984b7196e2335a62fcfcd032a1b7438b876f271e3a0a5b8ccef2e96314a501c0d5040a144450180f48c4b0c64312830f04e203c41368da90bfe317c5b88c911d4634dc74f97d31cbd324664e85ff192260946708d3e993b3b1476098652a3532469f48cab195a3114bb689e096e3317c187827104da36a4a7386fb0de61b6c15782b316e1317e31281d903a2077c06780d501e24c2437d8265061e09c4c27981b309609b46d486f32a9612e42a69795091210bc2788ceb193a317c64883a1270538d616c8e3498bf32b43878c5e99d717fc38082cd19d6323c0f88b8726de5d2e2f298e0a6df6374c734b87ab3a2e1c5cd4f41863a32fc64a8cc516ee330c7a0852d02ea07dc0a297cca34f469c6b18d331ae62e6468087c702d6618a7a0cf4118914c26132827130a12f965f28caea34f35e49b38d329e833254662952318c539b60b6816b1cd93ae616c8e3299d75f54c6d4c8fb132323a312c27104ca09b46d485ff0c4a0c3c18c936f0dae0abc1598b7119c232ac74f8eaf0a0a369a670c319061e4c225b8c5ff317254a43e987d1108e21945b88ceb1d72140c27f8ce118993ae638c85411e0a3ae499f850131b60b846074ce18a0613fc6708b7b19be12bc4f04ceb99d6356c62985051ad533ae675986d1e1f3c441708c1499d73c3c6774b71978a54a43e998b916e2314c6b798351af92dc6a9487d110ca1f4c3bb85ff16e233ac6d2cf411e21) (q (ReplayFast.packedGroup 6 0x2082ba6c07b01021e62ba0c52d0a52170c1d5573980ea0eb2b9bc18d0a115cb6294852b01fa108ab8dd31b1061483e1f980b886a70cfc1a9920eae1f014c1b45705809616441f287e4a0b306c482c56ef8c7a09fa1d8c5c307615bb63c89506adcf18142809318ad6f198c33496d4ad430ca4340870aa063022c818447988f25b8ab4cc7270c2615340e88416a38f006401380b6a2e3471c15582a122e15a2604b97c0acd31a1c24254cd860253328e3d1510546471ab33c649051d55e62c29578ac9f192c323870aac6707b40f78ac2ac4b190431f870aac271acc18354ed83de53b2a0dc0cd283557c62c485beab8319f433d857aab531c5c3a193b92ac5563e2e796caa83307ec06387170c0a5062a12c71528494eae1b893ab03be105aa48c145093a5e722d8c27501be187ca4845a98b5216c2ac6c7152a8916c62d89386aad71c6c36d554186e2549aa9ac70f2a8a210c422887b10ca1a5c374862a80df16046d3406d8cfe1212000c06f000201b212ac58304aa18eca9a553d8e4612fc2a355298092547e2c69316aa3717341e554eb8b461c2aa73d6ff0b7d53661fe83f929af164498b543fa5fa1ac4a5886da89331264a1f5491882a4f3c130438180ae0e02a41c60728c551fe0fd832ea8e707eca33c7172dae0cbaa31c70f0c5551861169358a87f1814387862b10c621a440d943ea65f010410f932f025551062b785670b7d50fe4039792a8734e9420854378c8610baa11c56f3041501e30298e0a7d351cc07753d3818e55ba4b5c96b12da00ba9d7c6052fc94e961c280570f314e3e0258358a6eb1c3ca20536f845a1c5c303936f045e06fc0e2951ea6df1ea49c987c10f960bdc0dd9454a6b35014a0588070f594ce62d385af270d4cb639193268267161c22496b6825b04cc002812ca6331c54b3453098b365832971c0352e094b8601a9632837b13cc0de52d9836657c295ec1f5315949b63589794a4a318bcc29524f8d0a5faa925c6852fed48fe3409782a4271834a4852058d0655aa8fcc0392ddd47962c09624a3831c8cc0951af8d625f1a895c68b2f0510b60a5842c9dcf14b4a75412f81fa04ba482d1af120a3bc42458ee69887310cbcd4f3f8daa0ad26bacd752e6e5ce2793c7110a792a660fc9406952700f479f46118c2244ac7938f30921f243c54c8916921f4704487849d152547062578495121144ae89597cea377033404d9512a36f2e44bf38d46920b46bc2508904a35f3b7477084951db1430e82e90c3226a090c8f651a787d650e2881d1030492091c8db5103a2060914873519d952e2a8c20e8a8aa31b021c1818111030943862c190e0a27b166c310512da66a458422a843b233d42a68548f2ea2133abc65284f71d5920d69e783f88fbb141c41a87dca1fb0f3c89344e589fa140c7944089811213940c250f98b0e0114b0950f388964462875c043008a454a870d4670cbd416604083ed017539d673a9058a187417492350c1840a4e9a85fc123074e10748c650b98e2a5a24bcb50a9a152309c617c48b185d42a62519790a1431c54a118628a10f12849fc505da0ba0914a3f505da10e43b26b3cd471722126c6b34bcfa0ba2f3a73ace752382091c8785069848e09248de505d848e092482e5059a49e450c12191f881a7034c07a4f8d88b20d427a0d78b1d213b8e21f845125bd397e22b844f087a4672409c7090e0e204a717c59130051e0602a87809c2b10ec8fa4dd587e21b6a6dbcf8d293e5c2a6d4d1ed07a2477a649cc93209a414c22390589927324c22f8449217d324e84d844b21252a3624384c4920b123c771473580a25b9a312cee30922301a2efc66f0cce183a1d7c7152ccd066630b9375311500c60cc8da90c4a00c439a94a5052e1bec379826504e2177c36d830f056619bc3339829079a038c380859b30e20e24c5d83af2f420ff41ce85d1090a15ec4828f411c2a16048789069238236dc12397ee920b184448247339baa410a2efce2f0c4a00c40cc826504e22a34a5283cd01c6177c3994bcfa076091481b45e385ae2f3a2efc3890e6a0a5c6b7975b1cbe178c2ef8c9328c6421e12391bc992743b4122903b1e76091487b47339c5e18946d48031033209941388a8d0e665e84290826d0e6a52942ff8701073a121462f8c92a103411cb27906aa0ef01446764e2f8c4a36a4018819904ca09c4546873307c60f34071859b073a622c31085d31c5d3d068a191f92186493c0198f3e8e670e8c39983fa9ceb09148844a8d8c4a00c439a94a52a5609c413281991b521894018873530de2a3270acf411cea43c470a91c09ceb3cec73a4f41a08a38548404f3b80a2370a73ad205268243f272fc5d3061e08ea70ad3411b4e00cc8344a8d879a038c1fd94d71c5d1cce2d087330179066601881990e6b1bcc38098308333038c6d48625294a00c405780a7015a09b4132827101e203ccc469809052e1bec37985ff0e02166c0cc86db0cce61c415982af0712317c1d783e7073a622cc4997e12f465dd454687352eae3ceca948717287d1cd670a90a121524204834907720aa42e484390c100f201549e980410e69385690991e91b8716046764db782ba455a676c03726b2087a546ca8d19275d5cc708f3a951b4b8c8fc90c3249e4af496c91a324da111401b921300f21cd21d7c3f707460dd620580bc8333) (ReplayFast.packedGroup 6 0x228c03290bb329a425c2249056b29b1114220904ca1770cfc1a290532176116c84954f38d46532a0bcc17929e5652e3098410b293551ca4b9404a6270d041a180c5018e4c4aca2c4af092e6514547867f14fd651e1a0834502860514c9f59458912125cbfa8a7eb28717741fb59418502629aaebc5832bad64fe4f98f9714fd4c4e5379313135564f6133823cb27759dc9bc8111027d478e325842ea39f473c8f159398ce23f52c9bc16b0a06026ca255935a4fe4b3c22f9192b267466422492c8a4af13d428184ff19b545c68b89256b2630814996592f8b92172c385473b8b0e1cea8bad1a522ae0a848ba592daf662dfc0948bc2b2570f149c159238a2a04fa5eccbd932460b541688df0b253128c79b59278c8610d21e0c0d90781649633186690af51cee022873b069d648e5e182cf17f5374e1688d9297b3374c5ec82db1c794b9e8c1844f22fd46ae97391a308a646aa973c45508be4b9ac90d8c32272111c8a2591f836a04f2c8ec67f090557fe1f695feb237035406783c6b2331c7cc8bc51b0a8d645695983d322612fce5c88bf2825f10fc09743c187821e62a5cc58729712bfe57f93a915e5644e9bc933ea9fb031c249943529fa5632c88c1f309ee14fac87c5e50a064282c12c521080138a6714979ab0131c8c25d954aaf8707f4be156058cea12740a28605018e101cb02846aa4af495c8ec568989b21d3aae9c1652bf549ae02895d288c70f7c231925295eb5a2457a44df8baa137c1e452658116176411e5261ac9e10d292fc56b0ac616fa231c463079a57448b94f9985563e62231c3cd08c6005c92ec58d0fc9118e1e695b924be421423191c924c649840af80fd054a3e62231d26508c60f6492e526587c2499292fc46307b20f84c12925f079a60242c992690896498292fc3cd2b72497cc85926ab04b118c1ec83e1087e4984932925db2164972231c3cd07b20f842b885630fca0054c128463087e499492e970124c160961e69809ab7a498a231c3cd0ac61f9400a8571210a0f641f0848902be499492e98252e020f1c92c92613012118c610590d8c86642e26c8434a7d307ec04993e8b16762cc99f59098166430aaf6d5ed0bdd641e2c680490b7a4c5ac82c4592cdd088e3d7820f0c7603ec426872b04465ae2a54c7d3100e181406394a9018e1f4c3e8876110ca03aca9c808f0bba0ff2a1ec5332879640e324829490571414c0a480581363f3226bc3a70d5605d4a4a84d7105606fc4028406b20305ac17958fb88fa0e1a077c2fb052903a607481bf01dd530e19081430ef5507627a83a709ad2f8e0fd80c7283a5b3a26bc53f2986135a5c8d8fb17c62e42c7fc4bf27512f8e1318bab04da2b1c18b8b7b29560c2c5f1583d8e2260f2c7ed421282163ee1378c26a8b706fca2d885eb07f08e4041983eb1f312b42a058f78c0e1c54c7ad6632b1963c638a93e52b1952ae0f794aab1df136c21758dbb1b644dac76c74f1f2d63a65188a2f005d240648088ff005d637ec6f97f11831637e16e82e11771637620e9542addf040cb7758dba50a0f7c96a4e3397de38cc1688de4b1a716ac2d9857ab19f0fe4a8d8400970f430c501cb871405495e8b89257053e460ac66c3df23d9630e21d8453227d1d4601e82210ea20272c60d2cd25660f648984efb9df6630478484911831630624784a918213bee6078efb093a3c0ac5ccd371abe0b845c658ad8ad215842df58a9842a0982c53c6810595629614182c6a46b440c91a91d70486447a7e7cfcf044d4d3e2c0934f23c90406080878cb13b0b545cc4b87865a2e1ac4cc1f703f62b2a2f7c5c50bdd130635184c08f03083c3c0588d8a6614d41ce9862b1130acc09c55d7888e59f48b1d1632c4d1e762c295d72c4d109e07e844b0c72109a118c0733112154c2a8879d0461622610e8f610f0a155c3cd82309ec33d8410e54dd89f65372a42c4fb2a1e52144455887818a5422c38c6df0dba107423584d5103320a440c586d86561874385544b83e6512ac32c2af267d618e2cf837eb0b71c7c2888546b0b3144409f58218a2a0ef20c0c1813041614e99f874f266538e6102854897ab38e417082d717a938e65fb82d91c7161461cd9834aad3048470c53bfaad2010407d93beb09f0dc4c0446418c82190cb7e584d8fca4e0ac1ac59306ad60961ce8356a7571bcc37893aab04305f40175813877614542fa83f6b013120423f81df0e02105abfdc201274d0dce1b9861b082d5fde20884130e02077c24357eb8d6213baa6dc41108261beca6d548d83065232936c71f0a22627493646b58d6a1ae42bd57e781aa105abf0c04b262d4fbe2c193eeafb760142df859f082d5f4e00c802b026d5f3e2ce86830af55f3623784d92e0215c421740038a5a14a400157c7906e1422be0c7230a8d5e762e585cd09cd5e5601f97390fea0d3203cc52d0a5201e42e383b2af271c7caa557918e3e151ab8dd7412e365db2bc4c01f026d5e0e3c791e4aeeb06d41568138a0b3011c82c43ad852e43e2001c7e90e5a1fe43ec83ad00060d32b9cc52d0a525ce2bb9c1b329c55db629485270a0d5d860c394f6a7df111c1a793ef2eb714a429586390841203e294852b0c72110cbad880f08415d6e29485270886141abacc01f263921c6294852b088e18e443893ef08415d46295852702be10fc25a972d1016))))) (q (q (q (ReplayFast.packedGroup 6 0x16f452947cd8ee21f34a8b5979929614845345977b2ee2a1c24b8906b2ef122c2488910b2eb654c4d559739232124454754bda97a51facb8c0952da16516cb8848910c60d041a284812fea24640e786f1328a4c9c557594589466512cb8d971095e12844835971b2e224442548a86b2e31224cb7d7f50de20d041a29779aef21202cb5c60714f5647e1a08489068a12040ef83432fea1c0420c81d70df213bc3788863005a006c25484a3154e29f455796570a36552c09b895314da23740918095074e434ac8ac6810d4d62ee04a9508b163024c7e6511bb242446abf5c2b32fd560c634082c8885314ac2948428a793083401e8075279159062c39640ae33006c1e68029016d08c601e8230ac4300dc2c09620a4670cfc1a0987706825c6414b9233216247a4950858721f20f34014801b0686014c67680e330615c363b0970cb06302dcc8a5233ae320cfcc5d802d004600a42b9801b30620d9420f89a112d608f4919822d0612282ac18d8bb31620b5417089eb30622972c58d8bb11f960c63408a34afd700b400d991eae6b06c40595719b176271cb8c826f2fd55c66c5d89c72e6a5c641b25735b176271c4b69735117a09b4bf5d719083d5cd6c5d89a114b6038c13a88fd03ea63c49d48a56ae330b6c47e54818afe5cd28d2c6070c0a291e4d2995314c1290e303860514fa654c4dd4a3fa6960d3a51dd71900d528e637c86ef0d4d28d638d983094631664c584a2d867e0d148b09293140f469422492da93d325d40668956933b09bc20f493184da107a47dc60713c111b627a94ac883f28b45218527083e0d944ce8323005a008c014833f00360d0c41e8a3508da0334c748a07147e558449881f3148e28c41fd8a3b011e27a451c948111f555866c68029067e148485fc0af319d28c651f8a31107e42fa51fc023003600b4014841f107a11b4c748d8d147e28b4521833f09e213dcc6780af126142fe5168a4311f6125c0a28023003600b4014841f107a11b4c748a071b1a28fc29e9871147128c6011801b005a00a420f883d08da63a45038365133a28d40668a2d1486149c1918a310e79281e6c68a3f02da05d44988311140d363628a8a4a907b0d041a1988a88db28b4521852706ca26741918345146a033441e8a3f25fa292c45d893109e205a40f9846d0a7620fc39e89e9147628c60a288fa88db22ec0eb8a39145a290c1a083450912122c236483d945a28d45218365133a13d41d3942d295a20043ff8a07105220fc41e8311126120f641e86dd322128b620f802d00360d041a18345294a1c7ccb38a31147e3634516954b097228e4c458e0d11f604dc51d8a35217e24c26c6d967147e107ca528a3106820d0c1c4988b146a28e41d38d8c883f0d9413a802d004600a419f801b0686107cc7485f907f6008c00d802d0052107cc7495610a4202caab0c023003600b4014841f31d244b62fc9968883f107ccb548bb86860d14bf5441f883e22ec5214969891244b245dc8bb03fa0d944ce8343068a25a404b8e2732921d6411687ff140e50b4ab0441f879a652c20f8a34b2db07f4075596bb29628d2a85c1fd2a1614facb4c33f06860fda4f4c341068a3e5c4f4814311f5652e1a083433295291e2ee85f9148e18148504d8d94620cfc1a18d8d1459659e2888a4ab2cb130c811848686cb09941b25963867e0d0c057852107fd65862fe9382b2bf2434a4688f6b2b74fccb5e54c783de29dc5108911150e14b4063831f02d6656ca40d481298d656e1a0834502860514cacc9fb1f2e2a52cabca652986650e7cb89ecacc7177431448cd91663e5c46654fdae7a227aa2ed6630a714dd69ba8aaf0e2a2aca9bac70f0e222aaa84bc3d125690d96131836491df26fc4e688ef018e530a7e7c9291f2e250a525c343068a578244cc6052f1521ee4a090971269218e33f97f486cb099c1b24513a98200a419f801b068602cc1fc446d890228ea20fca31117600a400d83431c1a49b449880b5147e0254c5a436586ca28c420f8a2d10c60d2451c441f883e0d945189953146a291c30288bb10f6656c289886908da18a2289c0c70ec2201c075946b012a0e9c4988a3f02f3144c0bc487b8e1e16f452548639462291c2b28573067e25a42fe85e52505107e1b28a311176654c51a8a47067e290c38a841f28ba11b62f28968883f22ec0fe8605145a107c52584ab26e9107e45d8a2d29fa28ec38a8605067e19fcbfa88fb09120194a4e94ff07a642421b2ca4732a628d445d994306ca655c2de8a4b14861c5430288fb2cc65cf21b2d953146a291c30280c71132094419a833f32b6655cc5d8489097e12e447d8a4b147228ec02e805f0e1e051433a862b10c621a440d887b0ec2201c23695430d2e03aca358365083e111c03a8fcf2411655e516806511f5650e52399430e2a65645215955897e6462ca1c8bb148e654c51a8605018e0cfc1a199551486656c28d80ed0ec221a4ca18628b2ab655451f80c732ad656628d9958b2bb19fc25d97f4b2b707d447d5959867e0d1484890af2166110451c595783fa03b43af8845282213cc51c595586860d148d786b11262139c27885150a2228c452180952609654e30f9952aac3523451f548b86c6522c2499560b2a70d041a180df08316546225917eb29f0d041a18613083142ee96b928f088e4b9284bc8df067e) (ReplayFast.packedGroup 6 0xd9446ec2d7328922269ba819106820d1444488dd123319d433b993e91bb1aac294831f093a213c9e3883f128262accc34889a6ea13cc24e945c90531aac294831f032223240de88cd0cee20a4427883f29f920a63028607118a654c455474182ea1aac294831f032212740fe958d107e1d0433a96c110511d0624e958d107e14a40c88341068a1d0453f8f9713e619dc414c84f0c0a181ccba8a6e8e831274ac6883f0a5213cc3a088290cee213c302860714e2654c4d64829911259923a0c49d2b1a212c41f81fd06820d143a08889109e19cc24381410ef603140638828911318143038829b28a654cc8f4741893a563441f8677109e181430388dd06820d0c1a297f7134d11b69ba831f03220d041a289bb08da298c5348a6b234a299c46081bd0a4e13cc355941113c22992236c19106820d0c1a2846d12321d045458aab154606f4bfb8a968e8311b448c995326ea0c7c0c88a430a521aac3a09959150e26d4cb988d50dda222427c80c50ebe2194414862928f20f6407581f512211d06355852932a64dd418f8191093a0d041a184f50a72211c3a0998310a51d0633a8677323e1d044664a43893a2a7c4a9c9b131ee2342236d375093a0cfc4a9836508da181426b8a83153e26c446884ff03fa53fcb6890a1011e4dda4a9d375093a254c26b8a83153e2a8c46884ff0a7207fca7f884521421d7c5214a29a7f2107a236caab154611b44db49bb907a246451489bb14ba29b6302860d136d29769ba849d09ae2a0c54f8aa309fe5e5c422886529662602514c52d26ea0c7c0c8849d06820d145318a6914d6469453381bd09e61aac53289e12f2d26ee41e89190a5a4dd418f819106820d141b289bb14c629a453591a514ce06f40ff84f30d56299471f89e19f2e20fcb4b89ec93770d9441e891926ea12744a984d7153e2a8c0ff89e11301135e4dd84f509ad26ee18f819132b262bc54349538dce18145558aa303fe05d4a0e4919a6ea0c7c0c8849d14de29dc53d8a730a4e06f427986ab328a14e433b884710a6181c4d388dd85ae0d920c8c8dd032228a246ec3111231064624e8a5d155e0644536895315662a3c27f9797107e209c48c88dd068646bc553949532d1254e48c834512a64bf4553495394ba2abc0c88a6d068223749db8a7d151e13fc24e8273083e4fec41f87ff285a662a48cc8dd032229b452e8aaf06820d0c85f8523154e24649db955114f924664a990bf154e05b44dd8a5d155e2a3c0c88a6d09fe4dd448c935aa17f0d0c1a2948d145226ec52e8aaf12a607cc547819114da13fc24e97bc9377254c0c88a6d0aee15942b9856d0136263246ec8dd33322974557819114da2a3c27f849d03fa14ec422875f012e389c4dd99532a8e29f2521c3d92a8d064652e8aaf151e0cfc1a1819115664dd46c68aa709e6665c4228865217e26ec52188dd2da244b4ab84a43a17e26ecccb884510ca20fc9c98d8d154e06445598a4314ba4dd4557849d107a29f431494050bba6664123953732c6254a85fc1911566665c42587d506ca42fca2b8952a17f148485f59998aee15942b9856d1319665e52e8aaf151e363455384f303224dd424e8538b2d320f453e50bf94ba2abc6c6819115661274014833f32d2563446e883d217d65a6cb4884510ca17740c88ab3148629749ba8628832336340c8512d8bba665a0c8d12d154e14844a98a5d155e07cc54784f3093a14ec0b68a5d155e07cc54784f310821dc448c85f9067e0d0c0c89997811e0feaccac51b0a27559c2895993a2f2111c8cc491982462462cc7c345232129765478029067e006c1a18345331e664c5368e0d12a6297446e80b5012a4e0c89791170da62a6e223913694bb659c553871f332629b4547833f06820d0c1a2988b2a9629f41d3927525620d2420e8a5d09722a6acc9c51b331f0cfc1a1998f33230fe4014801b1c1a5294059598f951e00a400d8a6d0e3e659c706945f154e254c05a88dd09f2663604a91328c9b0d0c1a2864cb31709ac4dd598993d601944595987862e107a79cc7111e71266618f83231331661606380c5127a654c490597b9416019445b58f183fa63c2cbbc1fd27d95ffe30697feb2b30d041a286750cee6562548c52b0a522a42cafc343068a657aca2c341068a27bc7cb8a70919b0d041a288ccb23f0d041a289951f2e26b2bfac341068a19d433b8fce895748cc24ec48909561272431c43f2511127643184890aee15942b9856d32ee12744848a952fea5554c8f57f5893a250c2b9856d0aca15dc4848863005a0cfc00d834514fe04dc09192ef22fe595e21c917a90c7651424e965689570d041a28481039e5fd4378833f264e0e8c255848910c665ec47e5657b2ee2a5428d9656b23f2a6c2548a7eacaf647c24496572ff965de29b85770aca15cc2b6997714fe128c48459838bfe1042cc0c363242565f638b862ab2e718143038a7732a626d2c8fc49d323d291e06380c5148d127624e997311fa123448359738922126c528449d893a16f4cb9449d891e1274483597b94ae12bc52e596f8de24c9ac8fd97b32de65f42448863323d65be244996f32f565fe13588d4b23f647c48884a1123165f6483997d095e2a1acbec48910c62a3a255c48910c612ac25684b1155d12ae2448863122212ac48c597b94fe15dc2b285730ada242425484a71536)) (q (ReplayFast.packedGroup 6 0xd0c1358a15291a2a0c3268311128119360b684fd100909ce1358a15068a0d0ca468a83079a107c13988c90c9a0c444a08095329662d4537464d8052006c05b44aba5824f9c93d83d9224111b6536996b134d09ae255846d04d6292c27888bb02d23634cb3849d0aee15942b9856d04e209b49ba841f1f9a4f84534809b130912ae236826b149613c41a292fd1b1a659c13889391296253c41e893d0c0a127485c85e5123911b61358a4b09e222ec0b4834525fa659c18f8191093a11b44a588a30e2207f429e884b330a237c2938341068a4f14a618fce80d71cbc035446d805209ac6c6801b117605a4cb3831f03221274016802308da12ac53488c10e2207cc9f58a47109624042938341068a4f14cab44ab84d6292c27888bb03b2659c175819109561c449ba994f0c9912ae33b84ab062a107a33bc02d068a09ac97e801b026e11b452584f1117607640b48d8d32ce0bac0c8849d0aee15941a083430ce228b4baa84c508323e5c32685270e2207cc9f5884110961dc441588ef115d193646a8095298d12ae1358a4b09e222ec0b49967093a12ac46a9937114d12ae2bb85650ae615b45ed98b1130911b61358a4b09e222ec0ec816932ce0c7c0c8849d150e232498987112662651c483426b895611b438f802900360d041a18e0d09ae09ac43e854d28be107c0e880b5082619dc3268941127a13e4aa7464d90fa13f4326998d1191193620f81910aee15942b9856d11ba0b84484864d120519de0c8802d004600a400d82e1120109ae23684d7095605d4355819109e219dc4298a6b3296298413589a512e208b4c1182f684d7383426b893906ca09ac38988c1316225c248cd19d2561214e429846c91bb0d041a28f9711e5214e26b8e0d067e0d0cbfe89528cef13c423684d71c1a12ac0c8834106861c3c33b88dd10a617fc302841114dd23760c88341068a2462429ca630d5614a418f8029067e006c1a0834310a6213cc0387f310be29bca3c9953311626ac05a93772ae119de0c8870f09e211b426b8e0d09561aac294831f06820d0c1a2867712725fd446e8853300e1fcc49e888b2fee250a46ec341068617fc3028411127919de311846d09ae383425581910aca15cc19f834311ba0d94bfe99610ced26b688b8a9b225d19de38784f109ae05d43558529063e00b4011802900360d041a18345234a269433b87f3111629947cb97f7120227b453081ed2c7919de3878341068a469442986750cee650c53248dd83221c3c23684d71c1a12ac0ba8029067e006c1a188dd016a254c0f884f1005a008c014801b118226b4a5e48dd89e211b426b802d004600a400d88dd28ae1f4c3bb93f7135b048c48048dd86820d0cc4584f1095606444d6808f2d761dbc4139495111623724d6c33f0686254e36c9382895711b4014833f00360d0c70684d714ce12ac05d9382905f1c3c7e644ab895611b426b88298aca15cc2fe44d7867e0d0c28d999089572a0c236819113020cfc1a18e0d128e05accca8a672ffa141404d93830daa44dc32a89d5062a1b6420f95670e2662c4468446d832211b42558a83153e2604388849d067e0d0c26b8a670bf2652c539882911a20feccb183f7011e251c278816b289520a624e9545107e212c9c987d528fe0d94bc689b089af1c4424e84ff09ae23440fe87410a8226c442583650ddb1f54a3f44d784e62f1420f44ab89ae11b425586ed13391d060fe97c3012e5312376c741093a4fec41f882710525254ca586ec905306441a0834514c606f45328f9705ae27b23a0c4f309ea298a376c19114de06f446e44d7895611b453486ed03221c4c54384f9329629dca4a84d7105e18343ea89b528fe65fa376ca69150e13e41b289b5329652b453b44ab88da064425585f9079a05d419f834307ee0fec2789979011e59141a1833f0bf20fdc29083fb0052006c20f8273016512ae2fc8191093a0cfc1a184ab0dda250479c84f710821dc41fd808f28751bb62fc833f06861bb2255c5f9067e0d0c25586ed8a420fda255c4f3032206f4388994b0d5614a418f8341068a12acbfa893d12863e5c49482d706ca2484306884f107e38fc0fc88de8957127425593f906c912ae24e8191037a652c2558a2903e6064438881750d5614a418f874104e61bb23a0c49d03223ce442581f302ea14a43a089a7323e031ca6188ec8e830644388831f093a0d041a280c5305605043a099450c1a4f1c3398a8c8e83127479c884b03e61c440ba8529063e19dca6193c70c1a240a376c8c511562334066860d2786227a236c19106820d0c1a2937508da1bb45458aab154606f454b8f9713fe1d0416b8365136e1834bfb8a7a8e830d041a281bd152e3e5c4ff86770d56149c279831f093a0d0c9e3884f129e20fc71f81fd2fee558446c46ed88da4dd424e86ed15062a7c3a08a7332a620f44a947418e824e4c3028829093a62ac42587d503fe0cba414c36513620334a2989808e83181424e883f10be4facac6894711a2598ccb146eda6ea0c7c0c88341068a14a4355874132b22a1ccb9884f10a61bb442f87f30f5620a44dd89fb1f2e2a5420e89ac9377064416c8910935b53741e6997914ee0cfc1a183f70bba54e2444c41d2f6d20a62bb85650ae615b4ca9883d136a23549da822d13091d069ba81910e8220a441e88890c0a181c53789a7037a) (q (ReplayFast.packedGroup 6 0x1cbc116896a8e5f0cfc1a08345247248bc223923c82e7031444d80b50d1e127419a85b90d46296c30398f714ae1cbc51887970f2a1eec172997d10d2072c0b781730e711cbe528802d067e006c1a2825722ba1eb409b81cb02f205d452a406384e602d4326983102ba00a42b98241116e22f44558063114e15dc0168293052e0cfc1a08345045a1cbc8b49239245e5a0c91e91b9088e1e72397c33f071a0ab48b3464d805209cc2b982410aee00b419f8341052a193420f872f10a622dc45e88ab114e08b4402887b057248041c6920290f70cfc1a09227071a4892429c2730c9a107c39782d1005a15dc14a801b0052214c4c889a10626019449080b310f6255a429c1f504e6193420f872f05a2050c0168577052a00a42b982410036214c0328a0b138e0c4c49a80b312da08b40499101057243da429c0290ae609044cc880510a60c4c4e1822d12b9214e014801b0166214c496896510f7024c81c82b92079214e062822d123a05ac4298f4b295d214e06282b91e9a52ba402d07b057241ba397c0290ae6090400d89e5331222cc4ca8317125202cc4b0822d012640ea326c27313320b544f299891166265413587430a3f07dc05a849d0eb21d7c422954913f665744fb852b028a1cf40ba816b13f205e449442738a720b5416d8273061e26fa139c53905b609cc18788af107a22bc13289cd06820d147cb89d103ee02d424e89910c9a276438c97ff0a3d193645780b50b7a271c1a083451f2e27444e68363068652344ea94a513960e9c94d451f8b7a271a139c2730a720b6c18780b50a3e1c5c2dc89dc8a3f0d141a1948d06823e5c54889d1028a275428f816d0622249228fc1f7063a107639e87cb28fd09ce29c82db05aa02d41399953083a031c4f7851f1399107629c82d505b609cc20e82651165107605a841d0a3f0a04c18441d8a720b5416d827304ca22ba139c343068209ac139830f132222bc066988b139909ce05f80b5005215cc1a08343018a031c4c889a732820a040eb84190df651da135c3410686265406280cd1166622c4f741918d020b3205ac191083a193405a826b125a10740c882e1330d02d60c882730e22107405a826b093a147c50a8a0f27d636344218a1d10360b64c6e86768c9b0b8429c427384e609ac510851f8a3e14e6185841e8a3f10741708190883b241c29c851f04d61074caf45398c9a15dc2b285730ada0d041a285388c9b09ac47b451f84d623dc2bb85650ae615b41a083450a3e14e64848f97061623ca28fc46104e6131424e83452585144e01c8a3a89af0c2c13a4273816a00b40118029003609cc26b890084e70d041a282730e3e147c28984b92ef1147e1a0834504e63e5c05a8191294a147a289c341068a09cc7cb80b50322144c28d851f85b227b2289c0b50a26135c52645138036147c05a826b005a0cfcb7b8513141e298c460831100ca04dc29c994d0246415a28fc4d70a3d14e6016801b026e21ea28fce0d0a3d09ce26b8e0d04e6147e05a893914c600b401180290036240409b8123331d09ce05a8a6325e602d41358343068a283ca468a66816b02d4139833f06860d1493a92b10a3e112422092b923165fac95a451f867e0d0c1a29275088e4ac205ac53932ce09ac39785393296193413980b50a3e22ec40288a30da60e9c4a38853130122ee28f83cd2ff9228e397994b0a3e24f413988050da625d4429c09b10a5201619f83432705193650e83a7142502d639795670c9a09cc1e6802d00520cfc00d83431c3a02d44029277061e1b5409e88c9088e6542326c27304d613c427c85051496287418889468a7309cc29c84f11496193229cc26b06860d14451948d14420d141a1948d04d64bf449681f3117605a40c88711093a14e44208771068a0d0ca46892d12ca026c0ca48c9a52e0f4c8a448a38e5e09acca588a312060e9ccaf48a383221cbcca588c904e6228c46a83a7296a651246ac49d06820d144fc8f97098a48ca464ca9f074e29da451c2d903211cbe397826b144a0c443978345068609ac512948d1546232453d83a711462aac139849d246624644a7802d067e006c25c8137122a606452d48c98e5e0d141a1826b144a523441e894f079a00a400d8345016a236404a88c9233a44ba464c34106860d14bfb48a38e5e0d141a1826b144a5234551894f02da09cc27c83cd03221274014833f003614dc38893eb0a4620fc3ff88a3136e50b453d883d016a23644028095223a11249ad48a3868a0d0ca468aa332a6554453d472f8e5e0f342b28573067e0d0ccb04853867e0d144d6472f879a00a400d80b70e5e214c369826b079a0d041a1988b2ffa46bc1888343143a284c4b285e5304d214e1e68029003602ec13582730e5e5c641a08343311646bc0d98311143a284c1a18345074e4ae48c5844b25611cbe1e685650ae617f439748298e3e1532397c72f079a0cfc1a1888706225ff2397ca4b04e609ac50e84f910521cbc19f8343068a4aec94483d125b91cbe139826b1496287427c841d14321cbc2f289648e5f0d0c39792be90530f344144805867e0d0c1a292bb25120f4c89d472f86820d0c1a283a72fee284a33bc341068a28647cb89e48c9b13fc27c8a9e84e709ac50a8311032209cc545870f04d628544a0834506865234541830b083e19344bc427392f206441398713068a) (ReplayFast.packedGroup 6 0xac00c813a8f2715941338a788ae715cc120856514ea099c554826304ca2904469898303f6181410a93d320d263823c0c2150e7f4b448f5824524891cbeb09831a8dd3472414d91528dbf140446346778dbe2a7433b89488dbf1b7c4a284f3127d1b7e27b850115011a6e5508aa88cef13ec54245738482099438f8573048219dc34d86a18742646234dc67728de15942bc802b004e0064059851b319e15342a381cd09724c74c2c4677a8de099c2b3856f003216fc13193172992006401380b30aca508c0e898a90bfe1bec33b81cd0af200ac013833f0a8a12ecba498ce8cef24cc52c8cd7145515de00c8567262d15ce120857304ce15da32ec1df04c119360fd94068aef09942b285768c13159c00c85110fca221a2bbc5750ace17f48e38027078e0064c2645738482099412091c704ce15b62b38575042a17f4861896e8acb037c30f98a88a3f2064445446d8a5205b40f798ba8483147c12089b30e3e11b4a158f628a3f2554236851f0aea159c2fe8572848309044cd846d13462f1427f89a88a3f18cc4aa857308da09c48e3446d88da17e42bb446d8482147c236899f0aca22a4a5286091365159607182748a3f090428f89b3294a09d428f89b308da15942b380190bf24c5cc5b451f8ada09049b5899a88db147c48f8241133611b432689b327f226a2326c241133665544dc82e111d111b6244846d323226ca236c46d11d1182624f89a88b8f1814c5e45778aca25542b9c2152185159600c80270a3e02cc120899b294a26cc3e68019004e147c05994a51366247c04785648a3f0c6428f898e8adb09044cd81f711d11596b5e89af0306265ca1d850113511576302853983fe638228fc24113360b6c474449d8a062f12236c4a313510906120899311d20b4418a898e848323a410b983113720c5416f898e8307060c120441f8c3209821d4c3630ffe205c20486e92e490a1e1438306866f187cc25427d8452156413e416f8c760e342cc858300720cdc028820f053a0ae451887970f2a1e4c3f6874b0fc21ec42ae836b2bf601a41a696b904fa18241d480c702c605640b78ee6883b175cb5243658d361a843854341a2c24cd44b48a06867f61dc1a0833f071642721a2c5990f010d0e15095788683424419fc38f072249c219ac453087a4a22139c44f089a10e4946426b83e607c40f78b388483085c10a86bd060d02d626594f480bb160c1a7402db29a415a011c6791111006e011801b016a16e448a402380460174cb38e0d04821f4c3bb802d03f6006c472890d120e237c049816d09f60652120c02d0e2e51fa02ec02d03f612749b5801b1221008e02e801b113e659c05a995d00460e2400d83410686529441e890a80bb006c488802d093a631202ac501302900b600d85770aca15cc2b697ef133a006c48a841f04da227c1b288ed0a7223dca55831711bd00a63d2884a8047006c02e88fc8037015419a8273003602d424e9233107a4704cae80290ae60994120827114b628945458a9714f626dc1b18989045a1a8c397401b80aa02d4136841f05aa0cd441e91c10e4614bc139802d004600a400d862304d6282c4f58265302e2684b5086a926de25aa135c05504ca188c02a80b504da107c16a8335107a6574391852f093a605c19f86e50d525a844fb89ef04d60514c069724867f0154136841f107a09cc19f8055066a20f413980b504da107c0fb82d532ba0d140fb89e9083a25f21a2c345019a4dbc33b841da86a3afc4044345907a188c23698e10bca52944d2433f9426269c9b78974866b127402a833f066a07e4136936b083d0cfe02e849d24660d041a28f9709850cd602a89fb05aa24c202fc1370cd60ad202ac05500bb16f405a405584e602d4014857306820d0c1a2805506ca0b5402e815933123e5c13381913062075c0ef8277047e098437d84ef32f60d940fb849d2466017c46c871711a205e6a8c936680bf0d940fb831d32a601945278a5b00be14b40638717083901761b281f7063a654c1a0834500ba23340bc8677328a3e5c19a417986ca654c538826728ce2a5a02ec05d06ca654c0bc88b71426099c1b18be3144905e602e836503ee0c74ca9817913de22cc19ac0c70a3e03b20bcd953016a15dc016826730620a4c0bc8341118a0d8c84e4179828a0d940fb9953093a05e440b83350ebe1f4419794550dbe5c9453d433586ca07dcca9849d01da031c53d833502ce1dac3e79454866b031cca98319330a048c537417986ca07dcca987590f9603b4063945514f501761b281f7063a654c24e923306820d1450589eb117a293c7cb852d018e294c02f8145295d015602e8341068a193415b802904e615cc120849d246602d419a833f06861a8cc18817920e2424c846908f20fa418484d820f00aa166411486390b8e161439f41798aee09cc0168293052e0d040bc90a320da41e44028a3082f315dc139802d05260a5c05a868f06820d142c181790f7219742ac863920ea427c8338055045220167c38f4e8f7315dc139802d05260cfc1a282ad192505e643688750f221e3c694905b1462418a0b9cbcf2101018e3dc878680bf05d40b58a55126a05e4261405d82b2058c05a864d06820d147cb82b7005209cc2b9824113321274011801b246615dc016983105260a5c031806500ba017c50589a114a614ac351817314a2)))) (q (q (ReplayFast.packedGroup 6 0x1794a178299222104f618a889b0482135c1168a1f141a282409e817089af135c4c14609812602544c1896709af5ee44b7446d83de090406287172ade51fc4a7809512e6260c4b7851b295105c62bc82170ace6554c9c40918022188c120825109ad004612086df018a0244008860908da009c10a801902e21ee43a1891b125e1c6459189370bf264223a1c1fd04821d0c3c080931c4e1d7c3e89517140a1accc19474389ee1d0c5e289668f7309044c18a1f1292024c0c181ef1c4e2a743ad816d0ee219dc0ca478192c6060c4bf474383fa0904049995b1c4d1b7e048801108da228446988b50306233c27b830b178a22e2048c091002211b412088a11186234c45281f302d608b4a0287ad0f52211c3e08e210dba1b7c29f4091802211b4120809114ea260c4a4822d03de024ca0294971c4d024612080c5002218241378091127628cc4b98719129d024612087811236259c0b58719318a545c5e2948917b61f4c3e584f701221d84403939311ae1d0a3c0c241045a6524a0280932726513c4974011802205c613786088023182423682410022230c46988b92a2e1f4c403940b074a090418891af116a2294a8e88ce802309044a5801114ea0c4450f8983045a4d64a0283a50f5246bc3e095231539004612080c5042a1c64a44808f002225cc5918a5f0bf2430a008c2410e325224a8b87d30ec21d0c01987cb2726201c5e298c50c1a502c909940528360f5c03a801109a2235a008c38f00a60ceca8b87d50e3207f42938241018a0c8c105888d08ca4d743f787e900221fe4ae4817109e61e043dc89f0929709045198311140a259c1169359280a0e943d491af0f82548c51e48d7a816484ca02941b071e57243fe87f70e9a1cc4afd849726b918262368609129a29e45548241062e0c445228a23130e545c11693948c13182446b4853a7e6389a236c46d11ae38344a6860983de29e41208251130e024c71387592726501411684d7144511b670682410646085c0138215003202cc23690c3114a246c4b980c503de14b430497b90a3653244b383fd039a23841d296132816258c404816b0ec61dec0ac87428c1308540138019016611b48618575078e1822236c027003202cc3938241042e00ac0108575042a177436285f90db20f1c2a6887d24da07ac0e6830708da214c52f88bf126e63a450680cd0126544a429c24110a6228446188b5237622e2429c241042a025c883822d142228144a58a1a88db090419188a5123625bc4bf80c508d9182601380190166090419188a5123625bc062860912fe11b6429846c8e531ca4a3749559bf637fc2458df892a70164b75494f812655b24a5c0c703f6025c59183a701d61b84a388758928f1814ba5494381ba00ba4a0c31704e924fe23f94f50d060a4249ec05b005d24e603e983a926b5564b8b948c926707ccc87493189166312496c0a701e924a60fa8065283e518a492c04b2af524862d094ea923f4c84b29451f8a3e008a00dc01b3249247600d98d28d6b006c35a491980365f3a0c0c01b0301245600d93388b53006c2d4491180365702487c01b2925243600d96b68bbf006c2ef490b80366352484c01b30cd241e00d987c9207006cb6a490180365b8247ec01b2aad23de00d953a91e7006c9b448ef80364f32307c01b0c1d23b600d93ac91d3006c9b0489380364e1a42dc01b25fd1d4e00d9300805f006c017457b803615ea051c0a30ea61d5c42e885b0cbe156c4494343808218ec1a145658912552c2b248e589ee52fa23cc4792c95237e27598ce91bb1a3cb93405583e6015219ac44f06692366303997c91ab07e4c7c48d187a65e52466c58b261122ae2bc88aa851715e4145428782f60a1a464c2b32811231638c98aa9183168cc7d464b8c9663ba077c11101dd22f62c19904917707fcc4c48b782926292459c07f29990f0630b83c081b7006c128824101b51de60f9877883330664bf348af865a323a455c68530b922a625697a6914f190cb81428b8d0a0a2a272c50509c9228e22b8ee2913f07c4a87489b84822704116895882eb05d4a86488984e2261a441c0d50f3121ee47082e113151ec6c7287b1140104f601580190279214e10b887b12be4cfc429487b82862382429c97b028a2382427ca490ae6279a41eca0502d624ba3c0c52704820c8c10b87192a2e1f4c3e581cb0f02213a40cc1f32765201612882748f4f181c38a87a727691fb61388a448f9b278c2b98a268f731f2c9c987d3064603140fd88830586072a3d8c2d505ae245a28ec2030a3a1e96391854c8f27635c52081f911f11e06339982c8ae7085cc184565842e4cfc2bc85670aea15bcc18890e880f1c5430294172a8d09062b98241080e099413188b904ce235c2b288c30c0a22940ff8217004e085400c936b31c24174059878111624cfc465849711391e0618c82cf1159101e3c98573048215941338263148a28cc063860512ce07f40718027042a00643d285dd0bca4174c848a2f011e148407587810eb21ffc20347a5818e181438a81fd0c5253b48508869125e201c203c407074a46bc51e84f3146d1e4e2b982410f261c642b295170fa221943d280bf315217fc31547a58e32545cb6b89730fa2219410a956f011e417431347938f26099c0638719042e0854ab68987011e024c861894d0daa0c644ed8fd50f2b) (q (ReplayFast.packedGroup 6 0x90418788b5045a05ac01580cb019203fc04c87390f661e5c3958785013622fc08c8169043e155413f81830572481a0c1c135002222b418a824104a2587a0b4c135002222b418a88a504820c3c45a822d04a20854b0f91c28233085412491ad05723de411440ffa1c644040c78119008203ec79f872b2216017e3c28ca68057004409a88ad0632228418788b502d60c544528465048208b445c81f10646085c10a802b1162017c8ff8fc1057a072a02fc2410646017c15d81ca80bf085415c8fba8057004409a88ad0632228418788b502d60c544528465117207c41208323042e4cfc16388cb028214ac0e54011826a00441208323042e009c10a8019018a00ac4ac805f138a0c2c18b889b1382248c059816b03de024c23291011ece072c0a082bb058e26f202fc05f0e2e1c4c4ed85b90c59017e1968959042e0854a3f87d30f961ddc3df805f12460c6c04981832c26274c0b481cd2d7a62c44eb84f11051017e4ac8241018a0c444e0952313a6346459189c8805704d412080c50022009c00c8315061e0c64059829b01fe246c495822d005651fc3e593930f7e08bca9186e7128a38840b48c85164624da015c319042e00ac00c871300be25420aac22d018a1eb43e9846c81ff04d418a830f0632009c00c80b3053603fc18a824104a209d42dc887a81ff04d418a830f0632009c00c80b3053603fc0ca81550fa50656a3f87130f9a0b5447a415581265c3412040ff812604d418a830f0632009c00c80b30536135c12080c50646085c10a822d02d6544c871910121ee3d9c23285dd0b021ddc3b081cb032a063c44780ff058200d40aa958b1e8a114422d910d1cea4c8c881429b89ae09040628323042e085414d883d125e2814049822d08ca3d9c88090f703960b040a082c713cd135e0fd81ef125d11b611786e128fd1196120822d0f5a1f1c1adc22f0dce388214dc959062a259a09ac13504de0a6c1ad88f905ba245a1adc29b0ae61b7a14dc2df05a20b6c42742798ec203aa125c7192ad9062e358975e826b11941ad8011048215e410b8567004e15d42b78215003204d415b983105920b1c55886f903ae0c1c3e6898d02ea092c55291c70a2e02ca09ac46504f20b4416d89e7026a0c2c3e6413584f20b444af89fd03160a5c1208217042a08b4125846d026a0a74154916484f3062c26b8241042e085447088f104f208b423682a72369092e1ad818b048208b414d93b508da17743d482a704951b7e47c82cf11e1182633f86a689af090412884d704e90a6e10b821505360a9c14e90e50adb46d412391cc8537062c236829b048614fe12391fc8537062c10b829b222511961ad8241042e085416e82d305be23e4470856d054e0a7415491b5229e08b4232853f062e439404989268adb0b7c470818b048211b4116853f05a60b7c478453f842e085416482c70df2604447a44d7861623d214dc18b05360a648ad846521e911b610b8215245a0a648e24465804e0064b9a435b86b6236c16f889c86b715cc45882d11139062e14b85790ace19c42dc82970ace15e433886d5048209442b380190b7a062c98b82750dae009c00c83170166100217bd1a125de45fa161c7150c55062e2de856700320d6c36a86d7238e22442b6413d8d461c8c36b8546804304fc1e5401184820044010818b012204f20c5c7150c0e4e2209ec011027a0bdc01094472d9e062cb6184d109a607f412080c531ee0d8438a85270482181c1918217091218ac98f886910be19cc23295db2726050412b82c3059612144fa418b827a004401082410e2a181c0c594ee8763140ccb842f7848228cc18b830b12e624eca558a10831707f412080c50ec203ac0c58a33062e25cc049893a831707f4062876101d603b438a88470a7e56342938323288e5b3c03a83d7071e0bdc233848b0396062c286883126360ec4ae487a685ef0314303956310be4e4c9da82572b9220449ae413d80420904461813d11720c5c18583151142229445a88ad045a50143d6877700aa231a09ec02104820044048d5170fa2219446c4021848204f4008802104a2188cc49857900560244192831706161c844a4893b123624ac2978175045a25149ac86b10a220e9438596cd09ce11c498e41718a360ff2048c2410122004209ec0210022090445088c311a60c5c188894b116a2294116936f26b21aa435583a528da233a048c6231009008612082510022188cc49802700420384048813d1186234c45a88a502d614bc1208607045a4d64a02871f074a1ea49c987c10f96217c17b94570dba1aa435588b90c52233c19282070bba1444273870b2d9a1b6c23888a6827b0044048846d02e2009c0c38019016607bc12080c5027a135c4b18973130605ac36f809512de146cb66860901da019447046098482181c2bc85670aea15bc3ac87610ffe21a430446df83de090406286070af2159c2ba856f01d651ec3ac876109e21ffc43496cd0c1350d4a31897b0976263226bc721004215bc1c48383064a07bc12080c504a2188cc4986070af2024ca558e27143e28443ac87610a5e1ffc434943528c6285c513867f09761c2c35896e882e309044b394ab140904f60f78241018a182407587590eb64e4c3b887a1276a04f44b3822d140904f60c386230ace15d418a889b027a0f342fe817112c620ac4bb4171842e) (ReplayFast.packedGroup 6 0x130a0bcc1790a5e14cc5de8bc109162efa269c5bd0c21130601b953f27421302268c24907be632a260c0372c5111b6012823e82f30a5c0bc901108da50242608fb905523e12260c2a5054e3e8a236c1790dae4042233c2ad26a9119615c8a30880b4c6c40595e6870f00dc3ce42bb848a17ba134c2b92ddd095614c90f88497167c1c341dd8b0e0a940ee420b85a238ea0f3d7830fdd078e2c282a12c910776a50978e83ab0a8c12a417983aa05e40ee866b0d46092c09c81e71eba05747cd41dd83c6077410583cd0a5e14cc13482bb049618447f28fb105be0d8e7a78587293e5e3a15dc27b03a909a60ee81790a5e5a320f3c26902ca3d220f1c1e71f2a078c805824b04d3057c7ac424b83ba05e4b3642298c22402a0f3c1d502f262220f1c3a12d0907760ea81790a5e14cc0f18445087207740f383a10981079ec448f9a83bb07740f1c1d527ae40120eec4411fbd075627886fd0dea14cc29885350db60754a8d96af004a10c40ee81e3205211047f641e3888608a20eec6f50dfa13c436d81d50a6a57fcb3c853103c607746b441e382f21bd437e84f10db60754b3c85352bfe078c29784f703ba35aa0f1cc4d03bb3f1c7bb82431f5907560ea968f200a597c0f341d58bba05e4105852f0a6214d42fc8ff903aa33746668cdb19be134426986050a7244241858c97063e14d466686050a5e337438a853319b2078c29287030c52523c42f86790f7e322ca6f82f483ab05e410585f90bba14bc29985250a6214d40ea84f703e63c8478b8f2b0e2a1814c709109061639e418f816b03ba1014a7c88470396119c2a041dd8a6214d478b81dd10d2201cb67921316b209a46dd41dd8a6214d478b86050e2a18a20eac20b0bf2177429785310a6a3c647948f2f09a2134c30281d5290e3aba0eac52f03aa14bc1858e7b041635ac2fc8f2f29ca098c6de41d584da2d6a0bccfad0576119418c820b09e207740ea8179037202bc047824b06c614bc18b8def024e2fe21b1c52f08da14bc29981fb09ae031c9e9956d01d61b8438987590ffe10241528e1f1c4a18b41b185b71bfd135e2978535054a384a236cb1f024e2b2a125c2bb08ca0c6410584f103ba07540bc81b9015e14c4279824b163a049c564424b89e60aec18c85310a6a092c70881271839092e27881dd03aa05e40dc808f018e092c27982bb063214c42368127062e2fda236c3171bd9119615d8319041613c40ee81d502f206e4057808f0a5e14d4232846d062e0a946f4446d8e320a947079451163511961528e18857705e47ca427b8d464f6a0f3d01f1f2905e618c827b02f21194b2f81b10a66199423682bb10d61f54a8b831703ce3aaa15dc1790362597c332846d0c66177423285330a6a0c5c0f38f151e4a171c75541e78c66597c0f381d50cda0aecb3c80f50dbd0aee10584f107f2503cc4684d7092a40147f982bb1ff119b610584f10a6214d433698cf002a009409d46df8e0e079c13082748cdb082c27883e5009616f4a6c466583621194332820b09e214c470b83171d5a545c3e888650cda17e4200804b05ba4c5c2db8f2c8cdb14c429a8f17284a3caa332c20b09e216242c6840088cb14bc13d85311e5214d478c965f036205e410584f10dfa1bd418883171cf63abc35584650db617742fc8f2f26de19346de826516b5119636a846c84f7597c0d88179041613c4232843908861104332940f04f63fb2332cf7d205e1b5481682491f691196b2f81b102f23dec2329021089e40a436a902504923eba232d65f041613c4a078fe108b240a413dc6d5080108a622c8fe082f30c640bc81e30a5e1c0c18b8d151a7e0b3c1668d2482f305e429884f30632344c11483171a7908a60bc84f30a620b6c5ca41798a6235a418b8d3b0632343c2978d6b0e320c4469781ff059e348c0f18703059609dc0bc420b88ca14bc13d820b1c120c6411444cf85aa3922236c4cf08da59e47e58fb7048e3e92236cfff049211b2267cf831eca3dec12284cf1ed111b67d384cf1f5d082e297827b08ca3054297827b08ca082c663831705b63a7a105c20b08cb08a413d8531062e0c64236846504f614c416d8c1309e6303a236c27b0a6211b228bd8df1d462fbc16f8de489af3fec267902088db3a742798e9888cb381c2798e04845309ec298822905830b042808c9c858333142798cc0853715c42b185fc84f709ec7fc83cf05363f7a15dc5330a62133c79a429b853609ec7fc83d72b7e3dda13dd65904f50a6e13d901907aa3fe213dc5310a6a4e5cb39827b1fd20f847b6427b87b60f747c142298a5e14c41058cdd198e13e4674420b8a5e14c4a3284e51dfd065625093ea83071444a2f41698e021bcc30d861701fe1a9a09ac49f094e305208cc5f50bf6244207fc66d0cca15ea065c1ab2651026649f814b090100ae30398e0802304d41208011115a0c541878319117222d445088a503e205ac01587c70fa650cc710402b848200ac06480cb002204d4456831911420c3c45a816b114a08b418a88b903e2009c00c80b3112e085c10582150eee207c07f8119013209ec08188b1267e15cc465889d2a86236a08cc011026a22b445283191142026c45f831504820c3c45a822d04a2085c10a91b504ea09242fc922a8133082c0088135115a229418c88a1042a085c44b8027003202cc18a88b903e2))) (q (ReplayFast.packedGroup 6 0x23746a89532949f56ac1104a4daab210cc4e84a4b833e255a1bbc811138906061bb8379030104c62228130948f0294055832910b600bc0f481110595270e21289c2948b018409b4a43a22e090c9184a3b89463b2251bce99318a3bfa519c2c11e163bfc27d8cc68583495c1604a2fa48a090c8f54a2d92165e82515d24d23ee4502514d13704864922513c0372ab528968198f02816b02d42644a2380c25fe2510d1db23d20e3c8324a1f854e52e250ec4c5074513862708522943702b40174a19854e370a50bd23123a209149414a15a0fe09148324a13ac36592a508c5d704750d1619c8344941f18ec8f74a098bae1bd217fc30114120c9c4088a0905fe18a2506c59d0d19282e99f8bb2941308ec11c8569305d28165028c0b17960b5c5f64a079d9a36b47678e892a3a39a2502d60f05aa0b847234a01abd622c4bea8bee916322c4af149ff87420fe24b5c96b1247248c153919893fb07d457249fb8f2e5aaa463c8c722e20e4482549f98096535a4fbd28528d245e24fac2f9051e15c4b65493f895e386211ac23505f2265416542d3927e0b4c16f8dd285a70b4c5d849f3804a08e249ac93507ed27c6844925b071a49524f7c7430ce127b62c586c30f4d27ae1a08b9093d3266c8d449e78b9e1b5448886cf0d4d27962c486cf0d8a1e9a49cc047127104ce0ae813293c705748cb49e18cfe28d24eec7010de61a9a35dc68b120d1ade35b86bb123927662cf966893af176c48c49d5a59a42d41c8928293a71be44e9497f92fe1f1a169c2d3173d0c062eb830093a7176c4ca49d18d7a5d4a183c5fb0bea26520bdc17b03d204341834981803a2602180c301047527363c0931c93975eccc968c269393644c99949c78126320a4e2c1790709270e10081b8934b1b1c4d249c1932a1bd217ec6f905fa0b2a4dfc71b0e7102669b18098937b3ab474c84f51d5d26ee22d8874937321d422f93e2841737bc1058bf8936f2cdc56382d516511a1ea1e86870af526d65e082d91ba1231e8ba88c7239647ea4d9c45f22891b7e36f8bf31d56125c75746df8dbe128c2488eb4920b32d44828ee11dba593476d43218642031cc1e49b183f22afa4d7c6b5303926ae224845f227d26a6087931c934f434486f844721ad269636886f4916322c475c49a3b122463a4d0d0d121ba0f44869499f835e1514104499d9d62309c16a8e529337115422b8451252d26664088382932f46248bf838d20ad265634486850af5060635a818109d9264e11f89918ae20a524c7c5d50de9263654c88d4931303fc15a4987a3564a424c2c68d0de9260e2e7857a930300940a9497f85fe07a229cc5391d2125f636286cf0de922d602c88b492f71fbc018896292f3364c16a8bb092ef080c26549758d5a15ea4b9c09b012e2b724b8c5f1270525be03e97ec92db06b40d081e892d7248c8a9493580fe17649e78935079525a6152958a92cb117c15594b892c7244438149618d921d0a4afd81b120125766cf8ba505c236d24acc797016d255e07980f103d1254e4a98957157604a455a49578246049c56a4953958e2c6c0908ae292a359dc147814911e5253638d894b91261b6a4a2c6b5080924fe3168d81173900ee01d878c92770604275492b80621c0a3d8c7b1149223e416c89e6924f0a9415491fa807700ec3b487552e25248e15282a923dd2486ae68218922f396cad198e691eb3aa416a8e4e91e70644166859d0b7d23c62c2965a91db37ac5df82d51b9d236e3a9848091af173cbe24101807a092408091e491a71c1437b86a691974b3c8c992c322624b3446591e891731924148476591721d94892824324751d961228249220910162ea83ca826303f40c6803b080a1d9409848cf8316061226bc07509ad232e07e8f98918f45d4155829f24dd230e152829922e522fe8c991e9053e498a45cd0e923ba091c8dc417f82fe05ec01748b588fa534a458c2d505c23932456c0cd2715229e1368aec8f6b0ea4ad044d58d5607cc2578f27107e209c0b684d510821dc43df82f52a0a55f440a87b505b25bba452d3df0b9e0fea297c4950a5d228617c93788a971c7c288854a913b161cbc740db81b60982134c29d04d1226e8958432912f160ca01488d85465c4243dc19b03d121d643a887b233e11648bd487b8882110c8c14875b1c646a2427c08703d10f1e1e383c50baa13aa41ec585053e55d443a878f2d6120a66f7830b1bb905e60bc8952902305e4490436582f20d92402c1792ccd1fbe0bc992e8f9b05e493047cb82f24c923e3c179307d1f060bc99028f7305e4c3647b382f263ca3d4c1792dc91e9e0bc94e68f2f05e4c24478182f2593a3a1c1792c491ce60bc96a08e5705e4b7f470b82f24ef2324c1790c911c1e0bc88f2821f05e4087470382f223b234fc1790d3d01860bc80608dfb05e498a46f582f21c2a0f4c17903d11b7e5fc848b17e919e6007812a8cdb24443534665882a5352314c17912a60e0a04fc00f000a027a299c6451fcd14be2578c2a89af4d1c01e95a68453166442641799eb208a40bc86f50e06135c9ed42298e061bd40bc86a70a5e14cc114427b801a4cba0bcc17904f6402a0bcc48902ca14bc29987030c2228d40bc46258c4a171e24584a3180914e6747849717d914d61f894a68a633b7476c8497180514962d6857a89af1a9c29785330b7a) (q (ReplayFast.packedGroup 6 0x38c27aec6c306c93d6603281fd27da23527a5cb6905aa3102577caef156d348669b82d51a41133e2678e9e95e72bcc5cb4d25a4ca0fe2579cd3f05aa3492577caef15e5347e68f8b8a816f16e405b4f2da256130a542cf2d30ae2a143164f49a0aa117c86249b39366436248fc91f06d52826acf8a092d953d16a988e9097cb024c457c8af17c93cb6c4d8e9495033b8460182e11d19021604283c8816f16ec54082710022188c31980b704ce09bc2d785a71e5a44ac2648a9915620cfcbae89d51cf20e14009801d01ba2aa4a6a85c11cea2a74b10904495632a64b958e45156239d2796c6331406430c9328e1d07f6280205bc6330c6216ec540827104de16bc2d38f2d225602dc26492a124fe42c496691e9067e014c2bf95f92e56464c12280472d5a490a796c271150216ec319826704de280c5938a7f140a132c8589219259a47a40328245318a490c5e4959305720be493140b7a256004473c83852e9a004c05b8f2715513b0e5798b0305c22ada6d2cf2d1d8636945fc4ec385be0b6c7614f398d660c6a79acc45012a2bca787cf0f1d3d3cb63168def05c22f026d2c2dd18712fd60f78aca94e307f40f98ab48a7314e453884ad09262fd25e9c2cf17a528965128da50946128460c4a818b7216eca9549d993b215ec48c8a809e571f9400b87cc9e531e0421746258c4a0a9c14e905e8c4b422c14c906c8a6318942984f27870a618c02b83b70f313c869d298629e2f4b3489883e12595356631684a109522f02696caf71aae31246ac8d551a1a34b40f7948480c70ba4031821e9983330404d809715c53306660809316913c5638f86d90a8d11ee23d89a881a7081406943f587ea02e245ac8b508313b9e30982712e9a538a771c37900b53b7674a98c51de13b6e15696709db346fc877824723e508de11b82609d7f1bd439586209d732f1469b4ead8e5615ea755c1b101713aa64ca82cc9cf344ac1bf96f50b460b3272dd3cb3006098272cc2c911820b1a721c61f1c85393e33f83849c9b47a496682452485391e8f491310486490a721c0df04c1387ec31833e9c3b18cc9c14dfb8dea20443464dd380265e226e8c995059114fe87a853f2389226e44d95b293cf08544f34dcf836a5a7a082d7f92d3e041c082895729c5370e08882949b7b012ca8f466186aa02b4026448d891a309232dc6610aaa196a09dc13b0212498a6ddc4a117e51bf607886fc9b5b01fc6cfc25b3081364e3038a9e99b3181cbc54bd782220a4a431c90308210bde97782f708a2595a17bd2ef10c60bda4f4d17d233611048d0499b93d2266a547ca8f19b22f5a6c6c43d08ae4552272c4e519b9360622b92c89ad347c48ab844b23f5283e50791c89aa3181c3028c649a5304a40938b7699b7336c8ec4d19887a446266dd1d5087a474a66cc3dd21f9333639185350a9932760d897d2991f06ac0cf81e899170ca4088950093a71c044e94c2fb1da13124ddc29330361ea2088c10d022126e61dd818490eb26e443a845d1375268e359872a934326844d183d907be45da5c9cb9321510f0e2e883c298575c042b8990a983b17441e44c1ba3a263348764c07b3264642602cc031bf2048465a4ab395665c2a4c7d81b0e8517462e8898e98031014b78873897c7240cbf340a388ba028a5edc4d908612f5e88b83d724e92f3e17097f097970ca434087ee8be317c49324ba5a2624acc1eb92ca973f181c85c49c1865227025cdd31d068122962b485610ae2229253ac4c5267e5a247cb4135826a29d42568efe81ff03fc4ee45f1aa4e17c25c9cb93185e30da5c9c49132512c8e20b8add8e021bec328890295674d2c1b54ab1a4ca0fea557c44125b52aae4818416955326544874aa7806225f21c3c2a7070d18361c795d2872b18341ca4231848608c24afc62f12bd0aee2c082ba925b033c49645658aca0042552c70f2ac9075622f81d483071c7c0c141958e220652551c0452a7d230602c88c08bef13641f18561079200942b184348be717dc2f98271002215ea550c1ef29790cee19d93c8953f140c98c4a9d84924d3a54dc519287d23dec0588f692e30f344b84a99a7324b324f4c44d13d1266e54c899b25cd2a66947929308ba45f24f4c45313d12a5e1b1927e952b05aca8245c7893e171a548c2cb3016216a547d2b522660f4c94049bb888a26ec9464a8d858e0b3410b8994921f602c4874a8b85be3aca543c2dd05b630a2542c2db18152a0e94b92ad071a4322540c781090529fe72c98748417082c53f8bc1059e2f5a53fc2d505b6374253ecdcb059e0b6c5e544cf899e305253dce43180e0b547484a7980361a9a088c11103d129de8ca845f25a529d609a8c0e94e70a34902828e94e32fe424d8eb494df1d4c24144d787b2135a536c1f917dd29ae535904107a2411a535c3df07a642b24dcd3e313724fd443a498b821e1f324b3c4891836300476a96dd19652386470898b05c2259a534d7cb17365fc46a14a67972e35f41708d3e94cb42cc0ae919489ab13dc26a46878d0e1bd2531c0472c21297e15a830f0529297605280ab005d294e24494f514a6297452f8b96900746dc4018b97094e3532530c7432995297e52e849b1ae129765298493095a2e4a4ebc6f913ad296e02483f112dd295ec628d0894ab356cc628d3694a72e2c6a684971a91294615682c691bb) (ReplayFast.packedGroup 6 0x41be2c482650b56257c4b1506d9d2663147774d3b9ad6631469d50699972631464f49938a021de2181c08702220c0c4c950679be24f8471250639232121a503ca071a89417e1c69184a0b7560419f50578072582a82acdff1bc637f44728c768ecb1d9473a838b246908ee11d85692e8d3cf60b99235071a1d9278dc2611c8661aa39bc5830e6d355e132926493230be44c897c48d7355649e7823f0d72139a051c57d0145354e6ab8d5f1a8a357424c8d529d770edc4414d778c0e335a27ec4fd1e7926c627e8ebb1e3635dc0f88946917722ec4d8504b9176412c0fa8b3897eb07b45fa5053848a4432825c8bb13622fe2072c1c701c9411e4b890c2a08b58cc5388cc692b3426484783d9207d0266a7a8098835b02e40d68958846b1b142fa85fb138215ec11a97de9fd30dc44314fb583d606e462f4daba1da44dc15590d4936307f44d848b99f6a22e25f8c6890f712446b6f8b728dd3230c37445e38bc62fc200dc01b12221ee2654cfe90c592abe12583a2951362046774a59995613d46544a138736284a47acdab11e90bde24482f689af092426b40dd81ba534211bc0d7046d097e2e9825e930708544c147ed8fda00424edc01104e2276a489c01104e2244a523c01104e229624f6c01104e22a22444c8890021266e4cd993492a319144a847b58c0a1ed2111c2a30445275e1008a4688f311e4ac049bd8e02275a4c6c6cd13d908d610a8234909b12b44c64603955e26f2300c6010c062132820cd9f06092a5e74e8a96a07b217432d503ba7a21ac41de96929c6b18b468a84af17090a161428995059a23bc32e4dab85c238d24bcc9791b5540e688b90f921d940ce94290f923dd40be94090f923d5248601e8920a05b486cb9992a2a053024c64050258cba0b32810cd9f0de9250e4a18798a03f025457c4e1588a6385223ec47d03d135866b08af8860b0c1437a4d619ac234ec3268d6ca03305840b2905094e307e4538501181263432805c09715a9097e12f97d6a00b097413a4d0581b609d227ccd071a2234346878d1309f234127cacb8505c234226accf951d3d24fe6ac893f17793ffe51892709ff746c451891da9ff3111cb134fed9fda18b27f9c2c717653fbe5938095115d3fb66c182e117393fa663a82e116d93f9e088828c9fcb43648a2844b22713f8620884130de63e9a7efd39d04c12ea63028607175136366c691f5087e456a7b2c1d11ec9186e3cc84130c360e127e0cfc108ba110c8c84fcf95aa140c58f4fcd9286240c3cc4fcba2a6479c22591ee9f8f3f04962844b23293f068cc92c9088a4b4a7ddd1a125ca112c96b4fb9a5964b3c22192c2891f123c3164fb7a26647ac54992449f6b0c9c1464a97952e47a2537d69f29ee29ba10dd5c304353ec60e893269f5f1c7ca2f4c7198ea2db416a8c709f5b3f6c7f78f549f4f07442a6493f927e18b27c2c19d1ba513964c7867085830b047c284e49f4b11bc219494381b2250a44cc1fd11311eceabb81e28c9704443e044dd8c963d941bb84dd0f653e8e8f8844723f506a602e85832a4906760d4819d03d13e662c295c304413db61708de8891f123c2548bbe9d3b4b2c967845924fd2abe7cc84ff09e63a72519c46f1e51147e35891e289f313e428f43358f024f52139c33504e628cc22c8f6c946709cc557929289cb0b042728a3282271bc40894f9ba666184219ad0bb066a4a5c21d92de9f335e6474f4f959d42226474b4f85946613e42828ce882271be438086868113044c0444f838646621a7bec09501d13dee147981b10093dde9908a309edb110c9434f6988b247ba6c1cd831b560b7c5d14f679bfe63146f1446d99ba024c5ad43058bae0c1423687c0935706d491049a7934e26ac87991209ecb07640f283769e4f05e40f4862901b200ba773c0533109387691892412491213e041884e99273f6c87c8fa8985309148b545e78bce1e22603c0172e3d2f1e08487a88bd717ac8a34af598522fcc16e8bbc938b324c0ae8c0692e70e144e2801d030917ae4b98af4805b18cc01644a5a16e111c857402d8b7200b21ddd2c70892465a05bc4a7094a3062016c0b7005a09bc2dd82671c3a49945c3912b1862131c54c40b7805a0f347b2402d84de02dc2dd802d0776145c5008e452256131c2f54ab19a6e0b846af45eba2560a5c2d385af0b761c9c13880110c4618c4993975d13aa0cfc0e781d11f1616046539863059a493c3c48799132a4f7c42b85c1218617aa1ddc0b7005a0fec2d385af0b7609bc3938271002218c41339265170e44ac61884c707f649945c3912b264e073c166899515623c9c19f402d8b7609bc05b872704e200b450080b92256080c2639326805b02dc2dd826f1ece131c895802d03a65322016c271164e53044578bb31dce16ec5028a031ece131c1338631011e169c2d787270022041428d83f7074a02044a2870b0d0e11c41dd830f1caa2f1c0328123005a414a5e3c1ef178e2fac60f946117612f1e5ea8bc702da13eca7095149cab3da4b1b8e5505aa3aca7b4cc2917e60b5c5e84f678e4e645a7b2c2710172383405b4ee78b5e16ec047872729823b9c68d861304e2004428d83f70a8e0edc26389150d0d3d8e48a93529c9f30645d38bef16ee1c4c718c0c5129d372e2618999090d038600f80e1022119f633e8e4e94fb372c53e8bed05a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44f24bfc1d703b625fa23ec47d0de926c653f88af09ee2f5227ec4fd13623544c708a58936326c427e492f949228f4520964d125d448601e82432bdd43162e690c4914f18b44538d1480ab128c9fe8054a23b0ab4164511b9c3a091c4d651198af623bc11b51139302213a886c7253229442e31c96a8a21306cc0824f6d9eda1e24110447f87ca51d2089c11308fd25d62e58974a203164c7b750fda6760aa481e87de912f117c44b4133854a04ca87bc58b2c1943ce2379580a1d3161401b96088f3b0aac3ce50c58b220f942fe501f8b1a207e1ce97e088d70e449354071903e072c038846a9fdb0f941ab4f6d90ae17ba756c27121d1360e343908a986b162c75648e98dea0d94a6788e895171224c298610950f3fb46c182dd05b62ec2297caf50a5e2a1c545452f9eda18b227ac4f50a5e53c461a4fb191de61e27cac0eb32da412a7a5c66312393ab636586c10e863ab2794c05121893ace3168eb3024e2ff268cc5690ac2533c4a54c57962e2b0c16d8b3498ab19ac2634c5388121b6a627c8ef04e93136ab993d90d5a1b6a625c23f047215a42e9832b0e05311e01e95cf2d0d3116a66825f0de931062c282a72b86087a61fc86d2c4d229e61f8d170d1e29a45c2826319ea12bcc7b88a6987f09bc7ca48b583be22d261ed01f1aa92da668c911a96570cc41044ad188f607a24e2c1ef0126505248dc5050a0635aa3e4d3632ab2540a1a5cb2b06951ed625688c48c2b05b4a1343a78366288a1cbc3a7288d047608e8b68868b21140e39444823b047448d839704de1854568834518a631342518c5504c663dc61e461584da047448d8397988a44241cb8c5688131ab4357891c868b10241a286d710f90bc617893b4881331141a282e118ae19ac16d8c3e868b43f41a28ad1023a246c1368c45072f3d2c1cac3290d0216cc2d58702868b16f46268397187a0d146278c47072a312c03280c503ea1c8c248814501da1d743b587f102ce0e64626811d0692117c2248c492da6406c79492c8875313c4a9e439784c63114195811d12360b8416d8f4b18ae30fc340872324961bd481285d712390d161a28c5709764ea4622912b1e950d2e25c837127563ec420b4345a2560b64620411da1e6311c08e8c57068a3154138861315a2312c5b4806503ea4e7c3ae881b05b25e7c620912b189d0d165b4834515a2047462b85ff21e6311ca3188690ec201940fa8929273e031487b4345823a315c8808b68823b10243e48c5321e61c245b4861509762334626811d040a0d1462590c1199a04144b58c3f056a10cc4e24345823a2da43e48c530c2a12ec62781450912102462a90f3188e246c2d9826d188a1c5c7a587b505b6033461f8c3d249623ba08ecb690f92314c30a84bb189e051424490f3188e2b4403281f5023a312c092c0c7273e0ea43ac411d96d22b440fa90f3188e01943e48c530c2a12ec62781450a563134244840918aa17fc48d861f0c2e30f419180c501da1d743ac87610ed61fc49c9873d10d2059c1cc839704ae08bc03b8627123a0474092834b0b8a18dc1a2461596d2102462a87c918a643cc623861515a20194886861f187a56a4885510d95a23154625941922174ea462246158f92314c379954a88131f2462990f3188e17fc13886130c2a2b446258c3d018e2da403281f5273e1d643ff99810812313c1b084bb220b01b40e7932c8f9314dc3e48b68a1e72da48799104a2130b8462251058b7a315a3e4cc530f92313287ecc5721e70b848794b2b86e22caa879c2df2b7630fa24ac4952f851f263e490f318a91f2625190fd15a21f242518c4c8f9314dc13687c8a2030b841368c44a1fb1c542ff98f4a1ef30f430f8c4aa1e743cc2dc8c56a1e70b841378c4496571bcc38084b916551bf60d986fca1df04d4764416982d2105a866d80b059219142bd4ebf8ba23afa810d4cd2041432e140823e9d3f15d401383ca97a7433486e824521952efea1888d894db2f4c5df41ff83fe3a7c0fb8c1483ff07fc5364a798e3604642fa8a78a1d343a46a0421b8b0a086a874c271313a349a871c02b0481437ebd88b9680bf1e4402f50d3a2562802741d0d325d5027601e8e8301390f56941927507aa4a0284bc3db212d434e86997d92521435e9cd92cca1a70f741ed9142a1a316244b195f0a193116c1ed8362821f043cc8650c5806e4d5a4d1c57b13465b2a0a9c47702a53b5676f8e8d1daa19345a04d19b186346489050bfa79e0ffa85dcb8d095a356a849d093178207dc6f750b9815e0412856cf030962303a847c4f71c2d3e8e7d198c0a0ef487485a907723d933368e08ccc95132a246854dd587e637521bcc379211d42a61ba93d09f8f1b3c36285f50d0d168612491e886eb16841ba4fc19f823f1a851d1ef25aa092489b415380b2054a84fc3cf06c5424e0fc81ff17691f2662998c518890e4ea3187c907252a261388de31bea2edc7008df703ee251a27eca89310213f2847c75301a126c628189b09b531a8c6d4508d849248727d1d2651ce909ee13d8a269c2b10e422792c899b738547d18cdaa107160484191e49a33648468c4e159c2a336a845c811070936a692f94ca94d736a48e8495994d62562844d8ed267d42062b88a5ea0fb09c4c5682652d4941ee22e9152a0f30e84a945075a49209148f750718b265f82310c62112f9) (ReplayFast.packedGroup 6 0x182c0e981db1eaa3e4404f8ff507c656da04fc5811f7a0144afc82a523ca1e343aa87850f5e1e4412483d90676027c07e8fd12b6a4002305d6312029178e0ed858d03a63dba0f0c8f50bc6307a0e9c1db03c20e848038705073a12140e944d38b0255720e9c4d30dee076c0e983a1264d17de4b092bd122117be7fe8fb309ae3dfa194c3e30bed0c962c3803f043a1e2442b85ee84ff03ec09541db83b6354204fcfbd00a20ca419282990572541c11285570ab2182c54e827f001e027c490806519ae2f222f7c3df0bdd3bee23798629aa34e446a84d1b98be310a0edc08f03b6346a622c29d2ae9228e23788a292df136481848a397b60094be64445988a228c22e844525b51cde39b805c835b25bc4ab81ac8673417c8284229867208a2614d1971852454a01acf6722a600d48324a1192b205744d048b5a4ca1f1c5089829116a1bd26f9c271051a61147bd810d2dc5095e303825698570fc4b90412f8afa04bcb2845f78bee1f9400a8017185530fe2c0880b187d372e3c2878b0e5a21741b7855911292966ac5800d144d28f628c874e90db05740954427855615f431c844b084e202c436865e825f1e2c42e878d00820aac31c812f22150cf6013911884270cf410941e583ca29624bfc1d912fd174e2e98a3c9b93076c8844cd9842a3ec2235c03908d5185627d861482f70c9c0bd46838af21a0a23dc1cf08f533361028ccc94271634509470783b61c1a521c71f148522d638088b497eb412c45dc537117521ee0f98bf4846f186411b44ef84e213ba059c047016606940ed887a9893408c6e54285842e0a124a8c58b12a129bebe98a6e87770f7c1dd49ef8b2627ba23cc17908f127ee0ed89fa8d0715ac34149e98b3e3c8223dc1df08f504160ed81048c270bdc4f4454f8c261c9c20884172d3207440f280d90a9e1e0460e84712bf930be7bb836a95270ed4441477b8c2629820a0c84b06461dec0a082cc94871ac4c5149ff80964c1a4e6cf1b1a1514962da852492c307b40f781f1157d237e28d871f0bf63834c8c959b09de290c25f84b9074221f441a86b30e56260c46f89ff0f464f74603825b139a258443a97710a5d237e2fd959b0e3e146c1d088350d661cac4c194c9039a0e7c932808b07da549c46f86472041290e28d871f0bf66464acd8a4309761e9c35984829487146c38f85fb1c1a6464acd84ef0daa1b144f2872b0d3a1f2c4c1848305f21944521825b24c9290e81d8431002e301ca6c4483ab1e4f3c2419692930b17ec3d3872b14f113be2778265061e37ca277c265130a17ec3d197a109de173c13697c513ce3fca4c2c5cf318d13be13284ee91af082cbc58bd8906b563c41a44ef9be61acc93285cf2b361b643d186d5042a13bc38d8589130a1f2c34e872b0c42235c52044ef8db2173c93287a309de26164ff98c689df1a342654483802a5362118c5bd04620c941948a00846318ccb0085bd0b12600c9e582312256120c27782631fbe3bec1d191e9248662e4adf8243226113be2418231225618cc2de98c70b9616249e5936d053640342778275062e289405c86d9062a0c2cbd18d2d058228aa277c5bd04da145c2de8a25046244ac31998c705361624241936d116e4c7436c979d09de504cadf92cb13860b02277ca252bbd120e118912b0c6616f4c6385cb0b124db41cf848309de09d4262868d8db23eba277d12b2f6a1312241d12b30064f2c130902503b207440ef86f1058e10cc27798bf185d08c631996010b7a631c2e5858930064f2c9b6829b04620e844c284830d19261638f84b913091a362449601053617745008721062e09b437a80b90d1a11c48228cd92072290c8e891e723be575c36a9032948743e49188a431526356c6248d5d1aaa1404c7e4cd9852e5d946e482d319b23922118c6330b7a16249e585dd1fb64034500831704da02e48228a25216247a490c91312486014412182311ab633646ae500da7525e4c13a4fdb8b7a120e1318a008707120c24085a307053f5e821907f04864192517ca2f22653eb607693b905853e5683a92d49ecf00dc02090509d233d9c38887131d213d9e77887191d293d6e0fe949b1f293c6e58a809318ed324e9d48274988b228c7dd4bd5871a594c99b884894530a6c8138fd70171235e207841511ae199456e801d21e526be2e183d92105234e14c92688f6737d416d8bfe8e1328a48f746838d0626ba1c0ce4307023c6a37fd295218e0e3495542138426580a0a6c14d058d13f619f8a7c89db05ac0c741db9f52076c37b81d309da06cc2a644ed91a63f6c622804729ee60dc09c83cd052e58ac1b141db988a406c27681db11a63f6c22392d9200113b67d48c452036023c4698f5b1fa2234c7ed80450f6657720edcf672b0e3d9c469808f1eb61bfc38481db06560c9489c85dd036241645ea8c5f110613b414b8c9309fa4032649cc9307123eb46e9964aa273311437f86f70db544b60d983f1306d234e622912d281e234a896c1e10dee074c382940f200e4c9c6de93b10c213d9e2dd8dbd005931161598c449aa300b4ac34c459aa21a8c6224d518566401c0f08705008e3114abd81392bee16f424181b32aaa41c482d8530988b0ca41928bb297ab567c0ed832503621cba59bc099086525564aa8f6694b3020c6224a4996b62f1459b4a418822097c2094a3d84b6)) (q (ReplayFast.packedGroup 6 0x370418a82df1b0d26de0bc964a934709bc6d1493d804256da495cc252ad2337248ac605290d1f3613287cc91bf237c5e882cf1779237e16d8f8e8bbf2eac2ef84ad31891f365d585df05b6361c5d585df04820b8416a8dc11b221abe2d586ad8b661a0449546a188e607a22efc26d04ca368a1a9c4b92a95027e14f93be811b16047f540218a361c7c7cf871f0a360d4c2a681cd011a151c2fc858d294a0044bdc910113be0ff400a86a3098e00842ef89150d0e61942ec8b868043027cbee94cf00410d4e28d871f1f3e0234880808d323236a4046991906a61b54bdc866b18aa61945c34353811a1b54361858d294a0044706851b0e3e64643508d5111d20c3c9e783530f4d1a86046851b0e3e3e7c38089df002a3d721a9c35526520ff20a5d3cf07f9023628d871f0a8e503c28d814b1f8202320a5c71f02960f9493683530a36151c21884b90f9a12ec92843538b1a005c350931682971634a5280110a361c7c0c586db2d921abc356851f0f9a005c0a5931709720d4a45ccf390db511167bb84451cbe466230dc9c111711016501824797ca2c9a11acbd3048e09248a64171a34643641249156811b146ca5280110e3e02342fc861a811b1c7c28d8f9f02e208d404694a51c1a5ee42fb858d0022151ca07869d09763dbc98b82b50026005400b830f2b02312c3e085ff2e7e17741f28fe11daa35847eb899d136e0194c708bf282e3146ca52858d00221c7c2df925f0b3e05c47d38aaa82e3163438f980524be62b4a5280111c1a5ee40b88c071346012468241718b1a1c7c3d386b10d666014a5297b902e24f3c2028015004a34120b8c71f0b1a16fc28d97b9294a05c446f854d03a20a1e7d48274846b146c38f854d039e0a1c38f851b0a9a073c2c694a50469186e48a86da850f48841664235802217d4754408da94a0044706851b2f721c7c7bf83e507e617e42a3854d039a073c0e88fb1046a0d541cd88df0d8a0c6c0468287127908d67bf83e50bf2177411a97b9150a1c7c28d854d03a2151c2c697b9294a12ec98b8ed50026186a7d8c2352f721a8453e4f9f8742151a7bfc51b0e3e3dfa11ac58d294a004428d871f07123e7c98b8017046a1b6cb64894b0d661ea4a6481cf2aa508d638f851b0a9a07440e785f92f72529446f8e0d1f3e004413a831b1f5208d217ac16b05e93ea630e82609f3f0e24a5280111c1a146cbdc871f06361acc36d8633130a503c4b58f919bd22ef47c7c2d51b993e1681282749eff1b6c3598e0d2f720c6a7bdc7cd090d3dde2228fbb2332110c8cd4f739636386c6f493d31c1d1dee87d83df2439027e04f877a930b027c4c241ad813e06b245ac09f116937ce04f8df29b87027c6e1447d813e11f2522c09f14893d9e04f91128dfb027c37e43a7813e0e9a568c09f15a1213e04f884e91d3027c4744d83813e360a61ac09f1869044e04f81129ebf027c85c4ebf813e3afa7aec09f20413d5604f8fc69ea7027c8684f2b813e3caa4d1c09f13453c9e04f908a821f027c0874a23813e288a272c09f09c93c8604f906e8607027c1814621813e188278dc09f1fcd37ee04f9040860b027c18244dd813e137219ac09f0669378604f8f849467027c519419d813e0672325c09f0c952f1e04f8bc693b3027c4ec4d51813e3d724b9c09f12e525b604f896c9893027c6244d4b813e3c9a23dc09f08f527be04f89ee9a93027c6fd4bd7813e2f5a60ec09f1839044604f81109353027c4d44c8f813e323a495c09f1255174604f85d08787027c1e1498f813e263a4c5c09f131525f604f897c954f027c5534687813e1a1a1bbc09f06ed292e04f8a4a934b027c4d2498d813e26324f2c09f13c9266604f899892c7027c4b1497b813e25ea4abc09f12ad18a604f862882f3027c0bc4811813e20421b2c09f06c9201604f880488f3027c23c47ef813e1fba3e6c09f0f991f2e04f87ca8f8f027c3e347c1813e1f023d4c09f0f511e9e04f87a68f2f027c3cb4781813e1e023a1c09f0e8530b604f97868e57027c395470b813e1c2a324c09f0c911c0e04f87028d3f027c34f4061813e018237ac09f0de907a604f81e8891b14c424684a709363c8a246c48d185923960b688e49a8f031c7ad49358dee24d269ac2b1261517be22d85ee93774c7404f981b0f01038604f89bb004a0382694c5812bd9311e6238d4e99835b2c85f4c47812632ea2e4d6c90b9244f261ecd471a924bec6a54a6183ea3782520d019285103fe30c80fe935f07e40f68cc692c3024caa341f183e22fba490c6670cde15ea488c1871222303c6948bb8922304840918e0491eb114c22a919890db13bc05c4705a12e4adc1e792d08def549c9328a408c17027c53045ef88b246622f1c38d26910cee2c18bd486570b6c69a40e583de065c3b987750ed61d7c072816681fb18e422580fd1f3d0c9e6608c3d0239076eb538a3083a71e2c42e910a81435f842b19584813f178c9c88fa90c1616040e981db013e1c1401e824923ca1e143c6878926361da43aa88570dee56dc1e6832701420cec152832a867726bc7c7432b83a6076cadb83cd049216042f18fbd031a3d7c7fe85ef00a2057419d8fa1268a047ca398bf2814300f40508c47001e3e3c7a982a510d90c9e1e68327065654bcacb8fc28e0b178c7b9409f8bc63dcc04f86f783a636f40ed409f9f52) (q (ReplayFast.packedGroup 6 0x14b429585bf1f7e16542cf80511fe23eac0f3836e82c300ec294852b0a4e1a3c351900908a2058428484b7104620ca1a5c5290a4e142c41b88590bd90a8e2c98fec83ab3dd40ea8ff718aa3eaa0eac03b03031b5480b406d8b26120403683192fb900661518f7500763f747c981d50032403c0c68181306a3dd4807818d030214b4294852b07660d2c6688ccf0972616a1a5cf75201e063401d85290a560d2cb358cc319c63fdc1f0985b202e6144b4c90c4876706342938b7d1eae057c1d09008830300ec2c9852d0a5214ac29383b306aa0084669894919d233941da818129b50ece29685290a4e32cc65c96d3196d006600c83cd07c60fbc7fb90172e721ff43c783f4803300ec2c98f93262256e4c1a8017003240247ab97512006190c19499272c323fdc7f4985b007614b42938ef50da60f6480b41d5830e3dd401d83e920120fc480781d5074260d20eac3cd03aa20c441d931b0f1e0ecc80b83f5a3ca3eaa1f8c5212b710fa67c98f75007614a429383e9201e3d5cba8900306521b4c7fb9017235e148470683d91e150fa67ab848909e25bec7c984510a4e057c61242a39eea00ec15183d79fba0e7483842a39fe23f7401d940d079a012c294940f20123d5c03a87eb0fd21f9c41b87f92e723fdc1f1900f056607540c389ff1a6a400c7e984392c7d075629485270a15040e31e8103085107263fc9740838311c43658c1c80eb14b4295970e807700ec80e8f75038201d4151900303aa3f7422f81c88547111c2258fdd225a3e4a03ac0751fba07560e0803b1eea0fc4ad740758382407403a90170afa00ec7ba85291f560114151900303aa0d443ec931b18ce3fdc1f5847e83ab0a8c80183cd07a23fdc26c896f2b963f142b8824527b23e4c416878d0fc20f5c0ea83d11fee572c2b883cd2c690f5e1e88ff7079a13649cb8199114640248fc8f56854714a4bad8427187e3e4c15084671fa507560c381b31f26075451e8fd2838301d480b900f03820a8c7ee83db2eda20dc3ef889d1f550a8e80781c100ea405c01d8f75009249741e683e72e363fda0e0d01d00763dd422e8f93014306c4082403ba03a01d480b82a3201e3eac1f0824901423e4c22e818d2ca20aac01d40a1838240243ee8fdd07ae400c1f48ff1073602820e0c3d72006113c0e0883b106e20e43c7885910e64d1cb118bbd052e3f144508fd287d31f747ee852d0a56503c804844f038220c46de872d07125c3c7ab42a3a03a01d480b83d7200612cc8048fab04920fd47ee83df05463e4c08583e91fee5a245ed8fd308de0a847f88d871b6d0fa629683e887eb0f5c801832907ea3fda151c3d7200615f40478529068e0f7c99d845f16ae1f643ef84d92d121ebc42e8fd305462234aba82d9184512ce7d584b31fba114c01f857d07be0d443f1878f011e12246a88ff707ae400c9a382a10dd512ce1eb900306523fdc7d583f58a5a3e843fe878f0eae0f641eb9003007a0924b2893472b8e0fd47c943d787ae3f742598ff70be6403c2d29009087a5d6c40a878f1f5659449a38f93052e50222f9c3e1101d16961f195b8896714b41f48faa87af00fc1eb447f89b23bf21fac297030e27fa1f4c57d049221521ebc3df10e107061f0976c80eb40740e083f500ea3f742c183891eea23447fb847f07d20f5a23fc583071223447fb85cd007e4fbc80198c70b4a1c742f9862f0f010f5e3ee900e80eb0fd41d0807487670f341f297391fed01d61fa81c1203a14a42938f75201201d41e683e507de0d547fb900f2e72113c3fd87e7106e5d6c1eb850920065d847c94075a01207047ba83f5203a11fc7fb80750fea1a541c4852d0a5214ac29384b31042208c98d886f0766154c2ad86568feb115cb3f8f9288ff18cc86243f596aa3f7423f901d0b0635843fa845907e9361e1c68f569ac307047ba4d519eea3f74804858308a61fd223fc47f1fed0f5e294852707ae5cda682c7df031a5f1a5abcf751fee3f742c1845f0fe92d5623f81c1203a16447ba8ff716aa56448074b558a52149c1eb97390ff620dcbf08f9308ba5cda23fc1c1203a3dd45aa847f1fb92d561fa87dd8a52149c45e83dd08b21f723fac3d32e721fd4b3e486d9eea403c1ee8fdc8dd75a247e946e399fa3d5a35ec4bb0e4618220e0c1c10ccb0fb4b2341c1ab7e3fdc7ee901d03821164223845f201e400c0e4d2d91f2507060e08fc500f21fec41b81c907eb1b6480741c98a52149c1e7850683831e8c13385dd011e13bc1fa81c100fe173ca00866507da631a0e0c6eb0a5a07040e486e30a4e2d5c9e08f1e87eb1e8c277808f0bba1bac296852903820724371886d0d7a0fb420a83f516aa4f0478e486d84ce1e8a35ece0d10d90fd6ac786bd09de4f44a3683f499fb14b42958053071a0da2633c3d12e8131562968fa12f061ff213ec2b9053209f2625c06514c2528c0b34c218ef648225f2c5d70f95124e256849318412ef622781e2975709c45ec8c4304152c2eaf4842e934756e401646ed8f9a2c2c5d589a304822ef46d182d51b221a045f28dbf0e2e16ac2d987030bfe18ac376886a97cb16e44d14bbd862a33f44d18bab1b0e0c5c63381210f9a2c2c1858d9502d6271403285bd1b5d071e0e38a6093472ef46e08bab05c2268a5decbbd0f9a09d25decbbd17552f460fa809302d603a40ae818e977b) (ReplayFast.packedGroup 6 0x1b541d98645055e5d1436692f72e2a566414893630f92647417c8017003e3c9c98b815f07ea04fc73a83f087eb0fa41f8c11d2fc6461c61e43e992ae39d20afc3d10cd21b5c36186d50c8a0abc1488017262e5664366801f07664d8cb8a991d1e4e0be497b974505ee359c0af98690a62255c3b2415f8dae1b0c36a83d107660abc9b186452e2a6474acc86690522005c98b92f705ee359c366801f1e4e0be4081813f0eca05cc5a08cb51806024c0af8bd287af0c2c5d943d18b160a3a1e2d23f09850ece32282af29e50a3e32282af0ce1058609f82af0dae191410b859302c20a4c147993b002e0094338931107660ff21dfcb8116e60b745b641618c8a0abc1df801702c2164c33885b7262d058632282af077e042400b82f90b2604fc36686c30716085c1e2867111d24c4401090c32fc605848c943c58c8a0c2c2c98217189d0efe32282af0522164c36686c3042e0efc30787390c150efe322830b0b26085c62786d70c8a0abc14885930d9a1b0c10b87391a32270219ec3bf07f904fe15786cd0d860e2c32283c50616301c14883d104ea2fc409f8593067a611a09fc2af07160f1460392f10616191414883d105f209d472196750172023cba286d70d9a1b0c1fb808107c226646d48547067e2cdc04c813f18020f5a1f0c2af0c8a0f662de94ca87a30e2c1e28c070d860f421ebd129120a255483481290c250f4632282af05220be410b858b0e16274cb84802c878b1914157838b180e0a4a1d9c6cd0d861ce44868c0087574b1c8f69197250604cc85a438b8632040c2c5951086df096411c436989123e6a07bc0f700590d9e981958c833f03147ad41038daa19a43318103069e0c441a58701033e1a8c36b86c3062e1c6c706872b0e1616f44a080bd235e0d9c83889c286cf221c1ff8a07026a39d401d40bdaff602f20d5ce750dbe06ac1b341038e361b0c335810286cf082c476893111bd06ae36f820b05b6237c2458a6c833f1b0c33186690cd61c6c0cf834f0205067e361866b0e36040c18b86630cd2067c0a0c0110281067e380819f035606c435186d706220c5c33186690cd6383405580a5015e03c452587e517ae16f45488369121a1d4c70f836686d309c453e833f0dd211e41ba89cf25fa0bdcaef43678cd624343a98a890a6222fa1a7c251048223ba0bbc01502ed0d2e12d98288283183c13a400380060502038c00300e10ac60018f828547000c98f41e7800621420eac0032a11072e001877c8393000c3bf41c18006072a0d2c0030e79060636686c30de905862de880282071a7c30540f78b7656da059c71b18a501ee31998ad318d00ee6a290bb14a90066b0085892be225d43e5400d929e0714c5840058b161d0c2bd40038032000c00690791fb9000e0029009068e000c1cf803b0b16167c351802d0b7d01d607b8968801b4024002cfab1eae001403a84550722057c00640759fba001400c803b0a56149cae285930092403c228807507123d5c0af84b510421f94adf92e926360f3480b97411fed00167c9800500060f5c01d400380063fc2002c0051f260064023807b01660694a7b407b803200ec32193d500f200440858047000601ec01780571fe102ce00c803b0c864f5403c810303ae01f40594103803200ec32193d5008e122456881b114dd01e6085804729ee32740cd81a514ba23f40a781e8800b3d5c0b281611f5601140029002801b14ac29387db154500162958527087612d4294852b1042209440587df084215541a74003807606040818079001a001401d8fdd2012400c7ab857f0006190c67e8ff70e5a1f6442492e307b63e4c7b5900e820701e40068d871fc60e3c7a840038a5a14ac2bf83d118ce000c98d83690fb25da203cc03b0b163d5c081807900760014801800d1fba0d8400c85290a4e00e41c68cfd0e5a1f6435186d5202e15fca40834d1fee0f6c040900f0d821b2c26c87a71dd2153c1e24103801a3f747ab8039071a33f43f4872d0ff21f640814079871200ec00290030c8600347ee80191eae00e467e87e90e5a1fe43ec810300f2405c2bf9481069a3fdc1ed8081201e13640e095fc80f300ec36486bf0e56591c4c18ff700f23f12081c0190a5a14a41e6834d0aa615fc1d5901707da3fda006c00d00eb00ec2c98f6f003100361c48019009200ec2c98f5700ea56fc98892e90fd2405c1e681c91fed001600c8005009200ec4ef800d1eae0e243fb873100e900160028fdc801b00ec00c95c5201e164c29695bf25d2405cb408ff6800b14b4294852b020610ec1c581d508461084002800c83ab14b4295880d0fce1cc43ef836706d21544b59410383ce110422482a303aa040a151cf93003200ec7e9900f0562607a0f3c1e70fb21cb437141e7807614a429581d52e5a040c2118421000a155431b834f071a40247a38f4d056253ca0eac80d0e621b8a006c00d0aaa28fc1b4401983aa00620b0c3911ead006601d8181201e00640b08f930076079c22684412012400c32182b329e5079e00c8347201e21b40b08f931eea00ec2948527110a1f7c41b8509030e62220b0cf75003200fc294852702c2405c1ef81d5201e116c68295f283ab1b5c01d41618daa00ea00cc03b1fba164c00c83891eea07541ab803b0546164c83883cd07c63e4c80790171eae06340b081e70c460d2c1248faa83cf)))) (q (q (ReplayFast.packedGroup 6 0x12240a887cb04162f642ff8c42833f02c401481030e360c5c22886a706ee1a04adb84fc82ef0c64706831717ea00a4081871b02ee1144353868104162f64313886910d6211c3ea979b28aa14e20bbc3191c1a0c5c5fa8029091205441058bd928425e6a0b8c8650c4d054670683c48163383401480b1020617ec0a88011062e16f438d81190d4e17742fc8bf5091216ac18c87030bfe3cb446b4151816217d401481512d8a3c820a8c0b10bf2177401483171c1a085c3c998310632082c5ec82410c0e085cc1885bd21c629f445488f88163148401481030e36062c05480af2d8a02c474f83fc816300a42908103016502a600880b28053119c014852102a202c405480af0022216c0b88177244201bc1634177816202a4487417180220c1c487415188ce00a40a88171060e085c00897a1058d05c6014831902a2148491087010de227bc200415188ce00a418c852102a20b340e7817682a3119c0a897a1059905462338029062e0c6400283110a42383413a912b059a05c448782c92de610dc025806f0a5e13141394029862e38340a88bf506220c646d28517314229a404b802904ce2a1c713875f0fa2545cbab809717ea389c3ac9393018a067c3a086e128a6399a014c317063238340a885171b4a0c442338275225605c423f802882e34bf48d79379279e0b2416387010cb900a6706831706323694c628467225600a436c84c50c064b2a014ce0d062e054418c8da5318a119c188851714d2628404b802902e20c64188831702a2119c16482cd03be073c5eb856326f238346d298c50a2e29a4c508097005244ac29784c50c0606e413995ad228106e60db81b51fc905c618b831914d20c442338e0d244226ac0db817080530c5c13a912b1c1a2fd41c582c9058e1c040ef826104564f3c8d7847f318a5d8c2f2979b005209320a8c3170632145c0a886d50dae01bc0dc415186320c5c1328a870a5e38346d2851709fe29a4233831102a214640db86d9036a2a2c9f08171134a0d2c73a912b098905c6545852f1b4a1a2c2628171124e3acc6eb8deb037a37b20a8c31104e20c5c706815124421a2c2ee84ef0c22131492693e1045a2e7c7324151862209941008e0d30165a2c23c817704720b340a88611098a28aa240c6c10d961bd20dcc467062e053499f8265150e29a47068da504020b2416395010de2075c24084c50371120618b8e0d14ba1e4c2b288fb1226276c16d87ec837338340dc8a9b2a423a0c23fd8eb09ea2f1223cca4b02922972233c31706322eca22ac9792c5a363a228c71b020618221adc16b045a0d6a092c14503ea0194092444f88a2113c5bb831505be31e2228c44f19420b845bb444f889e14dc5bb89af08a21154227800519921c54136826315be318cac693e502391156228844f318a3282228ce61089f00146658cc708a233242278ca116ee24dc16d82d518f21abc6444451998e332c6648adf08a216f4658445196ee01942278ca105aa32243408ca1126e16ac2d994732b521c0c65f861f18c5113e5bb820704da098c56f811d18c60c2c0628c9502ea08b466293b50a961eb425f876114c232c2224c43322564d8a21dc12302522eda21cc123024e31da21acb8f01262de2214cbe51239109e6fe905502da31da211c9a9068109ee9d191cf12b22684508892304f5108623984c287ab310cc628ea087072694059432b9a160cac5c540f7a0860e3c89140b7882e077c242400581ee16bc2dd83d50b7209c400880052a5630c405b8727264e151c0e781d10a1e00b4318931707c6276400980170f3215c421a8382816f31ac05b90ac800b001401685bb0a6a18d4318826f01ee16bc2d383d50c6616e41388011262e005421085c10af664f43248e751ba2280a210c623259a47a454e9130800b18d4318826f005a099c07b85af0b4e16ec1ea86330b7209c4008862306ae3dbc98b83fd000a005493289451cea1c2c5018995259a42c48f485c12c410fd62c28a2687e316042f388f081ef0f3407b43d587aa00b21f4c3db23d50f8601b8e4a800b18cc2d3827100220ff41db80051ec50f562dc85bb13460f4601084ca878701043ce43b38e0a0f5217bc3df2c810abe86984c883971a8c46698ad186905862c18f8c82bf0d2c3d4802506de044209fc771039501be1f083b302be191436b82af0d861b541e886cd0e7219a410b860f11de04fc999806f05ee058498b9869002e14c424697ab093e0f0c2ef42f78dae1b0c1e882af0206057c09c86cd0e720ecc3228669042e183c477813f266601bc17b86ed07860c2c4a843c384ea61a436f848d01222e4a09fc11526f22cdc854843480df191436186d50d9a1b5c15783b307a219a40af873907ea04fc1e18103027261a407183e9023a5f8c8d09157234645b486c9897123601ba1f4c6450d861b5436686d7055e0ecc1e8866902be1ce41fa813f078661a410b890302065d147b78139023a5f8c8d09157234645b48be891b312a17144ab934302a25bd419f43c3842e1ce448186812e8a39d41f48f6f01e2073c0a8890b17ae204c52683c32bbd04fe1e886690d9a1b0c0af873907ea1b541d9813f1cea0ecc36a81610dae04fc74183d10cd21b34361815f0e720fd408182af07e10fd632282f90a66009466c43f1afc604e48ab91a322da625c694415f87a219a408186d70d86) (ReplayFast.packedGroup 6 0x1b062fd8f548d1723d44d94303839a0c0a2efc281058d1486949967b23f50d4e22885df21e907c68088b1682e305c42944195812e2c0c04d8ae882e3025c04d8aec826b04e48ca4023af4a4e3440c401b832a2ffc36f8bef181e006c60a81350d81006e607801b1c1a113c01184fb1826290c2ee8005182e1b7c5f7844f28ae05c43e84023971a1b7c5f78005182e383422794570fa6008c561809326f5008e706844f004605b40c18c1280471b7c5f78005182e383422794570fa61ddc0f8871f181e4eec5dc80230912552a011c0310dbe2fbc0118faf3012306416b8bcd0d162692011c03118221b7c5f78005182e383422794570fa61fcc3e7881b0e3e303c0ca954b0306131c60980230c2a2f343548738832b001460b86df17de0654706871f089e515c3e987770fe614841028353030615346088c13181e13c444f888b17720c3c5f04521971a1b7c5f78005182e0654706844f28ae1f4c0f8801b0e2e2b0c05c8c0f01261ddc4a7937b226e071422e818e832b30542de8c19000a305c36f8bef02a2113ca2b87d3108e0654607401b8dbe2fbc00d866b181e148460a8a250d81148629085cb8dae3eba290c01b0cd638342278005182e1b7c5f78717171a19bc3338ac30b96253c7278521017e0d3c3cc82610dc30c3c9e7401b8dbe2fbc0028c1717721b84706844f28ae1f4c3bb81f111fe303ca878c130dae01bc18d93d113a249942ec801b0a2d1b8636f8bef182a545c3e988470dc216f45ff813511891b8628b86df800a305c1368ac3062e113c5c68263174e52ac1858be08da70a748cc46c78b4a1d62360c15127f2113a35cc4bf1e291ade029955e8d3f0e84520467389723c522e5c44f01262b0c59a82e116a11576002859106ae1644a0986731e2a172c0088591218a0a6c2ee869f1fd2290460b8ac3171a303460a855d0c0a031c38a831729da113a34fc5cb0ce616f478a86d91e0a4b2c058844f241e6342339c5912b79172e339967f2b62109424485910bfa172c8629803110609b42ee86d91f5e3ed42ae8d5905aa0b84c628e49137e3c42339c591218a600c441826d0bba59fcbc98a410abb305c6068bef0aba3052334c07f308d0d761ae94cc8cbb009403f80da8caf16142c092d48c7b0aa415391588c6b3ffc9044613aec62f3c5e182dd1875183e1c4905a87632c9c22a8a01122e22bc1d88a7e8c172e0416d8cae8c0708240f445f3a8de04e22f6ce5d17be0b5471545e78abe15a46e845df853a439200dc71b0d8619a400d45c18d0216cc381402980520bf618a813885971be417e82cb055a2f1a2dfc9872356460422b92988b775bf46e9893a807f00fc9869064807f00dc01e9042806700fc7c590610066439a2dbc71b02321bd22d7c3f90db20fea2d3c103027116969c987bf06b5164e2e686330bf915f603f96b51ebe298a2b2cecd290a3b2a2aac39f1df5154e26695c88aa31a941bb869d1411149e7f788b0876f0edc43141d383a623c2235c46b23f1001e0b2869505720b9c3db87bd0f5e1d2c003926a80af56142b585272b06015c6f042f784920bda1e8c6a307420f44adb446b8fc61d34235454f8b3e149a2a5c59f06f114e60e487ab045d14ce2ba85670bf914b656e8942812f025404b811c8a5716241bc41ab83563012294c44f201604720abc1c302ae5afa1f6c3ed26d9149e1cf97468a432fbc60b8ac327a63032021c04300825ca2285c5690ac20de20c4c7192939039e0dd81c3038a0194073818902cd142667a8d1515da63dc68b44fd97322adc5c198f7172d13e63e5872b06f113d65e28bad177e30da274ccf91a0508d611a8bd322b2090c8b744e398763bcc0328b6687930f2426f84e30d724d3225bd2f511e112d64278dfa896743147178410814b029442d8c8e89170e6cadb447f855a5c8a233c8af08aa245c6c98a7e88a30a9c469443b83a20f1620f827486f300142df435f94fe245ca2181e081a3641c1e29529074216341af95ad015e029c974839d00923d7c07980f11c7209b415a8217022200bc1bc890901a2184421981d7259613a422289b12d2110e670a92c5087a4b4a21bc9d305910f160248c2b078a0c64907831526520e2cb6480da878b30aca9483a1004a301cb5583130b7a0ad445b8115088a39521c5c00504e90dde35b87ca84f7301c99480da84cf39e4484424d8f221ebc7bc9506837b07f47d641b9a1aa45e41ef91968293001487b40cb85f25b2c03f89f50ae20dbc149974517ae005c0a48957019500fe01f8039008a40da0d7c9232df241220d5c43908762dd20d1c39f21ed067e6b28b8f05c234e20bbd2c3259e112c8c94151800a02c2011cc130046304205ec1452f5102c605885bd005102c60a8802901621a04b458573032211e4bd040b182a209940bb80290b560c64188820101c602c4081871b062e38341058bd914fa37cc0d184f1036e1b1c0da819f178a56dcb6c80bd134a1f2c33f81ab118e14e428c84f883471c6c059922104821e4c353860709122eaa0cfc3171c1a0c6410580b10052040c0c384f1036e06d45e295b704f638ca0bbc319062202c4014871b062e38342ee936d318e46bc5e587ef04162f6453e86730e2a189c434886b108e1f5446a951717462fdc5e48bb517ba181ca7d41519c1a0c5c5fa802902060c640bb85dd01521b1c0d181af033e)) (q (ReplayFast.packedGroup 6 0x1d5c797815119be1abc5ae81ef0dda1df406285bd1dbe12b462581432256394a3becc271e4a05140a88cdf0d5e2d74092809303de1bb4158816b061639f23b2cc2702a20c54bd94757984e1d5c799831505c23ac23abcf331c360b7c613473d8d5e1cf475846c78d5e2d741898cdf024a0c2444786c71cf90d160fe88d5068a2132357cc2713da09b475882db133a0b84357474386e21d061da94da8d5f3ccc3578e1a8e7b0cb44ce8c2705c20b6c7998e1b04ea27b492583950e6316cc1a74727913621d2342cc8118fa13cc63f467d86e20362330c8f5326918be04994ba8c0721ec53889fc8a9716341ce854a8a7f0b8400d44978a7e3a6424b826f1e01125e3018f03092e16f476446038a7e3a641368b490036355416f8e0504c60c243768e7329560c5c227453f892e3b2400d82e10b7a3c0a24bc01b0a7e3a643018b4900ca00147808717092e113c9f48d54892f383424b4603800a3c043e686070a7e3a6424b8e0d19ae113a29fc53f04da2d2229fc01b04c61bb406280051e0229843ac9393276a3554116830b1ce5125e0028f011dfe1c5400d88d5108a1d7c24b853f1692298406286e48a7f09b424bc38921de28da231c4bb2f811066041808b083110c6a93838a880f29fc2028917164e101c0f043ed8f32592c19f8ed31da22cfc7448ec70e1e5b5ca3f433580362e5c6c98b8285f726f44e98a0c80331624c0180188583443c2319266837b031c30281bc8507515c3e888650bca189a08bc283022d09ce302871529fd08a623797592b0505fe96a817b8a7e092482941198db209cc27786d502320b04185817b084a584c0bf83a1073a16f459b84450a5d05fe16084ef02f61094b09830b0d9e1b1439586d504e6046436c85890c2a0bec2e697f282f70b0436c827107da4f4436a95bf06220c2c13981190d8a1b3c27780f301e205ec17d8f070862262c3a7862f0e5e08a4330817e85f721d42de852e858309cc13680b1063509ce2de86d504e22a9c37882c10db23ebc18a803106320bec3018f3f092e19f49b697050d82131419a82731ca919f637886d90632180c79f83150c2a0e8402594f70872395230ac389151e0fe411846038062099436c8faf062a0e2413882170c9214942fa846704610bee553830f06321bc4160803101e603c4082864b05690b0636a912b0d8a0c64553868505820c1c10b97d305690b0636c8faf04e24db426297a30c220b049654119816204e200fc2fb003e0c5c18886330b61007e38d86c51022007c1c2801329ae1c6c3628811003e0e149b88f6500221b6417d85890c6604644cd8a790cda279c05c86150789007e35e801e82330e143e5840b0c5e59d41fc401f80221c6c362881105f6007ca3a94d70b220f9453c85b70026005c20a84c32b062b741c5830b22560a3200fc01105f6180c08c867d0cf6004c00f802d26da16247e6460380221c6c362881105f61a9c4be974709861624207846f15ba2cac0f4912b30890bee73c94230e521c6c3938a130aaa1a742c4854f30c6167cb2586330fde18842bd86bd3086224c12886512bee1b64539887506160c4417d87cd0c051ca62cf852a8e4f1c6c30498628e3b167429545af803636841708db88a5309b45d9451d84e2119c5004497afa60c643ca41f1829e5e844968a1a827f0424a904125824a16f409f412585aa061c0928451160207c405c8b991ada048c6ae8d4f0692019481f938f206911465cc84511a820b6c68b84511d5a04fc44486ae88a30c5416a8b991ada048c0c38125027209b458080b903e2435209fcb99027e35fa16ac151023904fe17082df027e3502092c451024a0c2c699412588a2049409fc3151a2d049624b811d02d60c7c22882d51ae62e640928d7b03f205141368263160234046b680c50a0204fc9dd44b383f214f49c68a94892f0c5c228c151024a35ec08e84510a0235b2228cd4105aa35cc5cc849727c104960928d4f17326554bdc85af1afd049616a8d731732051424d8451023a5294bdc8b011a8204946b196d31af235b40b6812309f661c45504451973214746bf82e10e52350216acb9902a204742288d170a5212cc68b871d1af635b490582d51a665eec693471d9a2e19ac35e45af85c23502294cd7f08a2345c17084b3862a3502228c2d12256349a0f8c097012635720b8c52902e207c2208c4512e750a2e198827481bb0f3405c8a8e81b3104430b86d91fc2104c0ef81d12a4e00a4008827506160c5c18a98c70bf616bc4fd8c07074616f42448ea9051a2af4169976731ee3f544da862c805300442c890c5082a104c20884b310c6036438086f306aa0fbc00880dd005e10b47f0828b00520e8435340298c22131413a8029062a2af416997670e1747a4491862d114e63c44da46e584c61bb230acb91064e1cca05ec6150dca02f22b6c9010f95120e2de8dbc887310e47dc43058c3e0c120a5c48302950d4e05f81c526fe0982126c45106a614fc14e856c81f703ec15c824c8d075a2c47b45a7af7222e2221c5a7299d0f0e22183c2817b124405e412589360492114c14f1dc5083e10782288cbb005432e45e78ade179a1b7c08306dd068e2cf81a2816309c405843e1808a0f82317c62f319118c60e6897e8ba718c42e9430383b20c0a323c5630d0511ee323847a8dd7263c2bd46e382ee232a36fc45f21f9) (q (ReplayFast.packedGroup 6 0xa5c0d1c26314d104f60818d75000a01e42c5813d09fa290496690b1226247a4921921929624c3c028961d00e64b0c3c28213051e498a09ec26d2f42280c14782c68207001409e8079020619ac09c8a40827b16ac34c858b027a14dc0d1826d04ca0b0c0818c5f071e23e45b98bf306be14040e5438f871e02445b5438f978a140404887cc85872fec161810316fd0b0e5e285010d5d095624f8188834719ac08180111e9604f41d785ab0b7a1a642c58a710022068c381835f088617fc0e582c3188613c44348ac112ce201c0de82552d9e0e3c5db43af802204f42de8079181205443358f4b088606244e5849f23250d7e4868702827b19ac09e8bc104ab040c03781390dd107562e3848c824f3bdc09181271901072e5d483ae8387290400d41a38cc60d3c38141498b02293a03cc1cb000a068c0e180790b16052400882550c8a0e241e886d5079a075212ac3b70a49072e0e5831503960014351858b0e42098c27241cb83960d7c27681c307120f4400281a30daa01e41e686a30b1629a450b90c3036209520e5c6a300f21b541af81cb07a2533c36b840107ee02041e5955906350d7e276835f038616b40028149002201e4490843b29910d7e0e58005034605243518bf5091213147cb835e89db1b5c0e583d1000a068c36a8079126a1002236c0051319119e302946287d3031c0f8c605271251aa021c04322a1072e32186a3299600140a4801100f2072c83c81f1324e604c292898c83e30c6460341cb8c861b540028149002201e40f89437324e11c400b932307f610040e586cb0ba214920f8c6d5000a01e4351851508020e844c6414980f252940a4827103461a8c2c58671299e13142bc8643085a418c0e781f0829309c40d180790d46122436a814907420fa4200826d07f6609401894a52fce317c53a835e87d309c40d180790d4609b40578271091200c4a5297e718be1314895835e82931a8c0a4859b0ade142c61a8faf099501e603c81c38292166c2ce818083331d143a387910f0e18d47a78ffa80f31b5c03c83a103861b5444881510171043e0cc939680f3172c08c81c3073e0e84351826d00f222449c18a750be22e1a03cc5ad04da04640e1839f07421a8c2c580792fce0354c4581990e02185c866810f2a4e09c43d884670c822f8a087c0f3021e37241d582711406179448b40798dae162c35183a10386046413685ad08da0ecc3eb9385272e15d403c83e9250213b4262912b1ca913b628284ff01622df21f4c11908b60fa48ca83db232d116e97c90b487d30464071838900021d343a387e30f0e116c2bf96b107d1116e1c492d108b62a8c8f6446d8dae0ecc3eb9385272e15d403c8a6505060f6c14cc9e321690a0e848815d22f101e6262804700f216ea0e1c1c30d461b541cf83a10712162c1418f8903ab100c17a81d5254a47b4559921c83ab15fc0ea90f931960a6412286f724510bd602f928285071a8c36a839f07420e242c5825524e24a0c84891d11dce45e212ac25523da41948a9857f192205742894255a1f20a3c37441c38d461b541d083890b160a3c0e1928324ce09548f641d5a0ca476c8d891c91092166415c96ed0fb1070e351858b051e0e7c1d081c300bf42448e8920924a600dc15c829900be18d20e1c02d051e0e2436b848902a2006c22781c303da04e428b86e910fa382c70194431c11070e14b82b321f26002076c45f067102a60a88cdd0312039c0768e7b0152070c70c8eaf28ae1f4c3bb816b16b607ec0c781211849070e2368d6a8153039c757818901da39ec5ad8cdd02d61c5c008866b0386125c6b5846d31624f4c2788f19015255ac2ee85b70f3e187c37640a98d8a02a20e1c2831ad503b618780e71d5e309416d8e1881cf0c54001c1c3062e0cb45f9860309da000c07381890dca0cb45f9860701da21a416140ed818a211c3b0958d02ca03b2073c18904c61bb40ea93b51ad608b407341d599ba0cb45f982630dda03141918f23028a1eb40e0816b01cf0c2c73d400383860cb45f980031c320b448958e50800713b40e1832d17e60c5c301830b0312000c08e80e70b7a32d2073c715065a2fccbbf93e50dc9000e0c4867f065a2fcc39281d5139262cc99f8489097a39e413b958d108620fc422876b0f7e1d7c073816b05ea1aa437a861f0dda031400140e79bb639ac090806501ce271469741d5865a2fcc39e81890e2a0cb45f981d50eae348c049949d0b7a39023abc32d05a22fca0eac71502d60c7c6e681431a1e024ca55949d03aa1bb46fc80c72a82383a39ecddb05a238b2276c1c3062a1c9427686810d8e01bc16446c78d0216f479686a689db2c6c1968bf305a22ca20e1d7b9092e383418a8139031202e419381c312a62be42f297b521b9070e1968bf31c1a0c54bdc849706160c9c0e181ed017204e413186ed018a03ac3ad87710f4213b42f29499049e376c14c8923054a01bc86744ed83da5c742768d2e83872b8c08e8c9703ea526437241898e7a309c0e181890eae1abc5ae82630dda0314363806531fe3b7a0e1c12502a2337c70d81890eae1abc5ae809303de309c4e5877d1d62098c37685bd018a3b7c032888f0eba1d6c3b58771032e063c27881c32d9a12240b341898eca3ac4797875702a2337c3578b5d024a024c61381890b7a3b7a3bec2db184d1d961318c270eca) (ReplayFast.packedGroup 6 0x64e8e8824500e6046c94291e50f1a1d542ee91790dae474401e808f2502224499e411b8326494c08d917923a200f41228581054e08843c488572c465dd494042238d221a4c1514193a3a200f41228581054208843c287af032649f4134920883274744150811b22f200f4122858104421e2442b9623250206d4111878d0eaa0bb413b808f0bba0b3c0c981eb03de44841e6938309b2148c368932711460bd2167c03d048a0a84433863b0b8a1dd4432858104421e2c42e814929061962111d1d1048a047208dd1d1011e09142c085dd055620b43c287890f5e4c6c42b962325020b3c19a82230236048c19e92532d720b641a14223a3a2160412285c5007a01cc19a882d0f12215cb1192810f0a4c6c04785dd0446494c19ed6890e9e49d49c1855284474744416878511c6088c9044335a3a220b43c5885d055658bc93e42f1850621da167d1d1048a171403982ab10ce09442c0875101c64744416878910ae160408e85e90c462502147d6891121092e8328249216908ee04790c2842708ec3e341cb8f463492098d0b72b72503c1f7813120a211748594131ab72503c0d7906503960fbc1f28213049641448598131215d092e855904f0786429a109d5b907e6503c83281cb07de0f34859905125da06bc2c2821f0f1a20e40c69589210a1d3c266850c83cf156432c41cbab720fcc82141c3856a0c24ad9413db26a1984942845722f1040e1a080e6816f0e7c37b40878bb2107a041cc7101062dcc1678b6e81070b6c1688c8680ff32a41df82df0c1501b6303891e804f01b41368011049601b439080792752162c081800504c616b4013808303961bac03f8610810715c418a8670804f009c2b8806d04960c541ec4027849616b4036826300221b5439080792752009c2c58103000a194c29286eb047a190c31f980f1c9a079a036c103000a2634041815100f201b4bc98005020616b404387b11766245c72a88af14fe248401896e71d760782043c06d0106054403c97930b16040c8958611051e1b5ca8082c72c32075c51697a132462ab4047867727c224ba041c6d700f201b4bc9810304ca054428e912b0c221b5404190d7092e145c227801b1e1e0accb6e40838daa040c036826500f25e4c0a8851d225604f4308940d2b5e1a7c7d1801a80db021c36a806d00f2092c1d183610b5a64642c58103010602da036c1030a9601e404399190daa0044013858b000a070c12585ad06aa02dc308912b0ea601b420340b78712004405b92cd216247a490c829709a60acc52041c38206152c21840878dae021a05bc3d9299e191410940878daa040c03c8087016e435c28b82b3038502dea068103010e1b5405b81510a1601e405c869f1e2e006a043c0b702a2040c285838900f25e4400280870a961844230912b115e28041d88a7f0a0609448164087816e040c28580792f220e8c1b080838c220044081800500f244ac04180868397040c03c858b0a4a190c0898610816f00442c58103000a0a3c4c685ad0425020e002810300f2162c03f83a30a16601448c80b680ff167c1b88378804f092c36a81cb0106005403c83a324ba0ee401380050206162c0a899190dae0a3c36686c30e56084c03f833c84273744109407f804e01fc04080a7086e101a0e5c10303960c54a6741cb804a0054041807904960e8c92e81cb324e09b4013858b02260cd2125c10308d9072e35898208107040c2c5859f0396009c1e0857b0c8a3744041821392422eca0e5c083020600141b0801d00f2092c89581cb04ca5e4c0f0891708aa22b453f41cb8206001400e824b2256020c1b08079010f078459389170c0a031cb67938b10121ffc53f876310be119c315870d0e2e151cb2a8bfd0bee146c29380ea8107040c002801d00f2194c9d4826304da0bc4125912b0106437c6b7812509fa084c0e540838b1601e40818005004e167c2a586d504c609b4178801d04960e3c1d78e4d0ba6021c04185d705160ccc23e43af875e05941e590c301020ecc36b83f68767006cb9083b2879701fc4b888a500350ebe85a906504920914bc09042871f0ccc37542f18206167c13183c10b160de41b8826d00f24ea436a8027000a040c03c858b05e204f21afc025003a005413a80d701b61974045897107f60fb219ac6d5027a001408180790b164ea413182f18c220a3c1458dd11ece26043cb8e74827b001409281030ca604f411582f11aea0cd4533835f09d209947619535318a350a1afc7150c0e18aca2d8c42866b0bc41318005020601e4329826d03cd0bc636b810300f25b3450181638a8e15243789872827b001408180790b1604f40b182650346098c501924b069e09847c281d132dd058e09e800500f2324c2e5813d820635d400281250ca604f4047816304ca390c1318a671d861c546a395351ac9058e09e81031aea001409280790ca6079c071826d14d2280c2748a6711c2181c17898b9259a47a48589219188617840b1873485e303cc0788c8b0206162c05380ad121602bc55489071156255c2ef89b905f50b0e274860714ce2a7c558833483cf35d409284fd04ea0cb40e583230c0e084c6be8aff1ae21c3c16f81f5018a19d40a288a703ce1a5c184888110f234c40e0939305e1084e30381f91885072e5758cff2a6a340a09ec1031aea01e409e8251259a44c48f4924310ce))))) (q (q (q (ReplayFast.packedGroup 6 0x841088dd1091217740208f530bfe424c46b421b8daa00a4ac895a5056a10944e184ef043503de01495a50daa0ad407b84ef0db210944e1821b84da1cba07bc6330052569436a82b50422004410d8a3913ba1c6c0a8872b1ea616dc30485cd02e227a4399913101ee2eda10dc029042f494438e897c80531b5415a82110bba0464319839d074200a478a8a4117862aec5dd8b8517821c5430280c70c9a53b45da831716d9084600786d51fa9083630f8ed6838305ac0e041ff887e10f48cc41e79b1a35a20f2c1e52136413422b909481db03b4bbd41e591ea3d220edd12b086660c20e9d29f088e4a9a000c0e3000259843a6915323de1f8c44b41cb80a232441cf921883270464064800b0712038c60d93732d361dea04fc347019101de9c1803b1d1201dc76390c100363b3c51d98c480ef3a2400d81f704e2519c768403ba70601dc0ff802704e25e8400d82650076017c86181650602027c15781910f96133c2ff83d4813f038c95991e922624b34aec84d680ef109410290c1136e5df401380d3313e5cbcbbd833f2182002c1b1845f0672027c500912b00ed027e13890c101a661ec01397a100366024391869d0322027c0f2911b1a41049e093892a82c729a416889bf1a3905662d5869d0c4104eea188626825715cc1ca411b89460622085ceb91ab503ae15a977113e62642065c27114d2184c2f285168193009c9d1409f821626ea04ccce116d2092466d4077803609c403b85af1e123a8c7898ef903ee1c5c1978469330101de1708ea11d36126474b407180ca0d12033c26d01cd017e1259042809716341bc403d8016003e2c6940f001e0a5c15982ad01a200f490c90b1259e498c8f490e905721e143c88a31103e4a8201ed40f0096407c02f9073210a42748329043057200f45188f872bb9017e34a930f00be46c48e48a21000d017e2c2821f0f1a1d2c02f860d2421017e2c2821f0f161eec3c6874b02ca1834b1d92588097163485b921f24d247bc98782b900961a3c2a592a703b61832025c1652c761ef43a597e1071249aa007c00f2d46017c2c6804b0b7a5f82025c0272812503c025854b00ce104498580992df61842033c02700ce058c9d48bb280cf18b471a86952145017e013940f1e2a04fc2088483127d003e492940f009648649618027259e42c48f490e90f0a1ebc134813a8017002c9188215001e001402f858927961b640e5883504b61acc2db405f801648c48e8928300be092488b806700e25ad413280f101e60bd431881790e0d01c60339253001648c48e8928300be092488b8dad001e22cc3e5868f004e4a148bc813d1079019e0059231004e003c941805f23a2092488b8dad00ce4a14153868f0b0a0be406595b3055a49f40e9917880cf22cc4df405f801648c4013928500be18ec31c925324fa0be444d405f804e4a148e882a7001e1a3c10d400f801e009c94280670ad2167c02f406780ce158403b82512122482402891d1004e4a142c28071054e43a493f87850f161a543c8885d03ce089a03bc00f2506002c91891d124ca5a9493a9383222e170c8414071a1224744013928521d21e1498d8791001648c403385612802158c0079283241201442da805f0a9e01c4128826504c6089415b82b924a60c0c0f48077222e25dc60396cb27ba5dc414840778492280a038c00b2462499411e96a524ea0074815911680bf482484891d121d21e143c89283001648c4938805f2ca60944be24067a3a2424401b800f2506009c942800b041a3f641bc83892412014450c96152abe43a40fa927f02b21e141cf872d0f2249c431a859906da0dacb2982bf280a03343d6807104f1003e8e88027250a161400592310b9e18cc2c485fd054e1b6490481cb106a0944175909121d201443c2878b0f221ebc42e9653044e09f493885950ab2494c394865f2fe60e7c21c400ba3a2002c9418027250a16141538041001e14ac1c4920921225574874828302ca1e1493f8791073e18d416c82b90c5a0ab4929400f80164a0c00780418b3a166c4be400f80164a0c8e88027250a4244874878b0f761e343a580370d1e0a9c2c285890c6608ac007927f13ba16f40b2860d00c60b9c9389209065a0ae40289253144e085c071896307160f147219842801f002c94191d1004e4a14874878b10ba00dc34782a70b0a1624352869d0fde310485e863b24fa5fcc929400b813e474412285810016445c0198f9c8017028404f85c523a209142c0917900824244152828304421e143c6878b0f121e6c3b4874b0f76215c3c182330422002c00780c900ee019c09581ef056203ac3ac8761272621a42f4948304ae0af4173409fa3a209142c082eb013e046c0c9822324fa56cc15b91d1250a45e4416878b0f760a9c13f828305cd09fe15b91d1250a45e441687850f221a548488283000a482409295071462165c1c98f288447474494282f122f1052634a816505cd046e037809fa3a209142c09253032645e4020829f04421e343b4811b050609fc04f81490a0a1b5c9404149848a16047b6411ba3a2494c0c99179008209142c0829f04421e2c42e811b222e0bbc17585c51fb24a1431d8895250206dc15a81490635064e08d80a1222d05262c082210f0a083418a81491f32256c30082228237474408d928523ca1e2442b8193011e177415d88c91121) (ReplayFast.packedGroup 6 0xfec01d422781b62a12111ccab15ca33bc0fdc1fb0275088608c95a4841f0be40af41e3933639520eac48d03aa124c2984133b266111c22f9190825f42dc85290b1065204bc85740ef81de47aa07ec2972d4625aa077ca770e7502d684691b080a71684966402d809a012c1a3802c809b009c89b804b21da161c02982a7009a038c8218a2700a243ea026c04d208501d62298362809b012c8768587068e00cc0139137054e087c3c587bb10ba1e343f08053041e47e48919131009a0b9c07e90fb05723e94887404d809643b42c383470066009c89b82a7043e1e343f091f92262014c1079123073e01343c287910d1e0b5c39480b5009647e4898805321da083c891834702664cec89783cd2702228c448404d809a012c8768587068e00cc0139137054e014c03186952262410c1079123073e43b40139137054e012c2c383470066087c3c587bb00a60b8c15b90fb0572443c031868f24be11fc110404d804e44dc029804b21da161c1a38033054e0cb403186952262087c3c587bb05c60adc347801103c6410c1079123073e153c2cf90fb24be0ae4887828b08fe03bc86a804d1a96117c03a41e383c644c4025822308a6009c89b4223809644c487690430722014c26090fa841f0e3435b41e383c6083c347804b21da161c029904300f2153c34e86a5226e43ec0c882a721d21e2c42e87bb01fa58ec2aa910f060a390a107c25103c6410c131804b21da01e41cf913724be43ec87480510f0a1e4411282b7041e088686a845f1ca9083e02583472b0a26b472a41e383c6448a06bc0d71509078e02590ed0b0e014c03c9137208643ec153838d2ab9050622f8583071a415cafa405380a6012c1a390ed0066161c16f821f0f1a1f840f181412261078e25884a91545050603c8053226e1a54898804b21da161c1a3803305be087c3c2879105b21a3c821815d016b435487d8005226e012c1a38a3122460e7c92f9585225e26b41c3405380a6410c0ae90d521da012c2c3913100f244dc15390e90f16217405a910f01fa3e94891838d143e1164bba913281fb44dc0258347225e26b4b4e40b580f244dc874878b10ba012c2c383471ee2311422c89ad2266015c891816f21f5014e0b29042809700f486a804b2262009c89b90ed11e236ac22b878b10ba1a5432d404b80f243b489b91170b0a012c897940f074243546d588f10f0a1e2c405885d01f9012e88b9137281e0e84a8f90d51b56410c009801711e2560c3c2878b22461cb43c8885d03c610cc3a7864f08c211c4029804b21f616542cd950726ba0adc05a829508ba4d9489985430995014e88b940f074244dc86a88f10f0a547c00b8dab0f1621740f1843308e2193c3a790430026560c89180530f7616342c2868f0d4a057451382e705d2038c15b832d052a4d941a7814083c70e84a8f80132b06448ca0790d50b0a443c014863b226a22548998329224e170c10790fa816b0e2401e90d5226e445ca8f801711e21e1440582ab0b0a1e2c42e80fd225e02d4219931d221e15acaba868f009502d61c4803d21aa44dc88b88f10f0a202c15585850f16217407e912f0aee11842388221016a078c88740b5871200f486a88f10f0a202c88b878d055616143c5885d01fa44bcadc83cd226a410ca8f80132b06448c0298017002a163441c874b263612243a784cd016a449c1f19133096e372c283855b21f60fc413992e0816b133432783cd074a57241fe91070a1e136c17c829519b21f2c05a42218052193c480897c836b16341d0835d262e1f2c00a81b483930254a5d40db81ae28144ae972b020e181c06d8151061e0724c308bbe83930adc5f68c9f03da3974116816b039209dcc8087c30f8a206c3d58253280a30bc89594911d1d0726116933f029a3a3c0a280cd1d1607240628b3300625f9c1c285a3059107261918538819b0c8c066978d0f56072206dcc0b1d2a07dc0029855020e25740a88cbd01b6515c71187d30bca211c72294a51e8a54acbcd4107800a620a06dcb471b6a38c465e402f808e255c07980f100fa24e40cd81070d761a0c01787010d1224241338a930bbe25ca06bca0504a2086c7a280d70442036c380911c81af281406b972b04a2086c7a288b72496099489580050502179c06d96ab056627940258a81098e4c7404c422184a2086c502850b01ae3d1411f826101b6077c52840d784a2086c06b8f44836b142c11f40db940a094406b80db04a20904285858d1ba2432c14240db940a22dc925912b004e2a042638b9a81af28141208a85249644ac06b80db0e020d3c16682c9039e009c2c682ad1502131c21140db940a099411b801d002a22dc895800501b606d40e782cd1d521bc437c8f2708321634013871d2442267c1af41b5940a005445b80db0cba08dc06b912b109e06d450282c92e560054002802713ca2a0426384332a3e02620dac6f1058a26542c582b5148a06d4263954c843725745428151140a0994895830f2e5614dc8948e91117614dc2a098c520d221044228b3317da39743b8875f17a108462808e5481ef27e401440e79642271c092402984421b5407b95b90bf200a410d8011056a084401080350bea564424495a504462794347891d0c6e039c13185090e1228bc620907a8447564418595b92b4a052a110c21b0022164436a80f72b7217d401485f9056a)) (q (ReplayFast.packedGroup 6 0xac01ac02712d6034a015c00f006a02ec04f827101c6028c152802704ca09b407d804d00562e0c5c482190c0e1e343b48cd70cf20272015c2710176028c01382a504ca09b407d804d001e027c12482430c4e217c43593930f7e1f5401582b504ee03d45d1813b28ae06ec5b582f3061a2e8207ac09f0c4e217c9c98271009a181c11780bf037e61ec07a813b17f208045b9818d214100ae5da8b9d0056181c0df822e81f70a9404f80d1176a2e7446c886b0faa515c5b680af2b5d028e01380a323d247bc34a8457001e25ac83280e323624b8481e874881ab41745c140a381761634007827101c60e8403c803512d6034c051906523624b843a2874901f61d9c8e48f6f2f4223cc06a864f022a297c9b140d59f96585c8f340a380f20e842c6896b01a600d406a8131216e56e405190b481ab01e4071804f243e01449708a270e8e195c3c384ef04421c2410c404f81c616145138a59009e0144648844b2b06485a069c0e320a2454c8af919900a20fd205dc00f14820e84adb8271001e163452083a10176454c03c91991ede013482890e90f1a1d5407183cd224245ac2778d57019502ee03c896b074216340ae8131216e0a64adc80a39ede09c4071804d00be02ec05183e32165033ea528c5e8197038c8a991970202462a05dc0e320a2419485a90a5054a135a00cc533003102ae03786e8805f280c01780cb02a209c4092826505860472017ca6911c2033c05d802f036625b40d080ab01aa23f49cb84d9022d00be06780bb2e1200bc2708956819f00540d640bb8176011c9a840bb82a2255c05d80490026089c08c98b90192296c00980e326fa617c535815d2cc1032e102854d0de20b32018d5e500620b144d2402f805e00ec0c19793073e043a017c26d005d00ee009826d044e09b401d8193317100ee136820501ea033c06993a70d1a430cbd0823912e2177c28b402f844e004e1c4811b005e0814136912b0076032cac0817900265cc2065c389023644ac0cc403b84e20e24102826500f6142c9d380f50076354cc8d9382805f09c41c4811b00f6510428580e30016009c132826d22560324264912913aa183cbae833f2bb242c4065804f003a0164513823d1482490c726802f064a013208dc11b071209c4340980b2d1616ac895860f00325604013809f00165df4c4f83490bca1ab4687411b82360e240ad80f10d025a2cc0589d7306244acac080270036113c11987a51b92125c2198123067227da119c3890d025a2c89584c30c1d056e079811baf42064201dd0c324ca00ea056c0ad04da0d1c04f82710236177408c8221007a013482882652b2242cc4e1818d16ea318464f815b005504bea528bac823702b413290b504e2038c01390b720ca0a9c08d804d23ca135c3c68789214a1d5442b926520fe4484b1183cd216656e4ae8812f20a1046e8328027216e0a9c2c6804901a24c5c1d085bd2afe42c2056c26d015a046c68f85bd1405046e056811b14fa16f4294411b84ca02b404f811b0bca42d408c84ef20fe02c436c830f21663ebc2f68a7b045a140c630411b852e046c00540ad815a002c1198241023200c409583152e550906056800b036e0f349be845b26e60204531905120ca259436b90b68467027c0db85e5216a046418a8aa70d02036a0dbc297023743e483240ad8016027c08d8119216a02b4005811b04da16f4534411b84da0cac136811b150a15cc54286812d1613bc83f90651fae090cb5180f30db2199423c90510f4a0c6c15293d1084d046e04f90b5015b1794832805f21f25a8c1529050814f054409c409f813e029c244993104e202b40db8489013e09c4c98826d023612b424d8ec11e6e44acc6c411b82363bba0dbcc0904aa30da056c5bd013d029e119809f0d4a09c42288027014e02b486180a51f2a03cc07881b7285633340c48a230016117c61441b784e21144861826d04ca09042788dc9036e30a462f815d09ea2fea120c27108a2009c04f85ab0b661cfc4a680b12ad61ac434d40ad8466027c352869d04e216f42d9802704da09943f786d912fa1724c638031015a5e844798bd8815b027c34e85ab04e216f413680f3185a02b44878bd88467029c138845104da027cc988e4d23d2391c08c822120da002c33286d9004e4acc74e92cb2bb2427a053c02704ca029cac982eb04664b3c8f490b121d248643c2805105f21e443d7827d24c508ce0538dad042a154404f40a784e2114413284ef013e01341808053004e1f2c93282153052367c12f85b30ba60be400a801d004a14b4ac18412814b285485a409f84da029c052827108a2245c04f823304a6430c10a97a10481094e138932b2882242c120c50b1d5108ce1c4809f068e09c430980a708a2009c1ce83a101a2017c8518c91007a290461d955f0d2a47a204fc271122e029404f810722560de42cf8199898e0cfa04fc27108a2029c005809f122e0adc309829704ca0e24013822b0332419412290f920fe49949be41998712002c0718039039646c48f7846b00a247a4034839f0331072e1c480e3297233b479d81cb08a6487a115c0e320ed029e08c827113c90296138845104ca159c2af858d0b12009c2da81070c26245c115912b218603cc07880a7014a60e41c28c50814b02ac05240a7916e02bc05380ad145a243c0f485df0de2233a115d26520fa) (q (ReplayFast.packedGroup 6 0x56e0008b5282ab0004594415380022d7a09bc00116b104c60008b2e825f00045b1412d80022cea08dc00116a104660008b18822f0004590411580022d2a087c00115f9041e0008b468203000455c40fd80022c3207dc00115f503e60008b1681eb000456a40f380022b2a078c001159d038e0008ada81ab000457340d380022b62067c0011569032e0008ad68193000457440bb80022d9a058c001169d02be0008abe815b000459c40ab80022cf204fc00115c102760008b2c80ef000459a407380022bda034c00116c101860008b1c80bb0004564405580022d32008c0010021013618f81c08077009c35e4039800a00ae092802b00763a4c60482db1c0100ae0158e0d009a52945a28c4700763a4c18e8c09197607b40c481230072291c335830f0d7a39c4772816b028a063c3b78777161e06940aa80c71b6616ac10685c0809b00ec0158e0d1d26302465d803903123b44282809b2f921dcc3b7881b104e2c3c16d86811c0228d433584bb00323b9452180bd1dd500ee604802b1c1a32ec0f681892f720c541858ed11c0239c46a7882b0ede4e4c3df826d04c62d146d980c506b500ae77781891812128c0a88cbb00564fe4749402b9dde054465d8c09061639c4015816b0312140402a8a950dba1dbc13187bf1a9e38846d94039820e302477982df00570c54700401391be2fcc71b82d11bd1000613880e30056002c0008013009a00c401c803b00ba046427780610b0e4d041b190f9246e129c2cf8729248600642c4809d0d4a1a7409c97d312f50186000906502ca47a402e81190076004c132802b001609c40718027003247bc8d886d90b065d3c1fc972f06ea1ca434e897c80bb004c132802b00ba0fec93280c9007600cc138804d01c601848f68da723790186009802704ca00ac02e83fb24ca1004064803b007200c4138804d0002002c071934106c643e491b8e1d094e015c921405d8056004c064803b006209941368271009a002c071805d0496430c9328077071243e4ba791b080bb00ec009826d2f420004c5c81911a4100ee1388013009a00ac00583df00ba000485a816515320f349c183dd25a203248f680e304ca499486185e3254a228c96380390062491c0398751030e04e41ba8f4f0f1621741368ff925aa120433584752b3a00ec262405d805609c400983cd0db24db45474039806209c4009804d000200ac00580391e9e009c3c687e100ba057485b933b117a4dcc36c8a6480bb00ac00580390b0e004c1328271009a038c02e934122d613bc93280ca80bb00ac000827100260134018800b00723d3c3c687e1004e466445e8a6500ba0e2452083cd003206e202ec03904e2004c02680010056002c26886d9053100e6c008000806300d4017c297014d004e02e802f20ca004c14b82a50dfa4142009c013005e419407980f100ba00ac0058f4f0f1a1f841d390512676009c85b40138056002c0179065008a02b402e86d9216a03241368001013e0f342f2937d0692004c10e96070f1602c442e91a7008e414401382a50cb642da017c05d0db2099413680010056002c13880e302ba00e40308dc922a6161c034926501020fac61484df043a178c3c5918510ba0dd4451919101563fe48cc83652b3a00bc0188a6881570a5c16d816280d300040ae805d00c237248c586d90532170c015985f0016454c2c3803904ca09c40468c29042a5a946d6841d0ac200d436b86d10aa2072c3d3406180ba00046e48a4080bb0004015800b04e2009c07e805d071201a40ae8061148229948a985ef06c60f341ed8019053101a6015800b04e2419485990b708b20d8c1e6845b079e4db4852406181e203cc0308047004e03f402e802b00160e441c68069259602ac9514069804e03f402e802b00160e4407880f300c2011c03492cf2ef602ae2a781e9033604da034c02701fa00ac00580f101e6017401c80691e9e1e343f0839100c20e24138845902c257cc1e683cf002624e44ab80ab00324db495940aba1ae054cbbe4069808e00ac005975d2e5e47bc2a7858308b207a40cd893929ee0f348f3916306a10176015800b01c602b401c80a300a201a43a687470fc61e1c7a791eb23de116402e40a3a362486c90f84592971027610080af2d8a109431440918372117cc6d4035815625aa000c151000209b401580912d3e00d40f58c5f274e52940c1801b0d1a64aa01ac15101225a7c01a829704e20004026826d04ca009c015800b01c60c3c11c809d17122fcc861870908b21b647db809b16e5027604f813b177e0352048c03502a20994013802b0016027c15a830f113604cc5bd8bf31aee1bb201ac15104da0994013809f006a018e09c896a806b2ed45ce8d7716d90006050802701fa03cc047826d04ca00ac005809f04e243ac00085dd0232279436c86270d1e1e9443087a1006a093c2c380630276013e0a88c5e806b2e0c5c48091172d000601a802701fa023c136802b0016027c0648001009e419485b90b51e9e432422f878d0f160774ac5876910ba179407c812d0cb620bc5c4404f804e03f413682650056002c04f8391009e054404e811d170635dc5c4404f93aa47b402792d4813b09b4132809f02a2179400d809d318a04bc04f80cf177d02761368265013e2e8c30394a51a362fe2000c09f01c602b41158ceb0bca0002015c0bb001e) (ReplayFast.packedGroup 6 0xc540ac801f0e81046603d863300820afc4f2410d8a2a01ea070c093005900ae2658006805300a436a86cf0d8a1b640e080e1071200ac4b58203027e17cc0d3989f102239e4c228628805700a414883cd01c20e2436a810d0056007c394410d81c20e240e086c50d9e001c27c85dd068e18cc014815105220fcc02580e704ca098c08c40e182a200a408682910bea0f340e086d90d8a1b3c36a80e1063e0a7c082800b05ea43ac81790f90bde47bc39b863704550386014810d0522070436c802d06ba0b442de82d30c6600b401482910d9e038410a827106010386185826301c10b4e198820885a300b41ae85f5000e21f4a6484bf039e2a3418042918c6601ec1688e0d06fd043601486d512d600f4003813f0212070436c86c50d9e080c1e685f505ea17cc0d3820f02a204141fc8033005a1c04319810d23de47ac8d8858308b259bc3ec87911d7e08ac12886372ca606a48ed868f073e1ca2086c10d3195069e19881a70411080e319807b10fa15340e88e5b0429070601486d50c6617ec03d82d11c1a00b40318170821b0a9c38440dd81720dfa015c00b2e5e0d8c22481d2805300acbda80dd0052001c50584c68053043401587230db221f42a681cf314e3e44003802b0e461b642a68203027200a40e798a710fa1b5406e8fc114fa3bec0764119838203d40e589150231070631388690ec207ec63a8de71a1207bc317410d8daa1042015c6d501ba104407b800b0056396431980070e52592c2aa95f70266019c7c8402b81ba01ec07b800b082200ac1e6977b2e5e0d8c22c86d9021900ae00384890c66177401581c11bfe22646fb410da1664a8c1e680f723d6002c1c690f881bb1b542088589021a002c1c486d9014608cc1e6807b0b26383406e42338822002c87c902f2392283c8f7845905724382086c3a1000f043436a8f1500f60f341198389000e003c014423384661ca40868f1500f603dc1e686d5067e001e208800b21f247248f491ef20ca001c8d8426b93d20cfa119cf150daa28e403d89dd06a1043608682330522158c2b8856b311e0b4c4ee826a85a7043411983d705190a6e319829a8543390c18e42338466005ca6b810d26c6042401383410716004a119c5bd054204345d9810d02124d8c19881110c663c541318335309e5d9c30882d30e1608ca086cf1500f60e141c3810c871729044f5410d8bf617d4546810d2f550e1e1c28f1500f615ac322864f057e1b6418b8139088a290457a43858c663c5410a807b02a209c618d82890d6617ec2fa82710d9e1ee40cc42a18b1e5442118d9772b1901ee03d863304620a841d0936d0db218521bfc17100590a86118863301720c5c10a838b0b1216f472d81df05a23fca118c633003201ee2c4807a832b06542278d5f0126046a03dc6330bfa1734c019601070e0e1436a802d00f61c6c30485bd28720dfc0a8833f054101ee1c386330bfa17341c2807b07121b64547823087170c6405c438782a202e21c2d5bf0db21b541a3803d0aba18cc2c894750fca005c4b5829b218a16f45d28611127e44ac52f41c5a6b60714a85415d82ba36c47748e6f02ea3532076c0ed0015074e0e9838d09490e0e104918d03d1004630e801086f304cc0054377a54e117c8c241dba256076c2634375a43e117c8af419d991e09e2042c4d91ed659742b884732e0202140ce969e8447383405c4043a1d60f8402140ff9a2a5b4467a4011802203fa000c00104450a1e000828681cf000407341038002040a1b6c0010c050bee00882fa81530004054436b800219f2001c00100050d96008840881b3000406c435f802215b21aec00113990d6e008892081bb000406e428b80020a2a00fc001003d0d4600885b6868b00047554195800206521a1c011076d0cf60008668866b0004bdf432b802219b20b8c00102e10ca60008508864f00441bb432380025a5213dc00104f50c7e000920e863b00041c543078002138a182c01107050c0e0088428848f000412343018002101217ac0110c350bce0008f7285e300047c240b3802202ca177c001064d0bb60088b2285d700444c440e180020382174c0010bed0b9e008852485c700444c242d780022922168c00114510b3e0088d828227004408942cd800225020b4c01102d10b260008c56858b000476a42c380221b0215fc01114f10af60088f52857700444a542b3800221ea158c00120090abe0088dd0855700047e742a580023fba151c01112310a8600085ea853f00046034299800229c2141c0011e690a060008ec284ff0004577427d800234b213cc0012ce909de0088aaa84eb004446d427380221a1a138c011060d09b600096aa84d700444b142678002254a132c01112bd097e000826a84af004435a425580025dca129c0110b51093e0009632848700042d8424180024af211ec001164d08e600889028467000455e422f80025c82115c0111201089e00094e28443000488a42198022224a05cc00101710856000827484130004104420d80022b1a102c001159908060008b0683db000458d41dd80022c420e5c001162507060008b14837f000458f41bb80022bb20d9c001156d06b60008b02834b000459241a180022cc20cdc00115e10666008857a83270004569418f80022c120c6c0011611060e0008ac482f300045b2416380022d020aec0011685)))) (q (q (ReplayFast.packedGroup 6 0x4dcc10a824b0b66043430c825b07020364c4f8d0c80671a740028151004e1c6c28d8033117200a44be861f042900ce010851b097600141c480270d1e0c3c0ab814b08021b141af8637071208541c0803282af0c3c14b80210a360f3425d838902a2009c13c81052b0202cc79f972f0e4e0d8c00540bf817200b404b844f01263482041c0270e36146c1a886da80e312b403281510482020c038812102ad01c60418537071212b4c62807102a20904be88537000212b403280270d1e055c05984f10a76210c42287f10ebe0e640748f7d068e1b7c0498520810714dc1c484ad318a01c403281510482020c63a8005195a08c471481bd017e0d840b48ca2810714dc1c484ad318a01c40a880270e360a5cc8a808282af14dc0008027016613c429d884310821dac3b8815702cd01c6072810b024e0034002807081cb042c0068127024201942448001004e02cc27880e5012634fa085c10b17f1000e1a4800282172fcc093815118be00342448001004e1c6c28081290a76210442287710ebe065ca96935f012a042c0c58d3c80e35f4409080710e2a06220e0c0270e36062c24b412782a200340938cab05b62df2093c71b0002009c006829702a222e42788c5f09124f8464f80e30a76210c422876b0ebe049c5b98065038e059a006c48902a2069c0e081c9001a31d4c628c80801b1c6c000802702a222e4278800d000a419a006c00d178a51340e5400d837e37bc38b800c839307040d3815109120004013826f061602cc27882630392362464081bf1bba52ac71241c9804e1c6c10181f3039214ec0ee818f107e2dc411687bf02e251f40c58060840703d464198f118b10726049944d16e2377a0e0c1a7091205440008d1514ae0474013826f0616049468380b30e2a05ac27897e30ef1069e2de8489034e0704811810c838317fc0a8811d062a317c2dc81251886335c69f41a7834e0c3c2de8001004e02cc0e081c90696430a02dc05b246907260a88001004e1c6c11781050a6a062caf2874f06f107061b287ca834f12240d383151a75069e013800101660014278831502a2062405482d7318a513465241858e36094c36d4183804e13c40594127824e6314b6d418180420d5a0aec911089d056604987150389051e27b944880cf09bc03341118df60442086c181021904fe0f781c8803318cc00c40898dde0222034c56100d104eebda8000825f1ae4000412d9c1a000208cc673000104462ea83c8821b25f418240f7848a0c9206cc285055d022637d82ca80fb10d40c1407b8c660af2034c5710685016e11a845f02fd012e78a800080574f6423780ec8007025402594a70015000636286cf00f617d400085fb054618cc015821504e61ee403e802b00b6000c18c8c5f0a5618cc03d802b042a17ec1a785ff000617d400082a300d21b642ee89dd09120ad43278fc103125e2c054407d8c6601ec01582150bea17ec00082730db2000c151806900b60d3c31b83190f720ab4295865105c61a3c237969f0145016e0158003063218cc10a861f0b7a0004015912b0c66016c48b40698d921afc3dc835a80570c54001c07b0002000c31982150052187c161400380f600042fa85fb0052000c1bd81990112001c0158663099500ae03d8001005217d404485fb00060dec10c837d0e420b3c003846f0db2102caf0840f062e066423b82a306161944198811103d2061400a807d29b1000e000807b0c6600a4a9382150daa0c2cc598317011217d42fd82a3000e12244be85ff047210b41468647005604e4001806901ee03b2015c07b000200ac044c5f50bf60a8c36c8029000e18cc1b895410daa08541b5874306160c5c844897d0662036478d82ed01121a82056c36732d90006056810d00010366319840d081e0362056c4c3000101a62ee803902ba0a64bc540018002001c18a830f0c66090a02dc5dd047a29fc18094b703c1013627b944c800300a418c83150c6604642de8159000204946ba804c800300a418a831900f617d42fd81190b7a18cc02081992496016c056812d02b218cc09d832f0fa6211c02d85dd00d233cc00080d5092a339a034c13f00d26444097413f8126253c0638f1d11ca3c7a09dc7130e323d0a096cebd1d8a04b47538ec11d6e38f41908cac815b00a418a831902b204642de85dd009a04ecc75404d80f617d42fd8029062a01040cc924b06320c3c2ee8627027621a4423979b19563a947318eb51c7602b406381470099046603d80290c660c542fd85f50082066492586c50d9e0c642ee82e3057a12242ff8159023200e4c708f408233177408c813e82b318cc2ee825f30fe000209fc633027e63140968ea71d6e522c71e413f9cae3c7c09797e51e6d0466c70978b015a3a9475a93af1c7504362de84c480b71b5402d807b0c6604340038029073e0ed406c410d80b601ec2fa82e70daa16f41c4810d079a0a5c18a924b02320e741cf8a97001640bc2268e54823301ec2fa805b05ce1b542de86b102320ad4262800f07450466086807b0c9e139c1f28a1c80b7043403d8633004e16244f280410d1e095c1de81190d3a1a943e5835f1eba18dc09f821505620e0472180290146193c27581d700b63122051c297079a0ad407b8159007a08cc0514159856a03dc1368033aef65cbc0198c40827f01ec086863313ca04642fa802704c6) (q (ReplayFast.packedGroup 6 0x351201dc4970036113c091807705c204d408d8e8101b1005e38f854d039e5e4443e8021036e383405c803b08c612e400b88911c8a01e424b80170db65b240938a3310ea02245004127a442121c62680ec802f60d41ac848b24425b2400b8f7a80775e4403884c710fa1c7c2a681d1042e01c40108e0d01720734bc881b700764884b64812704820a9401641278482280201dc30f0172199c3379437024e125c2278077007604d40ca8f0d1cee1c5c27d8c98824f2244988839b063a097c00a8277069e0f1c09342178042383438f979100f21b6ca66851f2d3e02e40168fc105dd0086010851b07ee1004bdc871f1c1a041414f86e1004e5cfc91086db056a09049ff41b78032616c03c8a4281bf04a44c9407b827e024c05d4045852e010687c800a807714fc03b4019827600640258389063a094403c83a1073e002ca93802900760f3406f86d92c8e2a3a01dc297036e43e48f791b10676476a00cc31d00021774020804b00f2390c10b80190db21b1449e80290d1e00ec1e6835f00160a5c1c0863700f65cbcbbd8045188101ee005823121f23da48174041863a096c2e7804100f509ce18b81048283009c05083a10712054405c83cd12d6002c87c915320ca476c0a091ee84e31c7c2d3426fa05206fa0aec51b02b909b610a8a7f115e513411e426584a20c72096c4f70c0e599206fc12d017101b6302806c800b001406f425f800a0a1a073c00501cd040e0028102831300140c440a9800a02a212bc0050515094e00289ca849700141944245800a0c1a121c00505e5090600282f08473001489e4233800a0b32118c005058908b600297da8433001492f4215800a245a102c0050485080e002981a83f70014c3741f5800a08120f8c0051905076e0028dde83ab001464d41cb800a2fa20e4c0051d0d071e0028d8a837b00145d7419d800a30ea0ccc005186d045e002811681ab001406a4185800a38920c0c00516fd05a60028dc68177001405d40b1800a02c20b3c0051b35055e0028c6c829f001466a414b800a30ca0a3c0051e8505160028bfa827f00146794135800a3c4a097c0051c15049e10c85db03310496491863d23f904360a7819c812b009c04a410b82a23b6a074d84304c103961ef802c81b31c5c550407782a234dc03b844f0172038204ac12f0309000e00180e91bde025431683a901b1025607480951bdd036607281cb000a37c406c83612d9e20243b188010ee2054463a96db26be342206cc10b01b237a431684a91769042e0748def01b212246f48bb5092244146f540e981b237a42518bb481b303940e580051be2054463a8de901b237bc28080c7021603a206cc10d0c5a02560028df1000637a407284030052072c04a99190042146c093800b07ee2ed425c8441074a58146f540959bd2072c0a88c7501ca100c0028de501b2025428285112db604e405c90da821b000c25f81512db604e48c940039bd2054463a80e5000a37c400196e71bdd000e0e5810d1bc6001c31680e5000a37c4387808f0006100c01480c70042146c1ff83a503e10436092810d0006049e0a8851b2db604d2092cde3021a37a40a88c7501ca100c01481cb000a13ec6f68a43000e2632086cde902a231d40e580051be203940638def0e2a1404a8540039bc637a40a88c750396000c6f240e98e2a542a072c0e50b7a072c0038de281cb00146f881cb0c5a1c3c0728de3176a2ecc0fa8065096244ac6848deb028a0434aa180e90eda21fc0b38aa5089637a2074c1cb0ebe03a4049815118e904360e58065103a205c3af883f01d25dfc0498def1c1a31d2085c0931a1103960028de71766085406fc0df082a0dcc12180870b6a066414482ae81b3072c6f68df11bca379c1cb87ff107e5b1c6f788090ec6383409f8c74817f001c31640a3804e1c6cbaf4013812e0f340094033800a0492003c03302a2001c05c80d8800f039408584bb071205440868dd32b025a7c00380a1055a146c05f80270d1e1004362835f0c6e028a086c0e50a36042c25d869d000e00cc00280bf004e1c6c0ab83f9080217442ee8041021a06240fd8bf2821b21d421982ea82170394c8c8151017200cc06cc0d90035039600380bf052e0034002830f13c20e2419f824330c502fe0038389004e1c6c2c680bf127a36f4a8f80170d8e420419540bf8302069a059cb7b184a308c0a38bf281070e4454c4007800e00cc0a880832b72006c005834916f602540094083800a020c28d8021000e12ec1c48151027200cc01380bf01665b6c5da8bf32332248c43a829d0866453a05fc13903122f640ed88748167009c0fd85dd0165020e00380330712049c0859023010613c44d285ff017e335c61b40bf80660e245e2810a81070004038c0270165004e05c802c800f009c38d86a70cf61a040038a3913ba18241c48151027201c41c48151027256dc0098027027901c60c58083085e07540bb8012806702fc0a880b900e200cc013871b005a0d94049809513ba1ce469040bf806601941c49919004e1c6c30481d5216101c6019807102a202fc072991919560b6c64040e582a2039205fc033000a01c40a8830f017e6464072c44f0172036604b802c817f33bc65594730486334a019c03300e20e2400682db01c900ce25d800500ca0e240a8869d006656dc05f80190712054405c8027005a) (ReplayFast.packedGroup 6 0x104201fc003003209340bd937905520a9c01f82351db25f8431c9103088e06a204cc019062a000ca048124806b0c7401c85b3004e02442788019006a0044bf0871b034e1a9c304832b0cf608dc9ea8255013202a40b194491d1900460138097063a006438d81a7061e0044095864904121f046e1829f06de430a01ac091000600d401c809d306229f204ec0192ce20424aca90c2812300e400c807080733b847788019007213fc2798501013a3b4c7768cbd062246bc9e7809080733bc408381fd00721c54a0893e51b6a098c08381fd00721c54a0893e5043502767788501197a0c5c76e844d0015026e13688af042229fa04bc2b51faa000a048c3e72185022652080128037006486140138026006a03fc87500cd01de4b5800280d313141da837100d25fdc21582e680e7062400b819900e6140403f40738066004c00d8021002e06640fe818900ee067471f88450ebe01cc03fc151030101ce0108017033207f40498bc51c4e01cc0a240778042005c0cc81fd00020624013871b00aa2f140a58145062e0c2c18a81810396000c09c82530da649e2039c2630379017600b8c38802705440098021802e03cc03980af178a008402e8151019e13dc00b80f280e7083400b80f303ea0544067871500420174c8888410ee213dc0b682b3277600ee18a80028043005c0d98151019e07d40798021003624cc24e8607007602ba010c6b1041a0084079800102a2033c051831501e2421c05740218d62000c07980010366054406781f5041a099c09c802101e2028c00d80b92e85018628a8017000253a403b403b84c60402015c02109420a5c347815100fe0604067811d31e2098c5b540218caa0a5c0c381290a0204e48cc82970252061c09c86d72329000e00b80030042343a001c00300420b5200fc3170239000e0018061007618b400f81f3005614049d9883f104e0084000871b001a009c02a860900060c2c6898d111116341a001c01f03e600ac28093b310961f54a8b80028077007c25080210d1e068c01d4061830e007c280802b004206ec0b8826301fd00ee010824a80570084019402383fa5314b9e402180420ccc0308089004601cc07c402380420c2c04481dd007600ac0c3801f0556008a044c061004200ec015832d003e0004a2685030a0207043168089095e2fca044c09b003e00ac01d944d0a0263c4376406180420c2c00f803b0e2a00ac04481dd00c205ac3559911107e1efc710809081135134280908e807700ac00f802104c600ec0e34077876a32140c585152bc205f43a196188077045c062818701ce07cc7138759061616940ed402b8056008418b81f0805700840448021062e00841858c73005600ec63f402b80420c2c639809700ee05c4a4c802a8137098c01040978042007c0fe80888123098c0c74089862e03d203bc021066601ce0008055804e062a01dc1750057098c62c4021803e000c38c95170fa6211c3b0815106362f14010802b0d0a644403089611c2100ae00f8003178a13c4a8b87d3100e4f441d2802b0a0207b40498242805703d40f8944718f5008600f800302a22f1427895170fa6211c18d802128b20372010c01f00061c6434299110a02385a00fc021003e06fc18b8c8103de3454137832d030a526441440219782082c68a802b0006061438b81bf0042253c0a88c8080430c740df80c7004100ae00181bf1bfe0b8405f4021800a384a00fc2631b11005e00f851b00326464706801700f209c200fc0212f221b5c0108017275200ac297802b0042007c38f9327039e005c706813930b60154380803b1616152c24240558042007c38f985b00aa163479540558056005c01093a900aa4ccc5d940558042005c706813903ce00ac491848f02ed00ae015801e807705dc09c81ff1b024642015c5bd2b6d007e7068017003e00849d4803b00aa02e409c813d0a5e04e409e85bd0055015601d8021002e383409c813d092d00ee01086d72f21008603c95b9002e383409c803b0042007c05c8091001500ee1118e0d05de00b2015c067027200ac0038267037100ae09c81ab037100a64d383bb001500860108545040e07ac706844f003e005c24b8029004e54f4231956b14860b2435980071cd215946fa4029802e0084103851680431c7c2a68511002e38340ae8021097212fc01485171c1a04e48cc844f049e125c185827d04c600ac0978e0701f237640ba8d848057195414e8f0d24f239da014c71f0dae1532010c0171c1a04e4227824f0e3e15340ae801b0a22125c03c8029005637d47668ecb0f660082015d5b7092e664c8c884dd01d900a603c95b7092e12ec014821900560de2014cdf505be3b4a010d48500ee0c2c734401f803e1c7c00b813b0db2153401481192a7a0a6c3628257000a549c30f8d48803f1c7c00b86d90a9a07440148021004e007c20b822b0ac600ea010c71f002e1b642a681d1004200a201dc593082a095a010c5890459005e00c80170dae008470680b9002e13c40db830f062a00ec02a811d005a0bbc04b8283021e06cc0cd812305c24fdc0d687730ede1af440d8827017a03ea02ac2e90172015418e84152062430a02ac02d0136025c071809f128e035201dce0d05d2113c24b807700761af42de8073011202c408a809d00aa5154bbb888a8113001c04980391cda3f22039c073000e))) (q (ReplayFast.packedGroup 6 0x340a012c0250639012e16f8002804b00ec16f80248093059c0268d96808303f401586ed0006010416e818c8083000c18582012ede0c5c0c9402b862a0c72012c02b0dd900560fe81f9004100361a3803d001a009c1a380150006034401683a1004a16f400b804b073a2904009802100e608843878041063a549c03e83e908ce0e9443583fd0faa13c4a3f96c317f1010604b83091722226c0bb8695214635ba012c317001e00341ce831d0742009c2de8017009616341a3809701120d545208015004a000c186889b0dc6184413a8237022500360068dbd1482009c6de8097068e00540018315007f006c18e80390542590c20a403980662e2401c8020801b00fc00b834700f200540064039a8e62e3a012c34701a2005400140238b7a44ac0c880592b01006e008831c802b00f44b540058066280c5338281000a5634bd6819e8013002418e825100320e241cf83a1004e549c0a093a30046005400d8019001600b412480b517aa476a00dc39f0282014a00ac01927460c74128801b002a009484c81730216189487c4025801643e401282a72445009687c8bd5054e4aba011c019208d006e8d9906b23ba306c5ea91d68013005c2de8008802b04940204009898a054424484bd0972002400a801b19e244ac16c8c8c803712240a884bd0972002400a801b004a035425e813f003202dcaa081570476008a012c48902a212f425c8009002a0094064912b05b2032a012c48902a212f425c8009002a006caa098f106e211841c4802500324874b9992a4804b63c4376958d107e209c1b885e5089e0184634830b09e63174a8a97e9074a106cbfb401b86da098c00d979b107e4e4c0128c6531e2027a012c03931e20094637403983265e3418580d2804b63c416c912b18b5006e0ab813f029e0354be1883f27265e3418581d4802b098c00a40098972122400d8b910012098c00ecbad00e60084a55830b17cd0026010809300e663c438a8501015a071498280c30182002408f838904c6239c475806a8037006c25e848904c644ac012830b0039009625c82b3097a1184244816b004a1c449f8993703121bb426a849731e2055409b8143019a01a40ad40258072048c28080248073062437698f102a500960b596bf0ede1dc43df88410a7a1b7438a8e2102d100760128123003a36740e498f1034100960c486ed31e204c200ec7110a020b640d280930389006e25c84bd00363cc489582d91ca1006e89581510742009c00d826306660cc417e8019012e017402d401b84c6048c0a88019020a0c2cac98c28802b2dac0c0802131e22df2008c0390022001c00c8027002a05fc34a8e74802b00e400a8dbd0022006c00c975d13aa09240164015800e1a3c28580270432004400d809705f208fc00a801d004a0a54895951f0c1d00e6003868f0a16009c01c857d2d960be404b4039804e001c3478039009203440fd827b000606c44b540399c86004400d803904c207640e889b7067d00e672180110036097419f964b021a0e0201ac02700325cbc016977d001603b417b401b84c6001c34780d68023005caea8007802e00442448065063a00e401a80270b56277400382a1003603a4050833f12d60344001400780720194008803500be0594003802080bf006402f80110912009c01a8019014206bc04b80032c8603449d1804326fa5d7424481e5043e1e2c42e83630cb6426a029c01900bd00460088003004e054403140118072006400881a71c990046032803900a60ab40a8801080a700e41b280650072009c04b857d063a096c3e5801900a600b2032c06700ca09cc00d4067804e019c0328273066200e43928017006a006403d869d1eba213c04584210a9e373c443972f007a627c0e9836280f700e4392860913ba019c01a826324ca09aa033cdbd00cb019419880390e4a019c013809705f20dbc1a5864b036a4432033c0650072009c392809700360c2c83c89dd221a03444024065804e00e400b80652256130c8864065812e00e403b831306120cc439280350032070c081806503be153c6e1864b0696098c79e82030172104c1f5807e80cb098c04b803900ee070c081869d0e4a0cc425a831300320194bd7829f21850196198803900ca07a408180970e4a005c2b886490472103ccb24065807201dc0eb819103860de4033405d81d6083a01cc039006a01740328151002e01ec048802d2256091a048c019007e0cfc19e80a480f7132489490b080cb00e401a824500f60194055802103ee51543e988470f6a005c0bc406580ca2ff4a398c1e80f700e418e952700bb00e418e850b0a9601ec04880390a16009c01a8019176608f402e8065014a5b2c2be9770812300e418e850b00f6152c01a8019047a0174032805e80f744ac1c09581003a58e40a6405d847a08545d9831d00322ff4009947300ba078418794491c8613c4660403f802e132a01cc263002e00e418b803f02f2032438a83150616000c0d0816b01be054a01fc035002e0c5c01f803900f633c4a55830b1d0901ee01a8017062e00fc01c98f1093e07f41858e7f0646526201fc0391b8a31bc38a8093293a2ec201cc14702d20c5c05d80c500f604fccb687590b4a0c2c0e44035802e054401c8091004e16cc01a82630e4a026418a830b0006027401f8273053e3f54363828c813b000c185825702be) (q (ReplayFast.packedGroup 6 0xd3c012402da496000a003c0072eb900ae15680028053001c8ea401d800e46c200cc00721e1005600391e08023001c8fd400f800e47c2005d1e9000f009c00580070142025a005c019004e00347c58015052e4e8c10f87850f5e1e343f08011001e4dcc0038097001a3e2c007803d20e642dc842800b04d2058485780572165002e0078015052e002c85b8075216100460068f8b002a0a5c01393a3043e1e143c8800f000e41cc84e84652109003e00c8027006a0f340148345006e005414b800f2746087c3c687e1005600d400e802b001e004401b8015052e4e8c10f878b0f76001c01f402b801e00d41e68011005200dc00a8297000e00ac01680272746028410f87852706636c44887af1146010ca5c8447008100b6014800f006a004401b8015052e001c01393a30142087c3c28791005a636c61092a5202605bc933402b8052003c01a83cd002200dc00a8297000e009c9d180a1043e1e143d7802b2706636c61088911146499c1348040805700dc00a8297001e00a40088035004e4e8c10f87850f5e1e4400380a1079a00b401592d513e248541e983dd071a09a494e86ff010a4aa201ac011006e005414b8007001e00d401393a3043e1e343c587e10f7600fcb85801113a900fe92a920d25224a6415c8148806b003c01a80070052004403c93a3006e005414b821f0f0a1e343f0803e8087495494c920d04d24a2a01fc7af00f2487400592d524ce09a40b092c700ae4b4201ac00f002200dc00a8297000e01e49d1821f0f0a1e343c887e1005a5df4b85402da4aa49cc232920c8057452c87f911f22223e040b79124802300ac008800f00850046008800f005200d40168251006e005414b8ca70f0a1e44003800b072248640239262805b0e2400a831d04ae09cc1998309005a22d417f4035801e0cfc008c011005700a400380a1001e00dc00a8297194e1e143c88c2100a200ac128822505720b02008c00f008600a40078037002a0a5c653878d0fc20e2401a8251002201140058363007e01e490f8161088e486c02b9216807f160401b8051007e3d82022c03504a200a401b8015052e329c3c28791007a0e3400392111922011492c404780a2011615c8224806b00d418e4043808a0052016c02d00160e4407b9242801f003c014403f8aae023201ac315002900a60038027012d0076c6d91f91531005605380071186000a003c00d000d004e398868106064092003c007055a029a003c06f002a001c009804700324e8c0218297043e1e343f0800b069a2a8c1e6822f13350056023800700260a5c00a831301720f3401a800a802b001c1c48a41007d001e00c8013002a4e8c021800b003a0c2c0148009000e0c5c34780b9053e08641e683ad052500a6009873b31961c9c1e6822e803b0c74128801d073e002410e873b0f0a0ddcbc28374803b006c39d98cb0bde0f3411780ee802b002c0098389011e00741858029062e02e41e680152c8100a644d8378803b01dc14b804327460e2400d821d0f161eec009800b003a0d8c0768fa506f1007618e801b079a08bc05c8705061a020419b820502221f2c00e40138032002c00983890052248c02440298b0e0e240218009043a1cecc65878d0fc200a414781328053268444b84aa8027248c00c8013001600a401a808300930124a5c4035827a0d8a014c1e526e60d8a009c0190026002c87c94b900522242009c0432746087c3c687e10026002c026803500a622448cc8043009605843278229132d00d601a800280a7013400580131122012cbb597070c9e08a4541404d8016004c02193a3043e1e343f08003006a013419c8fa5026606e41b140358036004401a90c2809b0134072889d2ed65dec7d28132809b01349c1977d11460eaa026d76b25a900d61848331042600d2025c875092d004e20083cd00864e8c10f878d0fc2002c44e801307f500a69c196890051012634584d10b7d011e49180028073006c501401d80660a5c06d8a030502067c01c82b728e61814063892905c9004eb44813280030384009831d004e00740048001030e02e413c80490e021bcc37d86190c3a187c0c58dd5155e16d4025804714dd012e04b8a412fe60d040594049830e02e4009831d004e0074004800104f6007c1aa85bd012e16d402486d107d614544d286490746105446082fb04b20e0a024c097063a000491083f72c8640940f1401f8cba089a009c3150006007413180130242009401380010e42024c0f785ad0b6a0aec2788853032d0076049801d00360c540378003005a09cc374401d8126005600d802d062a000c139896a8027005c0128013002a0c5c00e8b7c802b01cc010832d004a005438a98f127ca5044278830b012a36ec0398021004a2faca5583171701004e039802100261c840008b97003e01540968b94804b0094185831c808300649634025863a00945c180250466005c00c8021037a2eb45b5804103065132012c0250092005c6e28315009501263478017009233fa012c041004a1a3c01980498b7a001a012c0410d1e14dc00080250e2a16f40038071003e0c5467d84f1000612b425940258092367400b80251b3101260b38201002e00046cc802700921ac4ab584f10a323174a268cf6809301241198c5c8093005c6cc8201009233da020c15100821bb40128169176231bc091850102b2) (ReplayFast.packedGroup 3 0x310076009c000802f12d5000600b800b000e0994002800d0b6a009c00481510002026c015802d00060b1c157803503be11ec00f8369007a003c00880290032575c00a4001827a2904010800116f50026501912b00490016005804f000e0e241328489001200cc5338005003a01b4621400b8b7a001e00b8007003600e489584c911ba002a003c0170036013c132800d0026347c13f8af3000e00cc38a826509125e6c621883f0dce17fc3df8327318a2e2469580371eb1004e011802d14a6004c00540259aea002a009c0130049007e00f8024800b00140124003a23a000a01ec087004900de1a98024806b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36851 : (runProg 6 (evenMask 217) (s36851,get4 s36851 0) p36851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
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
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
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
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h28 h40 h76 h82 h84 h86 h88 h92 h94 h104 h106 h116 h126
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36851 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3682,(R (R Z6630 u40 40) u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),Z4462,(R Z7297 u83 83),(R u79 Z786 79)⟩,⟨(R Z1976 u104 104),(R Z5013 u76 76),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2808 63),Z5548,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3863,(R Z6788 u68 68),(R u65 Z227 65)⟩,⟨Z1262,(R Z4654 u106 106),(R (R Z7750 u40 40) u104 104),Z1262⟩,⟨Z2237,Z5111,Z2237,Z2237⟩,⟨(R u127 Z3051 127),Z5700,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4088 u76 76),Z6933,(R u1 Z424 1)⟩,⟨(R u94 Z1482 94),(R Z4796 u86 86),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2361,(R Z5324 u86 86),Z2361,Z2361⟩,⟨(R u127 Z3257 127),(R Z5799 u106 106),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4296 u86 86),Z7135,(R u79 Z659 79)⟩,⟨Z1813,(R Z4919 u76 76),Z1813,Z1813⟩,⟨(R u49 Z2548 49),Z5418,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3465,Z6093,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3725,Z6656,(R u65 Z26 65)⟩,⟨Z889,Z4500,(R Z7387 u83 83),Z889⟩,⟨Z2104,(R (R Z5036 u76 76) u106 106),Z2104,Z2104⟩,⟨Z2855,Z5575,Z2855,Z2855⟩⟩,⟨⟨Z272,Z3978,(R Z6851 u68 68),Z272⟩,⟨Z1297,Z4698,(R (R Z7777 u40 40) u104 104),Z1297⟩,⟨Z2254,Z5139,Z2254,Z2254⟩,⟨Z3109,Z5722,Z3109,Z3109⟩⟩,⟨⟨Z471,Z4132,Z7000,Z471⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4823,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u126 Z2394 126),(R Z5343 u86 86),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z5838 u106 106),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z706,Z4332,Z7163,Z706⟩,⟨(R u116 Z1858 116),(R Z4954 u76 76),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2632 113),Z5455,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3528,Z6166,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R Z6723 u68 68),(R u1 Z43 1)⟩,⟨Z1075,Z4538,(R (R Z7468 u40 40) u104 104),Z1075⟩,⟨Z2141,(R Z5075 u86 86),Z2141,Z2141⟩,⟨(R u113 Z2943 113),(R Z5610 u106 106),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4016,(R Z6874 u68 68),(R u15 Z302 15)⟩,⟨Z1355,(R Z4741 u76 76),Z7817,Z1355⟩,⟨(R Z2289 u106 106),(R Z5158 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u126 Z3209 126),Z5747,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z512,(R Z4164 u106 106),Z7027,Z512⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4861 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2479 u40 40),(R Z5370 u86 86),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3335,Z5866,Z3335,Z3335⟩⟩,⟨⟨(R u15 Z730 15),Z4374,(R Z7197 u82 82),(R u15 Z730 15)⟩,⟨Z1913,(R Z4975 u76 76),Z1913,Z1913⟩,⟨Z2700,(R Z5492 u106 106),Z2700,Z2700⟩,⟨Z3591,Z6299,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z154,Z3827,(R (R Z6754 u68 68) u82 82),Z154⟩,⟨(R Z1181 u83 83),Z4592,(R (R Z7612 u40 40) u104 104),(R Z1181 u83 83)⟩,⟨Z2189,Z5092,Z2189,Z2189⟩,⟨(R Z2991 u62 62),Z5658,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨Z349,(R (R Z4058 u76 76) u86 86),(R (R Z6901 u82 82) u83 83),Z349⟩,⟨(R u28 Z1413 28),Z4760,Z7842,(R u28 Z1413 28)⟩,⟨Z2330,(R Z5176 u106 106),Z2330,Z2330⟩,⟨(R u63 Z3234 63),(R Z5772 u106 106),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u28 Z581 28),(R Z4264 u86 86),(R Z7062 u83 83),(R u28 Z581 28)⟩,⟨Z1765,Z4895,Z1765,Z1765⟩,⟨(R u113 Z2526 113),(R (R Z5390 u86 86) u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3397,(R Z6026 u68 68),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z752 79),Z4416,(R Z7267 u82 82),(R u79 Z752 79)⟩,⟨Z1944,(R Z4993 u76 76),Z1944,Z1944⟩,⟨Z2765,Z5530,Z2765,Z2765⟩,⟨Z3639,Z6548,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3688,(R (R Z6635 u40 40) u104 104),(R u1 Z7 1)⟩,⟨(R Z810 u76 76),Z4474,(R (R (R Z7355 u40 40) u83 83) u104 104),(R Z810 u76 76)⟩,⟨(R Z2002 u40 40),(R Z5018 u76 76),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2820 63),Z5555,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3880,(R Z6816 u68 68),(R u65 Z238 65)⟩,⟨Z1274,(R Z4662 u106 106),Z7755,Z1274⟩,⟨Z2242,Z5118,Z2242,Z2242⟩,⟨(R u127 Z3062 127),Z5708,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4098 u76 76),Z6941,(R u65 Z440 65)⟩,⟨(R u94 Z1527 94),Z4802,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2370,(R Z5329 u86 86),Z2370,Z2370⟩,⟨(R u127 Z3261 127),Z5805,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z676,(R Z4304 u86 86),Z7141,Z676⟩,⟨Z1818,(R (R Z4941 u76 76) u86 86),Z1818,Z1818⟩,⟨(R u116 (R u113 Z2568 113) 116),Z5427,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3491,Z6118,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,Z6672,(R u65 Z30 65)⟩,⟨(R Z941 u20 20),Z4508,(R (R Z7416 u40 40) u104 104),(R Z941 u20 20)⟩,⟨Z2109,(R (R Z5040 u76 76) u106 106),Z2109,Z2109⟩,⟨(R (R Z2883 u24 24) u40 40),Z5584,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z282,Z3990,(R Z6858 u68 68),Z282⟩,⟨(R u28 Z1304 28),Z4710,Z7785,(R u28 Z1304 28)⟩,⟨Z2258,Z5143,Z2258,Z2258⟩,⟨Z3124,Z5730,Z3124,Z3124⟩⟩,⟨⟨Z478,Z4140,Z7012,Z478⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4831 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5350 u86 86),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3300 127),(R Z5843 u106 106),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z710,(R Z4342 u106 106),Z7169,Z710⟩,⟨Z1874,(R Z4958 u76 76),Z1874,Z1874⟩,⟨(R u116 Z2681 116),Z5461,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3538,(R (R (R Z6206 u40 40) u82 82) u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R (R Z6731 u68 68) u82 82),(R u65 Z68 65)⟩,⟨Z1095,Z4546,(R (R Z7473 u40 40) u104 104),Z1095⟩,⟨Z2145,(R Z5079 u86 86),Z2145,Z2145⟩,⟨(R u113 Z2953 113),Z5621,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4024 u106 106),(R Z6880 u68 68),(R u15 Z314 15)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z4746 u76 76),(R (R Z7822 u40 40) u104 104),(R (R Z1389 u83 83) u92 92)⟩,⟨(R Z2293 u76 76),Z5162,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u126 Z3214 126),(R Z5754 u106 106),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u79 Z550 79),Z4174,Z7033,(R u79 Z550 79)⟩,⟨Z1723,(R Z4869 u106 106),Z1723,Z1723⟩,⟨(R Z2502 u104 104),(R Z5376 u86 86),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3355,(R Z5960 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z739 15),Z4386,(R (R (R Z7220 u40 40) u82 82) u104 104),(R u15 Z739 15)⟩,⟨Z1922,(R Z4980 u76 76),Z1922,Z1922⟩,⟨(R u113 Z2727 113),Z5510,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3613,Z6334,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3831,(R (R Z6759 u68 68) u82 82),(R Z164 u20 20)⟩,⟨(R u88 Z1216 88),Z4608,(R (R Z7617 u40 40) u104 104),(R u88 Z1216 88)⟩,⟨Z2211,Z5097,Z2211,Z2211⟩,⟨(R u126 Z3002 126),Z5663,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4062 u76 76),(R Z6908 u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨(R u28 (R Z1420 u20 20) 28),Z4766,(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨Z2343,Z5183,Z2343,Z2343⟩,⟨(R u63 Z3241 63),Z5779,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z618,(R Z4272 u86 86),Z7073,Z618⟩,⟨Z1787,(R (R Z4905 u76 76) u86 86),Z1787,Z1787⟩,⟨(R u113 Z2530 113),(R (R Z5398 u86 86) u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3418,Z6044,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z757 79),Z4428,(R (R (R Z7273 u40 40) u82 82) u104 104),(R u79 Z757 79)⟩,⟨Z1958,(R Z4999 u76 76),Z1958,Z1958⟩,⟨(R Z2775 u62 62),(R Z5535 u106 106),(R Z2775 u62 62),(R Z2775 u62 62)⟩,⟨Z3645,Z6564,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,(R (R Z6640 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4482,(R (R (R Z7363 u40 40) u83 83) u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2024 u104 104),(R Z5023 u76 76),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2837 127),Z5561,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z258,Z3884,(R (R (R Z6841 u40 40) u68 68) u104 104),Z258⟩,⟨Z1285,Z4676,Z7761,Z1285⟩,⟨Z2246,Z5127,Z2246,Z2246⟩,⟨(R u28 Z3075 28),Z5713,(R u28 Z3075 28),(R u28 Z3075 28)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4108 u76 76),Z6969,(R u65 Z449 65)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z4814,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u126 Z2377 126),(R Z5334 u86 86),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u63 Z3270 63),Z5812,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z693,Z4316,(R (R Z7152 u40 40) u104 104),Z693⟩,⟨Z1833,(R (R (R Z4945 u76 76) u86 86) u106 106),Z1833,Z1833⟩,⟨(R u113 Z2573 113),(R Z5436 u106 106),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3498,(R (R Z6142 u40 40) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3742,Z6694,Z35⟩,⟨Z1046,Z4520,(R (R Z7446 u40 40) u104 104),Z1046⟩,⟨(R Z2131 u106 106),(R Z5045 u76 76),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u116 (R u88 Z2892 88) 116),Z5598,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨Z291,Z3998,(R (R (R Z6864 u40 40) u68 68) u104 104),Z291⟩,⟨Z1324,Z4722,(R (R Z7797 u40 40) u104 104),Z1324⟩,⟨Z2262,Z5148,Z2262,Z2262⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z5735 u106 106),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z484,Z4148,(R (R Z7017 u40 40) u104 104),Z484⟩,⟨(R u94 (R u88 Z1646 88) 94),Z4847,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5359 u86 86),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,(R Z5848 u106 106),Z3320,Z3320⟩⟩,⟨⟨(R u94 Z714 94),Z4352,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),(R u94 Z714 94)⟩,⟨Z1896,(R Z4964 u76 76),Z1896,Z1896⟩,⟨(R u116 Z2687 116),Z5469,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3559,(R Z6216 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R (R (R Z6741 u40 40) u68 68) u104 104),(R u1 Z91 1)⟩,⟨Z1129,(R Z4564 u106 106),Z7488,Z1129⟩,⟨Z2149,(R Z5083 u86 86),Z2149,Z2149⟩,⟨Z2961,(R Z5634 u106 106),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z331 79),Z4032,Z6891,(R u79 Z331 79)⟩,⟨(R u28 Z1397 28),(R Z4752 u86 86),(R (R Z7828 u40 40) u104 104),(R u28 Z1397 28)⟩,⟨Z2303,Z5167,Z2303,Z2303⟩,⟨(R u126 (R u94 Z3219 94) 126),Z5758,(R u126 (R u94 Z3219 94) 126),(R u126 (R u94 Z3219 94) 126)⟩⟩,⟨⟨(R u79 Z557 79),Z4182,(R Z7043 u82 82),(R u79 Z557 79)⟩,⟨Z1737,Z4874,Z1737,Z1737⟩,⟨(R u49 Z2509 49),(R Z5380 u86 86),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3375,(R Z5991 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z744 79),Z4400,(R (R (R Z7250 u40 40) u82 82) u104 104),(R u79 Z744 79)⟩,⟨Z1930,(R (R Z4984 u76 76) u106 106),Z1930,Z1930⟩,⟨(R u113 Z2738 113),Z5517,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3617,(R (R Z6422 u40 40) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3847,(R (R Z6769 u68 68) u83 83),(R u1 Z199 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4628,(R (R Z7734 u40 40) u104 104),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2218,Z5102,Z2218,Z2218⟩,⟨(R Z3015 u106 106),Z5669,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4070 u76 76),(R Z6912 u82 82),(R u88 Z382 88)⟩,⟨Z1467,(R Z4787 u86 86),Z1467,Z1467⟩,⟨Z2348,Z5188,Z2348,Z2348⟩,⟨(R u127 Z3249 127),Z5784,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4280 u86 86),Z7097,(R u15 Z631 15)⟩,⟨Z1796,(R Z4909 u76 76),Z1796,Z1796⟩,⟨(R u113 Z2534 113),(R Z5404 u86 86),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,(R (R Z6073 u40 40) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z761 15),(R Z4442 u106 106),(R Z7278 u82 82),(R u15 Z761 15)⟩,⟨Z1968,(R Z5004 u76 76),Z1968,Z1968⟩,⟨(R Z2779 u62 62),Z5539,(R Z2779 u62 62),(R Z2779 u62 62)⟩,⟨Z3654,(R (R Z6575 u40 40) u104 104),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R (R Z6648 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R Z885 u20 20),Z4492,(R (R (R Z7378 u40 40) u83 83) u104 104),(R Z885 u20 20)⟩,⟨Z2029,(R Z5027 u76 76),Z2029,Z2029⟩,⟨(R u127 Z2847 127),(R Z5568 u106 106),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z264,Z3930,(R Z6846 u68 68),Z264⟩,⟨(R u28 Z1290 28),Z4686,Z7768,(R u28 Z1290 28)⟩,⟨Z2250,Z5134,Z2250,Z2250⟩,⟨(R u116 Z3099 116),(R Z5718 u106 106),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z459,(R Z4116 u76 76),Z6995,Z459⟩,⟨(R u126 (R u94 Z1545 94) 126),Z4818,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u126 Z2384 126),(R Z5338 u86 86),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u63 Z3274 63),(R Z5819 u106 106),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4324,(R (R Z7157 u40 40) u104 104),(R Z697 u30 30)⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R Z4949 u76 76) u86 86),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u49 Z2610 49),Z5450,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3506,Z6150,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3747,(R (R Z6715 u68 68) u83 83),(R u1 Z39 1)⟩,⟨(R Z1070 u86 86),(R Z4528 u106 106),Z7455,(R Z1070 u86 86)⟩,⟨Z2137,(R Z5052 u76 76),Z2137,Z2137⟩,⟨(R u49 Z2920 49),Z5603,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z297 u86 86),Z4006,(R Z6869 u68 68),(R Z297 u86 86)⟩,⟨(R u28 Z1343 28),(R Z4736 u76 76),(R (R Z7802 u40 40) u104 104),(R u28 Z1343 28)⟩,⟨Z2273,Z5153,Z2273,Z2273⟩,⟨(R u127 Z3164 127),Z5741,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4156,Z7022,(R (R Z508 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4855,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2475 u40 40),(R Z5365 u86 86),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3325,Z5858,Z3325,Z3325⟩⟩,⟨⟨Z719,Z4362,(R Z7193 u82 82),Z719⟩,⟨Z1901,(R Z4970 u76 76),Z1901,Z1901⟩,⟨(R u116 (R u84 Z2691 84) 116),Z5479,(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3582,(R Z6232 u82 82),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3814,(R Z6747 u68 68),(R u65 Z129 65)⟩,⟨(R u88 Z1158 88),Z4578,(R (R Z7598 u40 40) u104 104),(R u88 Z1158 88)⟩,⟨Z2153,Z5088,Z2153,Z2153⟩,⟨(R Z2987 u62 62),Z5648,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u79 Z341 79),Z4040,Z6896,(R u79 Z341 79)⟩,⟨(R u28 Z1404 28),Z4756,Z7835,(R u28 Z1404 28)⟩,⟨Z2326,(R Z5172 u106 106),Z2326,Z2326⟩,⟨(R u126 (R u94 Z3223 94) 126),(R Z5768 u106 106),(R u126 (R u94 Z3223 94) 126),(R u126 (R u94 Z3223 94) 126)⟩⟩,⟨⟨(R u28 Z573 28),(R Z4258 u86 86),(R Z7051 u82 82),(R u28 Z573 28)⟩,⟨(R Z1760 u106 106),(R Z4884 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2515 49),(R Z5385 u86 86),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3392,(R (R (R Z6004 u40 40) u68 68) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z748 79),Z4408,(R Z7256 u82 82),(R u79 Z748 79)⟩,⟨Z1934,(R Z4988 u76 76),Z1934,Z1934⟩,⟨(R u113 Z2745 113),Z5523,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3632,(R (R Z6541 u40 40) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3858,(R (R Z6778 u68 68) u83 83),(R u1 Z213 1)⟩,⟨Z1236,Z4638,Z7746,Z1236⟩,⟨Z2230,Z5106,Z2230,Z2230⟩,⟨(R u63 Z3037 63),(R Z5688 u106 106),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4078 u76 76),(R Z6922 u83 83),(R u1 Z411 1)⟩,⟨(R u94 Z1478 94),(R (R Z4792 u86 86) u106 106),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2353,(R Z5316 u86 86),Z2353,Z2353⟩,⟨(R u127 Z3253 127),Z5794,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4288 u86 86) u106 106),(R (R Z7130 u40 40) u104 104),(R u79 Z648 79)⟩,⟨Z1800,(R Z4913 u76 76),Z1800,Z1800⟩,⟨(R u113 Z2538 113),(R Z5409 u86 86),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3458,Z6078,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z765 15),Z4452,(R Z7285 u82 82),(R u15 Z765 15)⟩,⟨(R Z1972 u104 104),(R Z5008 u76 76),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z2793 126),(R Z5544 u106 106),(R u126 Z2793 126),(R u126 Z2793 126)⟩,⟨Z3665,(R (R Z6604 u40 40) u104 104),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3683,(R (R Z6631 u40 40) u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z788 79),Z4464,(R Z7298 u83 83),(R u79 Z788 79)⟩,⟨Z1977,(R (R Z5014 u76 76) u106 106),Z1977,Z1977⟩,⟨(R u63 Z2811 63),Z5551,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R Z6791 u68 68),(R u65 Z232 65)⟩,⟨Z1264,(R Z4656 u106 106),(R (R Z7752 u40 40) u104 104),Z1264⟩,⟨Z2238,Z5112,Z2238,Z2238⟩,⟨(R u127 Z3056 127),Z5702,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4092 u76 76),Z6936,(R u1 Z426 1)⟩,⟨Z1490,(R Z4797 u86 86),Z1490,Z1490⟩,⟨Z2363,(R Z5325 u86 86),Z2363,Z2363⟩,⟨(R u127 Z3258 127),(R Z5800 u106 106),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4298 u86 86),Z7136,(R u79 Z660 79)⟩,⟨Z1814,(R (R Z4937 u76 76) u86 86),Z1814,Z1814⟩,⟨(R u49 Z2549 49),Z5420,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3467,Z6096,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3726,Z6658,(R u65 Z27 65)⟩,⟨Z937,Z4502,(R Z7397 u83 83),Z937⟩,⟨Z2105,(R (R Z5037 u76 76) u106 106),Z2105,Z2105⟩,⟨Z2859,Z5579,Z2859,Z2859⟩⟩,⟨⟨Z273,Z3980,(R Z6855 u68 68),Z273⟩,⟨Z1298,Z4700,(R (R Z7778 u40 40) u104 104),Z1298⟩,⟨Z2255,Z5140,Z2255,Z2255⟩,⟨(R u116 Z3111 116),Z5723,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z472,Z4134,(R (R Z7002 u40 40) u104 104),Z472⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4824,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2396 u106 106),(R (R Z5345 u86 86) u106 106),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3296 127),(R Z5839 u106 106),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4334,Z7165,(R u94 Z707 94)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z4955 u76 76),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2634 113),(R Z5457 u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3531,Z6168,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R (R (R Z6724 u40 40) u68 68) u104 104),(R u1 Z44 1)⟩,⟨Z1082,Z4540,(R (R Z7469 u40 40) u104 104),Z1082⟩,⟨Z2142,(R Z5076 u86 86),Z2142,Z2142⟩,⟨(R u113 Z2946 113),Z5613,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4018,(R Z6876 u68 68),(R u15 Z305 15)⟩,⟨Z1361,(R Z4742 u76 76),(R (R Z7818 u40 40) u104 104),Z1361⟩,⟨(R (R Z2290 u76 76) u106 106),Z5159,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u126 (R u94 Z3210 94) 126),Z5748,(R u126 (R u94 Z3210 94) 126),(R u126 (R u94 Z3210 94) 126)⟩⟩,⟨⟨(R u15 Z518 15),Z4168,Z7029,(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4864,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2492,(R Z5371 u86 86),Z2492,Z2492⟩,⟨Z3341,Z5869,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z731 15),Z4376,(R Z7200 u82 82),(R u15 Z731 15)⟩,⟨Z1918,(R Z4976 u76 76),Z1918,Z1918⟩,⟨(R u49 Z2706 49),Z5503,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3593,(R (R Z6322 u40 40) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z156,Z3828,(R (R Z6755 u68 68) u82 82),Z156⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4596 u106 106),(R (R Z7613 u40 40) u104 104),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2191,Z5093,Z2191,Z2191⟩,⟨(R u126 Z2992 126),Z5659,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨Z353,(R (R Z4059 u76 76) u86 86),(R Z6902 u82 82),Z353⟩,⟨(R u28 (R Z1415 u20 20) 28),(R Z4761 u106 106),Z7844,(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2338,Z5178,Z2338,Z2338⟩,⟨(R u63 Z3235 63),Z5775,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u28 Z582 28),(R Z4266 u86 86),(R Z7067 u83 83),(R u28 Z582 28)⟩,⟨Z1770,Z4898,Z1770,Z1770⟩,⟨(R u113 Z2527 113),(R Z5394 u86 86),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3399,Z6030,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z753 79),Z4422,(R Z7270 u82 82),(R u79 Z753 79)⟩,⟨Z1955,(R (R Z4995 u76 76) u106 106),Z1955,Z1955⟩,⟨Z2766,Z5532,Z2766,Z2766⟩,⟨Z3641,Z6551,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3697,(R (R Z6636 u40 40) u104 104),(R u1 Z8 1)⟩,⟨Z811,Z4476,(R Z7356 u83 83),Z811⟩,⟨Z2015,(R Z5019 u76 76),Z2015,Z2015⟩,⟨(R u63 Z2824 63),Z5556,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R Z6817 u68 68),(R u65 Z239 65)⟩,⟨Z1277,(R Z4664 u106 106),Z7757,Z1277⟩,⟨Z2243,(R Z5120 u106 106),Z2243,Z2243⟩,⟨(R u127 Z3063 127),Z5709,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4100 u76 76),Z6944,(R u65 Z441 65)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z4806 u106 106),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R Z2372 u62 62),(R Z5330 u86 86),(R Z2372 u62 62),(R Z2372 u62 62)⟩,⟨(R u127 Z3263 127),Z5807,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z680,(R Z4306 u86 86),(R (R Z7145 u40 40) u104 104),Z680⟩,⟨Z1820,(R (R Z4942 u76 76) u86 86),Z1820,Z1820⟩,⟨(R u116 (R u113 Z2569 113) 116),Z5428,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3493,Z6130,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,Z6674,(R u65 Z31 65)⟩,⟨Z1023,Z4514,Z7421,Z1023⟩,⟨Z2121,(R Z5042 u76 76),Z2121,Z2121⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),Z5588,(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩⟩,⟨⟨Z284,Z3992,(R Z6859 u68 68),Z284⟩,⟨Z1308,Z4712,Z7792,Z1308⟩,⟨Z2259,Z5144,Z2259,Z2259⟩,⟨(R u63 Z3140 63),(R Z5732 u106 106),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z480,Z4142,Z7014,Z480⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4836,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5352 u86 86),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,(R Z5844 u106 106),Z3317,Z3317⟩⟩,⟨⟨(R u94 Z711 94),(R Z4344 u106 106),Z7172,(R u94 Z711 94)⟩,⟨Z1892,(R (R Z4959 u76 76) u106 106),Z1892,Z1892⟩,⟨(R u116 (R u84 Z2682 84) 116),Z5462,(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3540,(R (R (R Z6207 u40 40) u82 82) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R Z6735 u68 68),(R u65 Z70 65)⟩,⟨(R (R Z1098 u24 24) u30 30),Z4548,Z7477,(R (R Z1098 u24 24) u30 30)⟩,⟨Z2146,(R Z5080 u86 86),Z2146,Z2146⟩,⟨(R u113 Z2955 113),Z5622,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z317 15),Z4026,(R Z6884 u82 82),(R u15 Z317 15)⟩,⟨(R Z1390 u92 92),(R Z4747 u76 76),(R (R Z7823 u40 40) u104 104),(R Z1390 u92 92)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5163,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u126 Z3215 126),Z5755,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u79 Z551 79),Z4176,Z7036,(R u79 Z551 79)⟩,⟨Z1726,Z4870,Z1726,Z1726⟩,⟨Z2503,(R Z5377 u86 86),Z2503,Z2503⟩,⟨Z3357,(R (R Z5967 u68 68) u83 83),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z741 15),Z4388,(R Z7222 u82 82),(R u15 Z741 15)⟩,⟨Z1923,(R Z4981 u76 76),Z1923,Z1923⟩,⟨(R u113 Z2731 113),Z5511,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3614,Z6344,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3832,(R (R Z6762 u68 68) u82 82),(R Z165 u20 20)⟩,⟨(R u88 Z1218 88),Z4612,Z7623,(R u88 Z1218 88)⟩,⟨Z2212,Z5098,Z2212,Z2212⟩,⟨(R u126 Z3004 126),(R Z5665 u106 106),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4063 u76 76),(R Z6909 u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨Z1447,(R Z4784 u86 86),Z1447,Z1447⟩,⟨Z2344,Z5184,Z2344,Z2344⟩,⟨(R u63 Z3244 63),Z5780,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4274 u86 86),(R (R Z7075 u40 40) u104 104),(R u15 Z621 15)⟩,⟨Z1788,(R Z4906 u76 76),Z1788,Z1788⟩,⟨(R u113 Z2531 113),(R (R Z5399 u86 86) u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3434,Z6050,Z3434,Z3434⟩⟩,⟨⟨Z758,Z4432,(R (R (R Z7274 u40 40) u82 82) u104 104),Z758⟩,⟨Z1959,(R Z5000 u76 76),Z1959,Z1959⟩,⟨Z2776,Z5536,Z2776,Z2776⟩,⟨Z3647,Z6566,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,(R (R Z6645 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4484,(R Z7365 u83 83),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2025 u104 104),(R Z5024 u76 76),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2840 127),Z5562,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z261,Z3885,(R Z6842 u68 68),Z261⟩,⟨Z1286,Z4678,Z7762,Z1286⟩,⟨Z2247,Z5128,Z2247,Z2247⟩,⟨(R u28 Z3084 28),Z5714,(R u28 Z3084 28),(R u28 Z3084 28)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4110 u76 76),Z6970,(R u65 Z450 65)⟩,⟨(R u94 Z1538 94),Z4815,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2378,(R Z5335 u86 86),Z2378,Z2378⟩,⟨(R u63 Z3271 63),Z5814,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4318,(R (R Z7153 u40 40) u104 104),(R Z694 u30 30)⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z4946 u76 76) u86 86),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u113 Z2575 113),Z5441,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3500,(R (R Z6143 u40 40) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3743,Z6698,(R u1 Z36 1)⟩,⟨Z1048,Z4522,Z7448,Z1048⟩,⟨(R Z2133 u106 106),(R Z5048 u76 76),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u116 (R u88 Z2898 88) 116),Z5599,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R Z294 u86 86),Z4000,(R (R (R Z6865 u40 40) u68 68) u104 104),(R Z294 u86 86)⟩,⟨(R u94 Z1333 94),Z4724,(R (R Z7798 u40 40) u104 104),(R u94 Z1333 94)⟩,⟨Z2263,Z5149,Z2263,Z2263⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z5736 u106 106),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨Z485,Z4150,(R (R Z7018 u40 40) u104 104),Z485⟩,⟨(R u94 (R u88 Z1647 88) 94),Z4849,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5360 u86 86),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3321,(R Z5850 u106 106),Z3321,Z3321⟩⟩,⟨⟨Z715,Z4354,(R (R Z7186 u82 82) u83 83),Z715⟩,⟨Z1897,(R Z4966 u76 76),Z1897,Z1897⟩,⟨(R u116 (R u84 Z2688 84) 116),Z5470,(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3560,(R Z6218 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R Z6742 u68 68),(R u1 Z92 1)⟩,⟨(R Z1151 u24 24),Z4568,(R (R Z7590 u40 40) u104 104),(R Z1151 u24 24)⟩,⟨Z2150,(R Z5084 u86 86),Z2150,Z2150⟩,⟨Z2965,(R Z5635 u106 106),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z334 79),Z4034,Z6893,(R u79 Z334 79)⟩,⟨(R u28 Z1398 28),Z4753,(R (R Z7829 u40 40) u104 104),(R u28 Z1398 28)⟩,⟨Z2304,Z5168,Z2304,Z2304⟩,⟨(R u126 Z3220 126),Z5759,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R Z562 u76 76),Z4184,(R (R (R Z7046 u40 40) u82 82) u104 104),(R Z562 u76 76)⟩,⟨Z1750,(R Z4876 u106 106),Z1750,Z1750⟩,⟨(R u49 Z2510 49),(R Z5382 u86 86),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3376,(R Z5998 u68 68),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z745 79),Z4402,(R Z7251 u82 82),(R u79 Z745 79)⟩,⟨Z1931,(R Z4985 u76 76),Z1931,Z1931⟩,⟨(R u113 Z2739 113),Z5518,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3618,(R (R Z6423 u40 40) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3848,(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R u1 Z200 1)⟩,⟨(R u88 Z1228 88),Z4632,Z7739,(R u88 Z1228 88)⟩,⟨Z2219,Z5103,Z2219,Z2219⟩,⟨Z3018,(R Z5673 u106 106),Z3018,Z3018⟩⟩,⟨⟨(R u88 Z393 88),(R Z4072 u76 76),(R Z6915 u82 82),(R u88 Z393 88)⟩,⟨(R Z1468 u30 30),(R Z4788 u86 86),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2349,Z5190,Z2349,Z2349⟩,⟨(R u127 Z3250 127),Z5786,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4282 u86 86),(R (R Z7100 u40 40) u104 104),(R u15 Z632 15)⟩,⟨Z1797,(R Z4910 u76 76),Z1797,Z1797⟩,⟨(R u113 Z2535 113),(R Z5405 u86 86),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3454,(R (R Z6074 u40 40) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z762 15),(R Z4444 u106 106),(R Z7281 u82 82),(R u15 Z762 15)⟩,⟨Z1969,(R (R Z5005 u76 76) u106 106),Z1969,Z1969⟩,⟨(R u126 Z2781 126),Z5540,(R u126 Z2781 126),(R u126 Z2781 126)⟩,⟨Z3658,(R (R Z6576 u40 40) u104 104),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R (R Z6650 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R Z886 u20 20),Z4494,(R (R (R Z7379 u40 40) u83 83) u104 104),(R Z886 u20 20)⟩,⟨Z2083,(R (R Z5029 u76 76) u106 106),Z2083,Z2083⟩,⟨(R u127 Z2849 127),(R Z5569 u106 106),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z267,Z3934,(R Z6847 u68 68),Z267⟩,⟨(R u28 Z1291 28),Z4688,(R (R Z7769 u40 40) u104 104),(R u28 Z1291 28)⟩,⟨Z2251,Z5135,Z2251,Z2251⟩,⟨Z3100,Z5719,Z3100,Z3100⟩⟩,⟨⟨Z460,(R Z4126 u86 86),Z6996,Z460⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z4819 u106 106),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u126 Z2388 126),(R Z5340 u86 86),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z5828,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z702,Z4326,Z7158,Z702⟩,⟨Z1846,(R (R Z4950 u76 76) u86 86),Z1846,Z1846⟩,⟨(R u116 (R u113 Z2621 113) 116),Z5451,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3517,Z6152,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3749,(R Z6716 u68 68),(R u1 Z40 1)⟩,⟨(R Z1071 u86 86),Z4532,Z7459,(R Z1071 u86 86)⟩,⟨Z2138,(R Z5054 u76 76),Z2138,Z2138⟩,⟨(R u49 Z2921 49),Z5604,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z298 u86 86),Z4008,(R Z6870 u68 68),(R Z298 u86 86)⟩,⟨(R u28 Z1344 28),(R Z4737 u76 76),Z7804,(R u28 Z1344 28)⟩,⟨Z2274,Z5154,Z2274,Z2274⟩,⟨(R u127 Z3165 127),Z5743,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4158,Z7023,(R (R Z509 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4856,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2476 u40 40),(R (R Z5366 u86 86) u106 106),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3326,Z5860,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z726 15),Z4364,(R Z7194 u82 82),(R u15 Z726 15)⟩,⟨Z1905,(R Z4971 u76 76),Z1905,Z1905⟩,⟨(R u116 (R u84 Z2692 84) 116),(R Z5489 u106 106),(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,⟨Z3585,(R Z6235 u83 83),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3817,(R (R (R Z6748 u68 68) u82 82) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R u88 Z1159 88),Z4580,Z7603,(R u88 Z1159 88)⟩,⟨Z2154,Z5089,Z2154,Z2154⟩,⟨(R Z2988 u62 62),Z5650,(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R u79 Z343 79),Z4042,Z6897,(R u79 Z343 79)⟩,⟨(R u28 Z1406 28),Z4757,Z7836,(R u28 Z1406 28)⟩,⟨Z2327,(R Z5173 u106 106),Z2327,Z2327⟩,⟨(R u126 Z3224 126),(R Z5769 u106 106),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R u28 Z577 28),(R Z4259 u86 86),(R Z7052 u82 82),(R u28 Z577 28)⟩,⟨Z1761,(R Z4885 u106 106),Z1761,Z1761⟩,⟨(R u49 Z2518 49),(R Z5386 u86 86),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3393,(R Z6006 u68 68),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z749 79),Z4410,(R (R (R Z7258 u40 40) u82 82) u104 104),(R u79 Z749 79)⟩,⟨Z1941,(R Z4989 u76 76),Z1941,Z1941⟩,⟨Z2750,(R Z5525 u106 106),Z2750,Z2750⟩,⟨Z3633,(R (R Z6542 u40 40) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3860,(R Z6780 u68 68),(R u65 Z221 65)⟩,⟨Z1247,Z4640,Z7747,Z1247⟩,⟨Z2231,Z5107,Z2231,Z2231⟩,⟨(R u127 Z3045 127),(R Z5689 u106 106),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4080 u76 76),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u1 Z414 1)⟩,⟨(R u94 Z1479 94),(R Z4793 u86 86),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2355,(R Z5317 u86 86),Z2355,Z2355⟩,⟨(R u127 Z3254 127),(R Z5796 u106 106),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4290 u86 86),Z7131,(R u79 Z656 79)⟩,⟨Z1808,(R (R Z4914 u76 76) u106 106),Z1808,Z1808⟩,⟨(R u113 Z2540 113),(R Z5412 u86 86),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3460,Z6080,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z766 15),Z4456,(R Z7286 u82 82),(R u15 Z766 15)⟩,⟨(R Z1973 u104 104),(R Z5009 u76 76),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z2796 126),Z5545,(R u126 Z2796 126),(R u126 Z2796 126)⟩,⟨Z3666,Z6612,Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,(R (R Z6632 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z793 79),Z4470,(R Z7302 u83 83),(R u79 Z793 79)⟩,⟨Z1990,(R Z5015 u76 76),Z1990,Z1990⟩,⟨(R u63 Z2814 63),(R Z5552 u106 106),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R (R (R Z6811 u40 40) u68 68) u104 104),(R u65 Z233 65)⟩,⟨Z1265,(R Z4658 u106 106),(R (R Z7753 u40 40) u104 104),Z1265⟩,⟨Z2240,Z5113,Z2240,Z2240⟩,⟨(R u127 Z3057 127),Z5703,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4094 u76 76) u106 106),Z6937,(R u65 Z434 65)⟩,⟨Z1491,Z4799,Z1491,Z1491⟩,⟨Z2366,(R Z5327 u86 86),Z2366,Z2366⟩,⟨(R u127 Z3259 127),Z5803,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z669,(R Z4300 u86 86),(R (R Z7138 u40 40) u104 104),Z669⟩,⟨Z1815,(R (R Z4938 u76 76) u86 86),Z1815,Z1815⟩,⟨(R u49 Z2550 49),Z5422,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3488,(R Z6104 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,Z6668,(R u65 Z28 65)⟩,⟨(R Z938 u20 20),Z4504,Z7413,(R Z938 u20 20)⟩,⟨Z2107,(R (R Z5038 u76 76) u106 106),Z2107,Z2107⟩,⟨(R (R Z2881 u24 24) u52 52),Z5581,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z275,(R Z3986 u86 86),(R (R (R Z6856 u40 40) u68 68) u104 104),Z275⟩,⟨(R u28 Z1302 28),Z4702,(R (R Z7780 u40 40) u104 104),(R u28 Z1302 28)⟩,⟨Z2256,(R Z5141 u106 106),Z2256,Z2256⟩,⟨(R u116 Z3114 116),Z5728,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z474,Z4136,Z7007,Z474⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4826,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2401,(R Z5348 u86 86),Z2401,Z2401⟩,⟨(R u127 Z3297 127),(R Z5840 u106 106),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z708,Z4336,Z7166,Z708⟩,⟨Z1871,(R Z4956 u76 76),Z1871,Z1871⟩,⟨(R u116 Z2679 116),Z5459,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3534,(R Z6176 u82 82),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R Z6726 u68 68),(R u1 Z45 1)⟩,⟨Z1083,Z4542,(R (R Z7470 u40 40) u104 104),Z1083⟩,⟨Z2143,(R Z5077 u86 86),Z2143,Z2143⟩,⟨(R u113 Z2947 113),Z5614,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4020,(R Z6877 u68 68),(R u15 Z308 15)⟩,⟨Z1383,(R Z4743 u76 76),(R (R Z7819 u40 40) u104 104),Z1383⟩,⟨(R (R Z2291 u76 76) u106 106),Z5160,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u126 (R u94 Z3212 94) 126),Z5750,(R u126 (R u94 Z3212 94) 126),(R u126 (R u94 Z3212 94) 126)⟩⟩,⟨⟨(R u15 Z519 15),Z4170,Z7030,(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4865,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2493,(R Z5373 u86 86),Z2493,Z2493⟩,⟨Z3351,(R Z5954 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z732 15),Z4378,(R Z7201 u82 82),(R u15 Z732 15)⟩,⟨Z1919,(R Z4977 u76 76),Z1919,Z1919⟩,⟨(R u49 Z2707 49),Z5504,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3594,(R (R Z6323 u40 40) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z159,Z3829,(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),Z159⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4600,(R (R Z7614 u40 40) u104 104),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2197,Z5094,Z2197,Z2197⟩,⟨Z2995,Z5660,Z2995,Z2995⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4060 u76 76) u86 86),(R Z6904 u82 82),(R Z374 u24 24)⟩,⟨(R u28 (R Z1416 u20 20) 28),Z4764,Z7845,(R u28 (R Z1416 u20 20) 28)⟩,⟨Z2339,Z5179,Z2339,Z2339⟩,⟨(R u63 Z3237 63),Z5776,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u28 Z585 28),(R Z4268 u86 86),Z7069,(R u28 Z585 28)⟩,⟨Z1782,Z4899,Z1782,Z1782⟩,⟨(R u113 Z2528 113),(R Z5395 u86 86),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3412,(R Z6036 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z754 79),Z4424,(R Z7271 u82 82),(R u79 Z754 79)⟩,⟨Z1956,(R Z4997 u76 76),Z1956,Z1956⟩,⟨Z2769,Z5533,Z2769,Z2769⟩,⟨Z3642,Z6552,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3699,(R (R Z6638 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4478,(R Z7360 u83 83),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2019,(R Z5021 u76 76),Z2019,Z2019⟩,⟨(R u63 Z2826 63),Z5557,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z244,Z3882,(R Z6839 u68 68),Z244⟩,⟨Z1282,(R Z4666 u106 106),Z7758,Z1282⟩,⟨Z2244,Z5123,Z2244,Z2244⟩,⟨Z3068,(R Z5710 u106 106),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z446 65),(R Z4104 u76 76),Z6945,(R u65 Z446 65)⟩,⟨(R u94 Z1532 94),Z4811,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R Z2373 u62 62),(R Z5331 u86 86),(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨Z3264,Z5809,Z3264,Z3264⟩⟩,⟨⟨Z689,(R Z4308 u86 86),Z7146,Z689⟩,⟨Z1822,(R (R Z4943 u76 76) u86 86),Z1822,Z1822⟩,⟨(R u116 (R u113 Z2570 113) 116),Z5429,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3495,Z6134,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,Z6684,(R u65 Z32 65)⟩,⟨Z1025,Z4516,Z7422,Z1025⟩,⟨Z2125,(R Z5043 u76 76),Z2125,Z2125⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R Z5591 u106 106),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩⟩,⟨⟨Z286,Z3994,(R Z6861 u68 68),Z286⟩,⟨(R u94 Z1320 94),Z4714,Z7793,(R u94 Z1320 94)⟩,⟨Z2260,Z5145,Z2260,Z2260⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z5733 u106 106),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z482,Z4144,Z7015,Z482⟩,⟨Z1606,Z4840,Z1606,Z1606⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5354 u86 86),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,(R Z5845 u106 106),Z3318,Z3318⟩⟩,⟨⟨Z712,Z4348,(R (R Z7173 u82 82) u83 83),Z712⟩,⟨Z1893,(R Z4962 u76 76),Z1893,Z1893⟩,⟨(R u116 (R u84 Z2683 84) 116),Z5464,(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3542,(R (R (R Z6208 u40 40) u82 82) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3765,(R Z6738 u68 68),(R (R Z87 u68 68) u82 82)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4556,Z7479,(R (R Z1100 u24 24) u30 30)⟩,⟨Z2147,(R (R Z5081 u86 86) u106 106),Z2147,Z2147⟩,⟨(R u113 Z2956 113),Z5623,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4028,Z6886,(R u15 Z320 15)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z4748 u76 76),(R (R Z7825 u40 40) u104 104),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2295,(R Z5165 u106 106),Z2295,Z2295⟩,⟨(R u126 (R u94 Z3216 94) 126),Z5756,(R u126 (R u94 Z3216 94) 126),(R u126 (R u94 Z3216 94) 126)⟩⟩,⟨⟨(R u79 Z555 79),Z4178,(R Z7038 u82 82),(R u79 Z555 79)⟩,⟨Z1735,Z4871,Z1735,Z1735⟩,⟨(R Z2504 u104 104),(R Z5378 u86 86),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3359,(R Z5979 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z742 79),Z4392,(R Z7225 u82 82),(R u79 Z742 79)⟩,⟨Z1924,(R Z4982 u76 76),Z1924,Z1924⟩,⟨(R u113 Z2732 113),(R Z5514 u106 106),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3615,Z6346,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3842,(R (R Z6763 u68 68) u82 82),(R Z166 u20 20)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4616,Z7625,(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2214,Z5099,Z2214,Z2214⟩,⟨Z3006,Z5667,Z3006,Z3006⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4064 u76 76),(R (R (R Z6910 u40 40) u82 82) u104 104),(R (R Z378 u24 24) u40 40)⟩,⟨Z1464,(R Z4785 u86 86),Z1464,Z1464⟩,⟨Z2345,Z5185,Z2345,Z2345⟩,⟨(R u63 Z3247 63),Z5781,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4276 u86 86),Z7077,(R u15 Z622 15)⟩,⟨Z1789,(R Z4907 u76 76),Z1789,Z1789⟩,⟨(R u113 Z2532 113),(R (R Z5400 u86 86) u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3436,Z6064,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z759 15),Z4436,(R (R (R Z7276 u40 40) u82 82) u104 104),(R u15 Z759 15)⟩,⟨Z1960,(R Z5002 u76 76),Z1960,Z1960⟩,⟨(R Z2777 u62 62),Z5537,(R Z2777 u62 62),(R Z2777 u62 62)⟩,⟨Z3649,Z6568,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,(R (R Z6646 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4488 u106 106),(R Z7368 u83 83),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2027 u104 104),(R Z5025 u76 76),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2841 127),Z5564,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z262,Z3886,(R Z6843 u68 68),Z262⟩,⟨Z1287,Z4680,Z7764,Z1287⟩,⟨Z2248,Z5129,Z2248,Z2248⟩,⟨(R u28 Z3087 28),Z5715,(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4112 u76 76),Z6993,(R u65 Z452 65)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z4816,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R u126 Z2382 126),(R Z5336 u86 86),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u63 Z3272 63),(R Z5817 u106 106),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4320,(R (R Z7154 u40 40) u104 104),(R Z695 u30 30)⟩,⟨(R Z1840 u40 40),(R (R Z4947 u76 76) u86 86),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2594,(R Z5447 u106 106),Z2594,Z2594⟩,⟨Z3503,(R (R Z6144 u40 40) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3745,(R Z6713 u68 68),(R u1 Z37 1)⟩,⟨Z1064,Z4524,Z7451,Z1064⟩,⟨(R Z2134 u106 106),(R Z5049 u76 76),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u116 (R u88 Z2903 88) 116),Z5600,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨Z295,Z4002,(R (R (R Z6867 u40 40) u68 68) u104 104),Z295⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z4733 u76 76),(R (R Z7799 u40 40) u104 104),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2264,(R Z5150 u106 106),Z2264,Z2264⟩,⟨(R u127 Z3162 127),Z5739,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4152,(R (R Z7020 u40 40) u104 104),(R Z506 u76 76)⟩,⟨Z1659,Z4850,Z1659,Z1659⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5363 u86 86),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3323,Z5855,Z3323,Z3323⟩⟩,⟨⟨(R u94 Z716 94),Z4356,(R Z7189 u82 82),(R u94 Z716 94)⟩,⟨Z1899,(R Z4968 u76 76),Z1899,Z1899⟩,⟨(R u116 (R u84 Z2689 84) 116),Z5471,(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,⟨Z3561,(R Z6220 u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R Z6743 u68 68),(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),Z4572,Z7595,(R Z1153 u24 24)⟩,⟨Z2151,(R Z5085 u86 86),Z2151,Z2151⟩,⟨Z2981,(R Z5636 u106 106),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z335 79),Z4036,(R (R Z6894 u40 40) u104 104),(R u79 Z335 79)⟩,⟨(R u28 Z1400 28),Z4754,(R (R Z7832 u40 40) u104 104),(R u28 Z1400 28)⟩,⟨Z2318,Z5169,Z2318,Z2318⟩,⟨(R u126 (R u94 Z3221 94) 126),(R Z5761 u106 106),(R u126 (R u94 Z3221 94) 126),(R u126 (R u94 Z3221 94) 126)⟩⟩,⟨⟨Z567,(R Z4254 u86 86),(R Z7047 u82 82),Z567⟩,⟨Z1751,Z4878,Z1751,Z1751⟩,⟨(R u49 Z2511 49),(R (R Z5383 u86 86) u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3378,(R (R (R Z6002 u40 40) u68 68) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z746 79),Z4404,(R Z7252 u82 82),(R u79 Z746 79)⟩,⟨Z1932,(R Z4986 u76 76),Z1932,Z1932⟩,⟨(R u113 Z2743 113),Z5519,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3619,Z6434,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3849,(R (R Z6773 u68 68) u83 83),(R u1 Z201 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4634,(R (R Z7741 u40 40) u104 104),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2223,Z5104,Z2223,Z2223⟩,⟨(R u63 Z3024 63),Z5676,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4074 u76 76),(R Z6916 u82 82),(R (R Z401 u68 68) u104 104)⟩,⟨(R Z1470 u30 30),(R Z4789 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2350,(R Z5313 u86 86),Z2350,Z2350⟩,⟨(R u127 Z3251 127),Z5792,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4284 u86 86),Z7102,(R u15 Z634 15)⟩,⟨Z1798,(R Z4911 u76 76),Z1798,Z1798⟩,⟨(R u113 Z2536 113),(R Z5406 u86 86),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3455,(R (R Z6075 u40 40) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z763 15),Z4446,(R Z7282 u82 82),(R u15 Z763 15)⟩,⟨Z1970,(R Z5006 u76 76),Z1970,Z1970⟩,⟨(R u126 Z2787 126),Z5542,(R u126 Z2787 126),(R u126 Z2787 126)⟩,⟨Z3661,(R (R Z6602 u40 40) u104 104),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3721,(R (R Z6651 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R Z887 u20 20),Z4496,(R (R (R Z7381 u40 40) u83 83) u104 104),(R Z887 u20 20)⟩,⟨Z2084,(R Z5031 u76 76),Z2084,Z2084⟩,⟨(R u127 Z2850 127),(R Z5570 u106 106),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z268,(R Z3974 u76 76),(R (R (R Z6849 u40 40) u68 68) u104 104),Z268⟩,⟨(R u28 Z1292 28),Z4694,Z7774,(R u28 Z1292 28)⟩,⟨Z2252,Z5136,Z2252,Z2252⟩,⟨(R u116 Z3105 116),Z5720,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z463,(R Z4128 u86 86),Z6997,Z463⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4821,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2389,(R Z5341 u86 86),Z2389,Z2389⟩,⟨(R u127 (R u126 Z3292 126) 127),Z5829,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z704,Z4328,Z7159,Z704⟩,⟨(R u116 Z1847 116),(R Z4952 u76 76),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z5452,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3519,Z6154,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R Z6718 u68 68),(R u1 Z41 1)⟩,⟨(R Z1072 u86 86),Z4534,Z7460,(R Z1072 u86 86)⟩,⟨Z2139,(R Z5073 u86 86),Z2139,Z2139⟩,⟨(R u49 Z2932 49),Z5605,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z299 u86 86),Z4012,(R Z6872 u68 68),(R Z299 u86 86)⟩,⟨(R u28 Z1349 28),(R Z4738 u76 76),Z7810,(R u28 Z1349 28)⟩,⟨Z2276,Z5155,Z2276,Z2276⟩,⟨(R u127 Z3166 127),Z5744,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4160,Z7025,(R Z510 u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4857,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2477,(R Z5368 u86 86),Z2477,Z2477⟩,⟨Z3327,Z5863,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z727 15),Z4370,(R (R (R Z7195 u40 40) u82 82) u104 104),(R u15 Z727 15)⟩,⟨Z1906,(R (R Z4972 u76 76) u106 106),Z1906,Z1906⟩,⟨(R u116 (R u84 Z2693 84) 116),(R Z5490 u106 106),(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,⟨Z3586,(R (R (R Z6266 u40 40) u83 83) u104 104),Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z146,Z3823,(R (R Z6749 u68 68) u82 82),Z146⟩,⟨(R u88 Z1165 88),Z4584,(R (R Z7605 u40 40) u104 104),(R u88 Z1165 88)⟩,⟨Z2155,Z5090,Z2155,Z2155⟩,⟨Z2989,Z5653,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z344 79),Z4044,Z6899,(R u79 Z344 79)⟩,⟨(R u28 Z1407 28),Z4758,Z7838,(R u28 Z1407 28)⟩,⟨Z2328,(R Z5174 u106 106),Z2328,Z2328⟩,⟨(R u63 Z3232 63),(R Z5770 u106 106),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u28 Z579 28),(R Z4260 u86 86),(R Z7058 u83 83),(R u28 Z579 28)⟩,⟨(R Z1762 u106 106),(R Z4886 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2524 49),(R Z5387 u86 86),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3394,(R Z6012 u68 68),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z750 79),Z4412,(R Z7263 u82 82),(R u79 Z750 79)⟩,⟨Z1942,(R Z4991 u76 76),Z1942,Z1942⟩,⟨Z2753,Z5528,Z2753,Z2753⟩,⟨Z3635,(R (R Z6543 u40 40) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3861,(R Z6783 u68 68),(R u65 Z225 65)⟩,⟨Z1257,Z4644,(R (R Z7748 u40 40) u104 104),Z1257⟩,⟨Z2235,(R Z5108 u106 106),Z2235,Z2235⟩,⟨(R u127 Z3049 127),(R Z5690 u106 106),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4084 u76 76),(R Z6927 u83 83),(R u1 Z415 1)⟩,⟨(R u94 Z1480 94),(R Z4794 u86 86),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2357,(R (R Z5320 u86 86) u106 106),Z2357,Z2357⟩,⟨(R u127 Z3255 127),(R Z5797 u106 106),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4292 u86 86),Z7132,(R u79 Z657 79)⟩,⟨Z1809,(R Z4917 u76 76),Z1809,Z1809⟩,⟨(R u49 Z2546 49),(R Z5413 u86 86),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3462,Z6084,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z767 15),Z4458,(R Z7292 u82 82),(R u15 Z767 15)⟩,⟨(R Z1974 u104 104),(R Z5010 u76 76),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2802 u86 86),Z5546,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3670,Z6614,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3686,(R (R Z6634 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u79 Z794 79),Z4472,(R Z7305 u83 83),(R u79 Z794 79)⟩,⟨(R Z2001 u40 40),(R Z5017 u76 76),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2815 63),Z5554,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3875,(R Z6813 u68 68),(R u65 Z237 65)⟩,⟨Z1273,(R Z4660 u106 106),Z7754,Z1273⟩,⟨Z2241,Z5116,Z2241,Z2241⟩,⟨(R u127 Z3061 127),Z5705,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4096 u76 76) u106 106),(R (R Z6939 u40 40) u104 104),(R u65 Z437 65)⟩,⟨Z1499,Z4801,Z1499,Z1499⟩,⟨(R Z2369 u62 62),(R Z5328 u86 86),(R Z2369 u62 62),(R Z2369 u62 62)⟩,⟨(R u127 Z3260 127),Z5804,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z671,(R Z4302 u86 86),Z7140,Z671⟩,⟨Z1817,(R (R Z4939 u76 76) u86 86),Z1817,Z1817⟩,⟨(R u49 Z2551 49),(R Z5424 u106 106),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3489,Z6110,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,Z6670,(R u65 Z29 65)⟩,⟨(R Z940 u20 20),Z4506,Z7414,(R Z940 u20 20)⟩,⟨Z2108,(R (R Z5039 u76 76) u106 106),Z2108,Z2108⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),Z5582,(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩⟩,⟨⟨Z277,(R Z3988 u86 86),(R Z6857 u68 68),Z277⟩,⟨(R u28 Z1303 28),Z4704,(R (R Z7781 u40 40) u104 104),(R u28 Z1303 28)⟩,⟨Z2257,Z5142,Z2257,Z2257⟩,⟨(R Z3120 u92 92),Z5729,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z475,Z4138,(R (R Z7009 u40 40) u104 104),Z475⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4827,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5349 u86 86),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3298 127),(R Z5841 u106 106),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4340,Z7168,(R u94 Z709 94)⟩,⟨Z1873,(R Z4957 u76 76),Z1873,Z1873⟩,⟨(R u116 (R u84 Z2680 84) 116),Z5460,(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3536,(R Z6204 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R Z6729 u68 68),(R u65 Z66 65)⟩,⟨Z1086,Z4544,(R (R Z7472 u40 40) u104 104),Z1086⟩,⟨Z2144,(R Z5078 u86 86),Z2144,Z2144⟩,⟨(R u113 Z2952 113),Z5615,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4022 u106 106),(R Z6879 u68 68),(R u15 Z309 15)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z4744 u76 76) u106 106),(R (R Z7821 u40 40) u104 104),(R (R Z1388 u83 83) u92 92)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5161,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u126 (R u94 Z3213 94) 126),Z5753,(R u126 (R u94 Z3213 94) 126),(R u126 (R u94 Z3213 94) 126)⟩⟩,⟨⟨(R u15 Z531 15),Z4172,Z7032,(R u15 Z531 15)⟩,⟨Z1712,Z4866,Z1712,Z1712⟩,⟨(R Z2501 u104 104),(R (R Z5375 u86 86) u106 106),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3352,(R Z5959 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z735 15),Z4384,(R Z7217 u82 82),(R u15 Z735 15)⟩,⟨Z1920,(R Z4979 u76 76),Z1920,Z1920⟩,⟨(R u49 Z2719 49),Z5506,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3595,(R (R Z6324 u40 40) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3830,(R (R Z6758 u68 68) u82 82),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4604,(R (R Z7616 u40 40) u104 104),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2198,(R Z5095 u106 106),Z2198,Z2198⟩,⟨(R u126 Z2998 126),Z5661,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4061 u76 76),(R Z6907 u82 82),(R Z375 u40 40)⟩,⟨(R u28 (R Z1418 u20 20) 28),Z4765,Z7848,(R u28 (R Z1418 u20 20) 28)⟩,⟨Z2342,Z5180,Z2342,Z2342⟩,⟨(R u63 Z3238 63),Z5777,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z587,(R Z4270 u86 86),Z7072,Z587⟩,⟨Z1786,Z4901,Z1786,Z1786⟩,⟨(R u113 Z2529 113),(R (R Z5397 u86 86) u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3417,Z6043,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z755 79),Z4426,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u79 Z755 79)⟩,⟨Z1957,(R Z4998 u76 76),Z1957,Z1957⟩,⟨(R Z2774 u62 62),Z5534,(R Z2774 u62 62),(R Z2774 u62 62)⟩,⟨Z3644,Z6562,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3701,(R (R Z6639 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4480,(R Z7361 u83 83),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2022,(R (R Z5022 u76 76) u106 106),Z2022,Z2022⟩,⟨(R u127 Z2834 127),(R Z5559 u106 106),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z247,Z3883,(R Z6840 u68 68),Z247⟩,⟨Z1283,(R Z4668 u106 106),Z7759,Z1283⟩,⟨Z2245,Z5125,Z2245,Z2245⟩,⟨Z3071,Z5711,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z447 65),(R Z4106 u76 76),(R (R Z6964 u40 40) u104 104),(R u65 Z447 65)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z4813,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2376,(R (R Z5333 u86 86) u106 106),Z2376,Z2376⟩,⟨(R u63 Z3269 63),Z5811,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4314,Z7150,(R Z692 u30 30)⟩,⟨Z1827,(R (R Z4944 u76 76) u86 86),Z1827,Z1827⟩,⟨(R u113 Z2572 113),Z5432,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3496,Z6138,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,Z6688,(R u65 Z34 65)⟩,⟨Z1045,Z4518,Z7444,Z1045⟩,⟨(R Z2130 u106 106),(R Z5044 u76 76),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u116 Z2886 116),Z5594,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z288,Z3996,(R (R (R Z6863 u40 40) u68 68) u104 104),Z288⟩,⟨(R u94 Z1321 94),Z4716,Z7796,(R u94 Z1321 94)⟩,⟨Z2261,Z5146,Z2261,Z2261⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z5734 u106 106),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z483,Z4146,(R (R Z7016 u40 40) u104 104),Z483⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z4842 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5356 u86 86) u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3319,(R Z5847 u106 106),Z3319,Z3319⟩⟩,⟨⟨(R u94 Z713 94),Z4350,(R (R Z7179 u82 82) u83 83),(R u94 Z713 94)⟩,⟨Z1894,(R Z4963 u76 76),Z1894,Z1894⟩,⟨(R u116 (R u84 Z2686 84) 116),(R Z5466 u106 106),(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨Z3553,(R Z6212 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z88,Z3767,(R Z6740 u68 68),Z88⟩,⟨(R (R Z1102 u24 24) u30 30),Z4560,Z7481,(R (R Z1102 u24 24) u30 30)⟩,⟨Z2148,(R Z5082 u86 86),Z2148,Z2148⟩,⟨(R u113 Z2958 113),Z5630,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4030,Z6888,(R u79 Z328 79)⟩,⟨(R u28 Z1395 28),(R Z4749 u76 76),(R (R Z7826 u40 40) u104 104),(R u28 Z1395 28)⟩,⟨Z2300,Z5166,Z2300,Z2300⟩,⟨(R u126 (R u94 Z3218 94) 126),Z5757,(R u126 (R u94 Z3218 94) 126),(R u126 (R u94 Z3218 94) 126)⟩⟩,⟨⟨(R u79 Z556 79),Z4180,(R Z7040 u82 82),(R u79 Z556 79)⟩,⟨Z1736,Z4873,Z1736,Z1736⟩,⟨(R Z2505 u104 104),(R Z5379 u86 86),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3372,(R Z5990 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z743 79),(R Z4394 u106 106),(R Z7249 u82 82),(R u79 Z743 79)⟩,⟨Z1929,(R Z4983 u76 76),Z1929,Z1929⟩,⟨(R u113 Z2733 113),Z5515,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3616,Z6410,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3843,(R (R Z6764 u68 68) u83 83),(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4624 u106 106),Z7626,(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2217,Z5100,Z2217,Z2217⟩,⟨(R u126 Z3009 126),Z5668,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4068 u76 76),(R Z6911 u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨Z1465,(R Z4786 u86 86),Z1465,Z1465⟩,⟨Z2347,Z5187,Z2347,Z2347⟩,⟨(R u127 Z3248 127),Z5783,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4278 u86 86),Z7080,(R u15 Z630 15)⟩,⟨Z1791,(R Z4908 u76 76),Z1791,Z1791⟩,⟨(R u113 Z2533 113),(R (R Z5401 u86 86) u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3451,Z6072,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z760 15),Z4440,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u15 Z760 15)⟩,⟨Z1967,(R Z5003 u76 76),Z1967,Z1967⟩,⟨(R Z2778 u62 62),Z5538,(R Z2778 u62 62),(R Z2778 u62 62)⟩,⟨Z3651,(R (R Z6574 u40 40) u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R (R Z6647 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4490,(R (R (R Z7377 u40 40) u83 83) u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2028 u104 104),(R Z5026 u76 76),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2846 127),(R Z5567 u106 106),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z263,Z3895,(R Z6844 u68 68),Z263⟩,⟨Z1288,Z4684,Z7765,Z1288⟩,⟨Z2249,(R Z5131 u106 106),Z2249,Z2249⟩,⟨(R Z3092 u52 52),Z5717,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z455,(R Z4114 u76 76),(R (R Z6994 u40 40) u104 104),Z455⟩,⟨(R u126 (R u94 Z1542 94) 126),Z4817,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2383,(R Z5337 u86 86),Z2383,Z2383⟩,⟨(R u63 Z3273 63),(R Z5818 u106 106),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4322,(R (R Z7156 u40 40) u104 104),(R Z696 u30 30)⟩,⟨(R (R Z1843 u40 40) u52 52),(R (R Z4948 u76 76) u86 86),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u49 Z2607 49),Z5449,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3505,Z6146,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3746,(R (R Z6714 u68 68) u82 82),(R u1 Z38 1)⟩,⟨Z1065,(R Z4526 u106 106),(R (R Z7454 u40 40) u104 104),Z1065⟩,⟨Z2135,(R Z5051 u76 76),Z2135,Z2135⟩,⟨Z2912,(R Z5601 u106 106),Z2912,Z2912⟩⟩,⟨⟨(R Z296 u86 86),Z4004,(R (R (R Z6868 u40 40) u68 68) u104 104),(R Z296 u86 86)⟩,⟨Z1341,(R (R Z4735 u76 76) u86 86),(R (R Z7801 u40 40) u104 104),Z1341⟩,⟨Z2265,Z5152,Z2265,Z2265⟩,⟨(R u127 Z3163 127),Z5740,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4154,(R (R Z7021 u40 40) u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4852 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2454,(R Z5364 u86 86),Z2454,Z2454⟩,⟨Z3324,Z5857,Z3324,Z3324⟩⟩,⟨⟨(R u94 Z717 94),Z4360,(R Z7192 u82 82),(R u94 Z717 94)⟩,⟨Z1900,(R Z4969 u76 76),Z1900,Z1900⟩,⟨(R u116 Z2690 116),Z5478,(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3581,(R Z6228 u82 82),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R Z6744 u68 68),(R u65 Z127 65)⟩,⟨(R Z1154 u24 24),Z4576,Z7596,(R Z1154 u24 24)⟩,⟨Z2152,(R Z5086 u86 86),Z2152,Z2152⟩,⟨(R Z2986 u62 62),Z5647,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u79 Z340 79),Z4038,Z6895,(R u79 Z340 79)⟩,⟨(R u28 Z1401 28),Z4755,Z7833,(R u28 Z1401 28)⟩,⟨Z2319,Z5170,Z2319,Z2319⟩,⟨(R u126 (R u94 Z3222 94) 126),Z5765,(R u126 (R u94 Z3222 94) 126),(R u126 (R u94 Z3222 94) 126)⟩⟩,⟨⟨(R u28 Z568 28),(R Z4256 u86 86),(R Z7048 u82 82),(R u28 Z568 28)⟩,⟨(R Z1759 u106 106),Z4879,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2514 49),(R Z5384 u86 86),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3380,(R (R (R Z6003 u40 40) u68 68) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z747 79),Z4406,(R Z7255 u82 82),(R u79 Z747 79)⟩,⟨Z1933,(R Z4987 u76 76),Z1933,Z1933⟩,⟨(R u113 Z2744 113),Z5521,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3620,Z6446,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3854,(R (R Z6774 u68 68) u83 83),(R u1 Z211 1)⟩,⟨Z1235,Z4636,Z7744,Z1235⟩,⟨Z2224,Z5105,Z2224,Z2224⟩,⟨(R u63 Z3025 63),Z5678,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,(R Z4076 u76 76),(R Z6917 u83 83),Z406⟩,⟨(R Z1471 u30 30),(R Z4790 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2352,(R Z5315 u86 86),Z2352,Z2352⟩,⟨(R u127 Z3252 127),Z5793,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4286 u86 86) u106 106),Z7129,(R u79 Z646 79)⟩,⟨Z1799,(R Z4912 u76 76),Z1799,Z1799⟩,⟨(R u113 Z2537 113),(R Z5408 u86 86),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3456,(R (R Z6076 u40 40) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z764 15),Z4448,(R Z7283 u82 82),(R u15 Z764 15)⟩,⟨(R Z1971 u104 104),(R Z5007 u76 76),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z2790 126),Z5543,(R u126 Z2790 126),(R u126 Z2790 126)⟩,⟨Z3663,(R (R Z6603 u40 40) u104 104),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R (R Z6652 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R Z888 u20 20),Z4498,(R (R (R Z7382 u40 40) u83 83) u104 104),(R Z888 u20 20)⟩,⟨Z2087,(R Z5034 u76 76),Z2087,Z2087⟩,⟨(R u127 Z2852 127),Z5573,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z270,(R Z3976 u76 76),(R Z6850 u68 68),Z270⟩,⟨Z1296,Z4696,(R (R Z7776 u40 40) u104 104),Z1296⟩,⟨Z2253,Z5138,Z2253,Z2253⟩,⟨(R u116 Z3108 116),Z5721,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z466,Z4130,Z6999,Z466⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4822,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u126 Z2390 126),(R Z5342 u86 86),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z5832,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4330,Z7162,(R u94 Z705 94)⟩,⟨(R u116 Z1852 116),(R Z4953 u76 76),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z5454,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3527,Z6162,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R Z6721 u68 68),(R u1 Z42 1)⟩,⟨(R Z1074 u86 86),Z4536,Z7467,(R Z1074 u86 86)⟩,⟨Z2140,(R Z5074 u86 86),Z2140,Z2140⟩,⟨(R u113 Z2940 113),Z5606,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,Z4014,(R Z6873 u68 68),Z300⟩,⟨(R u28 Z1350 28),(R Z4740 u76 76),Z7813,(R u28 Z1350 28)⟩,⟨Z2285,Z5157,Z2285,Z2285⟩,⟨(R u126 Z3208 126),Z5745,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4162 u106 106),Z7026,(R (R Z511 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4859,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2478 u40 40),(R Z5369 u86 86),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3328,Z5864,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z728 15),Z4372,(R Z7196 u82 82),(R u15 Z728 15)⟩,⟨Z1907,(R Z4973 u76 76),Z1907,Z1907⟩,⟨(R u116 Z2694 116),(R Z5491 u106 106),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3589,(R (R (R Z6267 u40 40) u83 83) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z152,Z3826,(R (R Z6751 u68 68) u82 82),Z152⟩,⟨Z1171,Z4590,Z7607,Z1171⟩,⟨Z2156,Z5091,Z2156,Z2156⟩,⟨(R Z2990 u62 62),Z5654,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4052 u76 76),Z6900,(R u79 Z346 79)⟩,⟨(R u28 Z1410 28),Z4759,Z7839,(R u28 Z1410 28)⟩,⟨Z2329,(R Z5175 u106 106),Z2329,Z2329⟩,⟨(R u63 Z3233 63),(R Z5771 u106 106),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z580,(R Z4262 u86 86),(R (R (R Z7061 u40 40) u83 83) u104 104),Z580⟩,⟨(R Z1763 u106 106),(R Z4887 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2525 113),(R Z5388 u86 86),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3395,(R Z6014 u68 68),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z751 79),Z4414,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u79 Z751 79)⟩,⟨Z1943,(R Z4992 u76 76),Z1943,Z1943⟩,⟨Z2757,Z5529,Z2757,Z2757⟩,⟨Z3637,(R (R Z6544 u40 40) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3862,(R (R (R Z6786 u40 40) u68 68) u104 104),(R u65 Z226 65)⟩,⟨Z1259,(R Z4652 u106 106),(R (R Z7749 u40 40) u104 104),Z1259⟩,⟨Z2236,Z5110,Z2236,Z2236⟩,⟨(R u127 Z3050 127),(R Z5691 u106 106),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4086 u76 76),(R Z6930 u83 83),(R u1 Z420 1)⟩,⟨(R u94 Z1481 94),(R Z4795 u86 86),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2359,(R Z5323 u86 86),Z2359,Z2359⟩,⟨(R u127 Z3256 127),(R Z5798 u106 106),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4294 u86 86),Z7133,(R u79 Z658 79)⟩,⟨Z1812,(R Z4918 u76 76),Z1812,Z1812⟩,⟨(R u49 Z2547 49),(R Z5415 u86 86),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3464,Z6086,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z768 15),Z4460,(R Z7294 u83 83),(R u15 Z768 15)⟩,⟨Z1975,(R Z5012 u76 76),Z1975,Z1975⟩,⟨Z2806,Z5547,Z2806,Z2806⟩,⟨Z3680,Z6624,Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36851 ok36851)
