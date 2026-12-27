import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s12903 : Store4 := (node (node (node (node (node (lf 57349) (lf 14765629636) (lf 3244301) (lf 13825065024)) (node (lf 14429659287) (lf 53332555816989) (lf 3178861) (lf 138553095848026)) (node (lf 6509830173) (lf 1639371844329750628) (lf 123158724870160) (lf 3758194696)) (node (lf 4362575901) (lf 16980599019) (lf 13691486236) (lf 4026990630))) (node (node (lf 4765048839) (lf 184724396556304) (lf 3424565) (lf 13691846768)) (node (lf 87971199107220) (lf 1135030266232406172) (lf 3383707) (lf 12818645000)) (node (lf 102266796662930) (lf 16846332147) (lf 136347495825424) (lf 120952453529608)) (node (lf 581699) (lf 141304224719069) (lf 15033172014) (lf 6979813418))) (node (node (lf 1206973497100812292) (lf 9076798002144061472918) (lf 3342661) (lf 123158725001312)) (node (lf 14698111115) (lf 9445746397716005191840) (lf 83570400100368) (lf 882810540257738772)) (node (lf 30239992635415) (lf 8121147479) (lf 83570400428056) (lf 97863514603532)) (node (lf 12027736546106338197510) (lf 2105567) (lf 13691699254) (lf 972888576092618808))) (node (node (lf 7748434236364146507923) (lf 136904298930329) (lf 3211609) (lf 136353133035632)) (node (lf 778273) (lf 1892455) (lf 102262098051088) (lf 12818677816)) (node (lf 8120639513) (lf 113643749955258445950812216) (lf 8265123213309972791320) (lf 1098959680723828756)) (node (lf 1663051) (lf 8658034753) (lf 138550948364346) (lf 1098999263142838332)))) (node (node (node (lf 1138823) (lf 113813078204559) (lf 3424537) (lf 917568)) (node (lf 14429642887) (lf 123709890977997) (lf 3342701) (lf 16643981424)) (node (lf 6509830161) (lf 7584210991) (lf 1671184) (lf 3758407688)) (node (lf 532543) (lf 16846250203) (lf 10469900316) (lf 108856349261862))) (node (node (lf 9739988966106397196292) (lf 133605361377491) (lf 3440955) (lf 113263120351310)) (node (lf 118757994471572) (lf 778327) (lf 1638595) (lf 134148203995144)) (node (lf 4094107699) (lf 16846315699) (lf 900819991233216536) (lf 107756703416328)) (node (lf 1630403) (lf 140754468946140) (lf 136347495825454) (lf 107756703416376))) (node (node (lf 3154255887) (lf 53332287348761) (lf 3162443) (lf 113263388786766)) (node (lf 51131384569869) (lf 876647) (lf 10469212176) (lf 12818251814)) (node (lf 104465887019158) (lf 16712130791) (lf 13423018008) (lf 108856349229068)) (node (lf 113812943986823) (lf 2056383) (lf 1116992771199991862) (lf 120953259130936))) (node (node (lf 86321931657363) (lf 1117015867454570648) (lf 3318163) (lf 123159127523406)) (node (lf 1319067) (lf 16577781959) (lf 13690732560) (lf 12818677820)) (node (lf 67623924949035) (lf 1153058410315284696) (lf 837755296893321244) (lf 1098959680723943444)) (node (lf 129206509478091) (lf 17249050849) (lf 1135009369001164858) (lf 134148204101736)))) (node (node (node (lf 872488965) (lf 999912930287337614) (lf 3440927) (lf 123152819290176)) (node (lf 48929945329673) (lf 121510733389981) (lf 3449251) (lf 1008926170815397978)) (node (lf 15100813465) (lf 131407344877774) (lf 136353133035536) (lf 97860293378056)) (node (lf 1564859) (lf 68727732084845) (lf 12214255662) (lf 97860293378090))) (node (node (lf 1188963496839159814) (lf 103366625961301253300994070) (lf 3440961) (lf 1638512)) (node (lf 6107389979) (lf 1827031) (lf 917571) (lf 12818251788)) (node (lf 7852236851) (lf 68727597867123) (lf 9150404799263056248856) (lf 7248248840)) (node (lf 178127595151426) (lf 1056887) (lf 1008906378532094006) (lf 120952453562424))) (node (node (lf 1140973581) (lf 123709622509769) (lf 3211601) (lf 16644669560)) (node (lf 121506572230805) (lf 1990891) (lf 376848) (lf 12818251818)) (node (lf 4362543159) (lf 16577880247) (lf 13691453464) (lf 7248216076)) (node (lf 127007486173319) (lf 9445859000902036996286) (lf 102262098100282) (lf 134148204068920))) (node (node (lf 10470228117) (lf 104576584825608357357895706) (lf 3162467) (lf 8265123242996786741326)) (node (lf 1269911) (lf 1621361843598311524) (lf 123151745286160) (lf 108858899685446)) (node (lf 1126004372998078618) (lf 140754200461528) (lf 837755300114546716) (lf 81370840268820)) (node (lf 129206509461643) (lf 3219847) (lf 13422690368) (lf 129206509461643)))) (node (node (node (lf 4630618117) (lf 6510206993) (lf 3162411) (lf 138546787516480)) (node (lf 84628054252200188107210772) (lf 139103322218653) (lf 3219847) (lf 12818137096)) (node (lf 10994736881380117200906) (lf 7584194665) (lf 15033171984) (lf 107756703383560)) (node (lf 96718788228421268288241696) (lf 68726792364093) (lf 1671214) (lf 6979780650))) (node (node (lf 5033517067) (lf 135804116164807) (lf 3178821) (lf 117661166862422)) (node (lf 14698127515) (lf 106390194929471084095537184) (lf 112160386777104) (lf 7248535564)) (node (lf 7852204053) (lf 138555110105330) (lf 109961363849240) (lf 81370839941132)) (node (lf 13423386818) (lf 115457138689183988937637950) (lf 13423263798) (lf 972885277557686328))) (node (node (lf 10403094675) (lf 119311441666201) (lf 3162451) (lf 117661435297878)) (node (lf 990879889489084564) (lf 7047258181) (lf 100063074762768) (lf 105015306682418)) (node (lf 66524816023607) (lf 2039929) (lf 119856968712216) (lf 134148204068876)) (node (lf 119310502125765) (lf 8658067553) (lf 13691732026) (lf 990902974870536252))) (node (node (lf 5838921751) (lf 9224371956933029609626) (lf 3211625) (lf 136353804124246)) (node (lf 8191210140627507527822) (lf 7181262891) (lf 13691846672) (lf 12818677864)) (node (lf 68723839311931) (lf 8389615707) (lf 1008892084880932892) (lf 9002983966861419020308)) (node (lf 120960038027460) (lf 3227913) (lf 123158993305664) (lf 120960038027460))))) (node (node (node (node (lf 90117) (lf 1695823) (lf 3293453) (lf 14362001472)) (node (lf 12282159251) (lf 68725718605853) (lf 3195245) (lf 15033303136)) (node (lf 2214797329) (lf 1639378441600868458) (lf 13422690320) (lf 81367618715656)) (node (lf 8389140541) (lf 16980599003) (lf 113260167282716) (lf 111055640920102))) (node (node (lf 13355835527) (lf 184725470298128) (lf 3359031) (lf 13826064462)) (node (lf 972865490711134356) (lf 1826911) (lf 3506559) (lf 12818677768)) (node (lf 133053390700723) (lf 16443662547) (lf 702645109048705048) (lf 6979780616)) (node (lf 614467) (lf 1153060609606975708) (lf 917550) (lf 882803388063383602))) (node (node (lf 1206980094371930122) (lf 9076798001593970114710) (lf 3162439) (lf 138551887888496)) (node (lf 14698373275) (lf 1153045214564941984) (lf 1116976278524854288) (lf 105013293416468)) (node (lf 65424633258023) (lf 8121147447) (lf 1116976278525181976) (lf 1098976173398310924)) (node (lf 12027736550504384708614) (lf 2105535) (lf 123157516910646) (lf 990910671452045368))) (node (node (lf 1220629) (lf 136903761928345) (lf 3227993) (lf 138552156323952)) (node (lf 221207) (lf 7047274567) (lf 1116994970222805008) (lf 134148203995192)) (node (lf 66524816023577) (lf 113643749955258445145505848) (lf 9150593950447406153752) (lf 81367887446036)) (node (lf 12175328519692063694914) (lf 8657969217) (lf 9150593969139103825978) (lf 107759388131396)))) (node (node (node (lf 1204359) (lf 131405532717199) (lf 3490073) (lf 16643981376)) (node (lf 14429905047) (lf 139103322218715) (lf 3252619) (lf 16912449648)) (node (lf 6510092321) (lf 7449960527) (lf 117661435084816) (lf 4026843144)) (node (lf 516155) (lf 16846250171) (lf 138548935098396) (lf 120952453562406))) (node (node (lf 9739988966106397196292) (lf 1089988771729391762) (lf 3350935) (lf 14362935382)) (node (lf 1269787) (lf 778319) (lf 1671363) (lf 105013292728332)) (node (lf 3825623061) (lf 16309182643) (lf 100065759117336) (lf 118753161871368)) (node (lf 1663171) (lf 139105000128732) (lf 109963377115190) (lf 108856349261880))) (node (node (lf 13892706443) (lf 66526426882073) (lf 3195211) (lf 14362968150)) (node (lf 85837127663781805736280084) (lf 106994141370981130044981282) (lf 1008892084880637968) (lf 12818284582)) (node (lf 135252682399922) (lf 16712130775) (lf 963880281621315608) (lf 118753161838604)) (node (lf 127008023060679) (lf 2023663) (lf 109963645550650) (lf 120953527566392))) (node (node (lf 85772108734610) (lf 1117015867454455960) (lf 3440993) (lf 13825343566)) (node (lf 1319063) (lf 135255904018630) (lf 113254932676624) (lf 107759388057668)) (node (lf 94905178124558541550665754) (lf 140754200477940) (lf 900822190524940316) (lf 882786895388966932)) (node (lf 113813212455051) (lf 17249018081) (lf 13691846720) (lf 113813212455051)))) (node (node (node (lf 1409359877) (lf 1071978770998050958) (lf 3490079) (lf 1117015860944044096)) (node (lf 48932092846101) (lf 139103053766813) (lf 3506553) (lf 9150593986731289870426)) (node (lf 319523) (lf 62129856946281) (lf 13825064976) (lf 972875381952888840)) (node (lf 1564855) (lf 68727329366109) (lf 12482723886) (lf 4026990634))) (node (node (lf 1188963496839159812) (lf 103367511432038939215052822) (lf 3506497) (lf 16644636792)) (node (lf 10537361555) (lf 1827023) (lf 702645106632753168) (lf 12818284556)) (node (lf 7852154901) (lf 8389599349) (lf 837753097870065688) (lf 118754235842568)) (node (lf 178125514752004) (lf 1056863) (lf 100063074844726) (lf 6979813432))) (node (node (lf 1140957193) (lf 136904298930391) (lf 3244369) (lf 16913105020)) (node (lf 121506840682645) (lf 133056612319426) (lf 100059853537296) (lf 12818645034)) (node (lf 3825655833) (lf 16577781975) (lf 1117004867975446552) (lf 134148203675660)) (node (lf 8486430125394151096454) (lf 2105473) (lf 13423296570) (lf 134148204101688))) (node (node (lf 1237015) (lf 138003407855819) (lf 3195235) (lf 119861129461846)) (node (lf 1269903) (lf 1621361844068098148) (lf 7516717072) (lf 1098989367538212938)) (node (lf 137451705688218) (lf 2056315) (lf 9297996768450533867548) (lf 81371108704276)) (node (lf 8634058123378647646346) (lf 3227907) (lf 136352864600128) (lf 8634058123378647646346)))) (node (node (node (lf 1543577607) (lf 7583948817) (lf 3244331) (lf 1671368)) (node (lf 84628054252200188107210760) (lf 139103053652125) (lf 3391869) (lf 105015306240008)) (node (lf 11142328850567594852366) (lf 1990771) (lf 917520) (lf 108856349229064)) (node (lf 11806492703664705601568) (lf 114852675792889672658288700) (lf 13825065006) (lf 7248216106))) (node (node (lf 13624270987) (lf 9076798002144061571270) (lf 3195205) (lf 1117010368754810966)) (node (lf 12550627475) (lf 141302345474265) (lf 927825091356721168) (lf 134153237331980)) (node (lf 7852236821) (lf 16645005554) (lf 112160387104792) (lf 1098959680723648524)) (node (lf 13691822274) (lf 2105595) (lf 963880283634581558) (lf 107759119401016))) (node (node (lf 12013707411) (lf 136903762043033) (lf 3359063) (lf 1008926176989413466)) (node (lf 120957017759898) (lf 7852630117) (lf 1116992771199516688) (lf 12818284600)) (node (lf 66524279136281) (lf 66528306077785) (lf 123155503644696) (lf 81367618863124)) (node (lf 13490503876) (lf 8658067521) (lf 113262180548666) (lf 990910671452045372))) (node (node (lf 10268893331) (lf 9224371956382669815962) (lf 3228009) (lf 123159932829786)) (node (lf 2214830105) (lf 137454927306954) (lf 113263120072720) (lf 134153237332072)) (node (lf 4094124061) (lf 8389615675) (lf 85769423683612) (lf 1098959680724336660)) (node (lf 13758972100) (lf 3293449) (lf 13691125824) (lf 13758972100))))) (node (node (node (node (lf 90119) (lf 5302214727) (lf 3326221) (lf 14630469696)) (node (lf 14429642899) (lf 68725987057693) (lf 3244397) (lf 136354475212896)) (node (lf 4362346521) (lf 1639378441399517284) (lf 136352864600080) (lf 81367887151112)) (node (lf 68723839311901) (lf 16980598971) (lf 119857237147676) (lf 120952453529638))) (node (node (lf 13355901063) (lf 1728595) (lf 3424567) (lf 981897981886939214)) (node (lf 118757524684948) (lf 794719) (lf 3539327) (lf 7248535560)) (node (lf 133053122240658) (lf 16443662515) (lf 10200924184) (lf 7248216072)) (node (lf 680003) (lf 140754468946164) (lf 16643981358) (lf 1098976173398753330))) (node (node (lf 1206980094170578948) (lf 1777753) (lf 3211591) (lf 13826097230)) (node (lf 1286173) (lf 1153045214564909216) (lf 837755296490422288) (lf 1098959680724262932)) (node (lf 93696104730989123407855638) (lf 7986667575) (lf 1134990677303099416) (lf 4026990604)) (node (lf 118211393167559) (lf 2056439) (lf 12214730806) (lf 118754235842616))) (node (node (lf 1677893651) (lf 1117015867454570696) (lf 3490139) (lf 117661569302606)) (node (lf 221199) (lf 7047274535) (lf 1135009369000722448) (lf 107764957872188)) (node (lf 33539064487979) (lf 136905775554777) (lf 1116976278525575192) (lf 81370840236052)) (node (lf 12175328513094792527882) (lf 8657838145) (lf 9298167921729048674362) (lf 1098986069003403332)))) (node (node (node (lf 1204363) (lf 131405532684431) (lf 3490077) (lf 16912449600)) (node (lf 1253401) (lf 123709890977949) (lf 3375481) (lf 8265123247394833252438)) (node (lf 10805813401) (lf 16040943823) (lf 123158993305616) (lf 4026875912)) (node (lf 516151) (lf 16846119099) (lf 9298167905236374257692) (lf 6979813414))) (node (node (lf 1188959098322862084) (lf 1089990970752647314) (lf 3375425) (lf 14631370842)) (node (lf 3959660571) (lf 1843423) (lf 15033983072) (lf 12818137100)) (node (lf 7852204083) (lf 9224480056519836713138) (lf 8264961083723387158552) (lf 120952453562376)) (node (lf 1728707) (lf 140754468896988) (lf 112162400370742) (lf 111055640952888))) (node (node (lf 13892706439) (lf 66526963769369) (lf 3244363) (lf 15034056800)) (node (lf 85837127663781805736280076) (lf 1925351) (lf 1134992876326060048) (lf 134153237332006)) (node (lf 1107989974220161174) (lf 16712130743) (lf 1008916277895102488) (lf 120952453529612)) (node (lf 127008023109831) (lf 2023615) (lf 12482773050) (lf 1098999263142838328))) (node (node (lf 10201768082) (lf 104575551798932480008470554) (lf 3490145) (lf 138552290541646)) (node (lf 1319055) (lf 66528037642341) (lf 524304) (lf 1098986074036666436)) (node (lf 104466155454618) (lf 136905708437720) (lf 102265050841116) (lf 891794094777925652)) (node (lf 129207314784459) (lf 3162371) (lf 1638464) (lf 129207314784459)))) (node (node (node (lf 4630585349) (lf 1071978770998018190) (lf 3162407) (lf 1135030259721961536)) (node (lf 48932092846089) (lf 139103322218701) (lf 3539321) (lf 1117012562409291866)) (node (lf 352291) (lf 7584211053) (lf 1117005965339246608) (lf 1098976173398310920)) (node (lf 11806208975238779568160) (lf 68727329366077) (lf 524334) (lf 107756703383594))) (node (node (lf 2885787659) (lf 119311441748167) (lf 3522881) (lf 16913072252)) (node (lf 10537361547) (lf 1843297) (lf 819738698689216528) (lf 12818645004)) (node (lf 4094107669) (lf 139104933028083) (lf 102264782405656) (lf 81367618715660)) (node (lf 1459221259480481796) (lf 1007735) (lf 1116992771199598646) (lf 7248248888))) (node (node (lf 1204243) (lf 123709622509721) (lf 3293521) (lf 981902380201885782)) (node (lf 87971467575444) (lf 7315726437) (lf 109963377033232) (lf 12818677802)) (node (lf 8120639543) (lf 16577781943) (lf 113259898847256) (lf 120952453562380)) (node (lf 8486466154191170060422) (lf 8658067577) (lf 1117002671233892410) (lf 1098986069003108412))) (node (node (lf 3691192343) (lf 8191345281055680184474) (lf 3309923) (lf 123159664394326)) (node (lf 1237135) (lf 7315742795) (lf 136347495432208) (lf 115455969452114)) (node (lf 4362575931) (lf 8389615731) (lf 109961632284700) (lf 9002893894868871446548)) (node (lf 8634058124478159274122) (lf 3350935) (lf 138551887888448) (lf 8634058124478159274122)))) (node (node (node (lf 2617319431) (lf 7584096273) (lf 3309867) (lf 119860459274330)) (node (lf 119307280507029) (lf 1135030266232520860) (lf 3416479) (lf 12818251784)) (node (lf 1466419) (lf 7852679251) (lf 16912449552) (lf 111055640920072)) (node (lf 11806492703664705568800) (lf 114852675792889672121417788) (lf 14362001454) (lf 134148203675690))) (node (node (lf 13624369291) (lf 8191327264458147414166) (lf 3227973) (lf 1008926176720978010)) (node (lf 14698111123) (lf 1153045214564942040) (lf 10200743952) (lf 134148203995148)) (node (lf 1387172460931514388) (lf 16913441010) (lf 10201071640) (lf 3758440460)) (node (lf 1630279) (lf 2105591) (lf 1008916279908368438) (lf 107759387836472))) (node (node (lf 14161191059) (lf 136904298930377) (lf 3424599) (lf 123158993436768)) (node (lf 120956816408724) (lf 7315693637) (lf 102258876825616) (lf 107764957872184)) (node (lf 4362543129) (lf 66527500640313) (lf 10201464856) (lf 81367887298580)) (node (lf 14497161414) (lf 8658034801) (lf 123157785346106) (lf 120953259130940))) (node (node (lf 10268893319) (lf 1810525) (lf 3309929) (lf 14630649946)) (node (lf 2214830097) (lf 68727060930667) (lf 1638416) (lf 134148204068959)) (node (lf 8389107771) (lf 8255135803) (lf 1134992876326354972) (lf 1098959680724369428)) (node (lf 14765629642) (lf 3326217) (lf 136353133035584) (lf 14765629642))))) (node (node (node (node (lf 77978150488493595035746308) (lf 131405532717255) (lf 3375385) (lf 15033172032)) (node (lf 12282159239) (lf 1567320846489067548) (lf 3309933) (lf 138553498501216)) (node (lf 4362346513) (lf 1639378441600868452) (lf 113263388508176) (lf 1098959680723648520)) (node (lf 8389107741) (lf 16846315739) (lf 123155772080156) (lf 134148203675686))) (node (node (lf 108861718642823) (lf 12470512453668972421186) (lf 3359035) (lf 1008919579651211342)) (node (lf 118757994471574) (lf 778331) (lf 136352529055760) (lf 134153237331976)) (node (lf 133053390676114) (lf 16577880243) (lf 819738699360550936) (lf 134148203675656)) (node (lf 1614019) (lf 1153060609606975708) (lf 16912449582) (lf 1098976173398786098))) (node (node (lf 1206980094371930116) (lf 66526963769431) (lf 3227975) (lf 1008919579919646798)) (node (lf 33537050976269) (lf 876645) (lf 85766202163216) (lf 105015306240038)) (node (lf 93696104730989123407757334) (lf 16712130803) (lf 112163609051160) (lf 107756703383564)) (node (lf 127007486189767) (lf 2056431) (lf 9150593966940080570422) (lf 118754504278072))) (node (node (lf 1946361877) (lf 1008925627905540248) (lf 3293533) (lf 119860592590926)) (node (lf 86441664369572614215221262) (lf 6912794663) (lf 13422297104) (lf 12818645052)) (node (lf 32439015923739) (lf 141303956283609) (lf 10469359644) (lf 81371108671508)) (node (lf 120410416455883) (lf 17249050873) (lf 1116994970223247418) (lf 1098986069003436100)))) (node (node (node (lf 106662426919046) (lf 1071978770998051014) (lf 3359007) (lf 1008926169741606976)) (node (lf 31337759285257) (lf 139103053766861) (lf 3424633) (lf 981902374027870294)) (node (lf 15100813469) (lf 16040911055) (lf 13691125776) (lf 118753161723912)) (node (lf 516143) (lf 2072701) (lf 1134992876326748188) (lf 134148203708454))) (node (node (lf 1188963496369373188) (lf 48934106587159) (lf 3408193) (lf 15034024032)) (node (lf 6107144219) (lf 1827035) (lf 917539) (lf 105015306240012)) (node (lf 4094058517) (lf 2007157) (lf 819738702581776408) (lf 6979813384)) (node (lf 1613893) (lf 1056891) (lf 12214337590) (lf 118753161871416))) (node (node (lf 113259295359110) (lf 1549304248956297302) (lf 3178833) (lf 1671280)) (node (lf 85837127663781805736230924) (lf 1990887) (lf 13422149648) (lf 134148203995174)) (node (lf 135252682399894) (lf 16577880279) (lf 1117002668952191000) (lf 6979780620)) (node (lf 118211393151111) (lf 1958079) (lf 1008908577555349562) (lf 7248609336))) (node (node (lf 10470203538) (lf 104576584825608357357961242) (lf 3514795) (lf 8043744299713359953998)) (node (lf 1564833) (lf 1621357445551800420) (lf 117653516058640) (lf 1098986069003329604)) (node (lf 137451705688242) (lf 140754200477912) (lf 8264979100320919928860) (lf 972858889278554132)) (node (lf 129207314800843) (lf 3187075) (lf 123158724870208) (lf 129207314800843)))) (node (node (node (lf 1409392645) (lf 7584096335) (lf 3326247) (lf 136347495825472)) (node (lf 84626873552489231146975240) (lf 123709890863261) (lf 3187075) (lf 1117015860944175200)) (node (lf 10847144912192639614982) (lf 70926084186217) (lf 14630469648) (lf 4026990600)) (node (lf 11806492703664705601592) (lf 68727329235005) (lf 1638446) (lf 118753161838634))) (node (node (lf 5033271307) (lf 119311441649815) (lf 3547567) (lf 1008923977697722454)) (node (lf 12550643867) (lf 6510321753) (lf 83567178874896) (lf 12818677772)) (node (lf 7852236857) (lf 138555110105330) (lf 9297996766251510611992) (lf 81367887151116)) (node (lf 1459221259480481796) (lf 974943) (lf 112163609296950) (lf 134148203708472))) (node (node (lf 10134659219) (lf 136903762043081) (lf 3342673) (lf 1008923977966157910)) (node (lf 990879889489084564) (lf 7852597349) (lf 12214255632) (lf 882810542271004722)) (node (lf 35737953558553) (lf 16577650871) (lf 117657945423896) (lf 6979813388)) (node (lf 8486466157489704943750) (lf 8658067569) (lf 1135017069743407162) (lf 990900775847247932))) (node (node (lf 5838675991) (lf 9224371956933029675162) (lf 3178857) (lf 14362214486)) (node (lf 1564815) (lf 7315742763) (lf 138546787123216) (lf 118754504335448)) (node (lf 35738222026781) (lf 8389615723) (lf 10469507100) (lf 9002902902068126203924)) (node (lf 121509793849541) (lf 3211529) (lf 1671232) (lf 121509793849541)))) (node (node (node (lf 4764803079) (lf 184725470445646) (lf 3359023) (lf 123158994157664)) (node (lf 119307817394325) (lf 1135028616763637916) (lf 3359103) (lf 12818284552)) (node (lf 3959873587) (lf 16577896691) (lf 1117015860944044048) (lf 118753161838600)) (node (lf 565315) (lf 139105067245789) (lf 14630469678) (lf 120952453562410))) (node (node (lf 111061010333835) (lf 9076798002144061571222) (lf 3293509) (lf 119860190117978)) (node (lf 12550627467) (lf 1013431976714764448) (lf 1008889885857349648) (lf 105013292875796)) (node (lf 1499191) (lf 16913465589) (lf 1008889885857677336) (lf 97860293378060)) (node (lf 12027736550504854511682) (lf 2105583) (lf 1117002670965456950) (lf 1098986069003108408))) (node (node (lf 14161436819) (lf 123709622395033) (lf 3490135) (lf 1117015866581385312)) (node (lf 120957017759892) (lf 7852564549) (lf 109963645501456) (lf 12818645048)) (node (lf 8120705081) (lf 113643749955258445950943288) (lf 136349643374616) (lf 1098959680723795988)) (node (lf 14497161412) (lf 8658034785) (lf 12483166266) (lf 120953527566396))) (node (node (lf 12282175639) (lf 68725987057755) (lf 3342697) (lf 136354072559706)) (node (lf 4362346525) (lf 13429788193594314408036) (lf 117661166649360) (lf 134148204101727)) (node (lf 68723570860061) (lf 16980599027) (lf 13423050780) (lf 1098976173398310950)) (node (lf 120960038027460) (lf 3195149) (lf 138552156323904) (lf 120960038027460))))))
set_option maxRecDepth 524288 in
private def p12903 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9ea2d4c3e910751486056837b02d5147e14a83e90751051e1a28079028d145614186868a23092c33a44e386820d82253c10503060f6c0ae81988937064405b80f884eb02dc0b9423181e606f41048231044a09d21e0c04b09350df603c884e85e30bc40db427186fa09c2039c299094e01cc32f821d0cc101ce253829905360eac3fa833b10360dfc1918325063e0ea40a683d30782150c03986130d2e178c2e3817502a21fb2039c2a509c6042410e86170b52179c34a819b00920df405880730859129e14c84a709ea147c29084e3042e144428a829b075607f43fa81e901be1fb40a7885782a2136a271c85709ea05d42718511016e0a6c41388550755215e10e86170cc205d414d85e7075602dc4138855864a0cea08bc01d022d032e03380fb0195020e041814890a7047c1b84851823e05aa090c05b0241213e1a28144909b079c1dd83bf04f203cc109484b810211ba039c42700e605ac08f85c880e7062c21383f302d601cc08e814c909303cc13c4847880a1102178c2f1108b0fc421d484387920ea2420c4090862067224ec383093908be21580af06f2039c117826e907f0724108483d85a20cea41dc295058520e608680da906f103421940b3816602d40074829864620a241ac0b710451fe61de83c5075112262028488864f0c9c1e844a3830a128a158c2b10ff10e760cd839d106711d4217429987d20a6240bc3f10905203e07a80a08fff044416047eb80fe0532138c0b104e1129603f814e813701dc04d44a387b6066a14cc10f05320b0a250c10f052e0b0a24fc0b904f112760f38278893707ac01f449983ce030c1c68278892f071410a83cb0481124607f848b87c6066a23cc11104be0b12205c40b086510fe07a80a6882310fc208447381ce11ca237c1c5048111a61ec828505711196005806e886f067c3ff41bb835606ea0f2c189102d070e0cf880e8343068423c419d831206720dfc1a1037d06360d081c2828f06340a341178226045a0d1c1a303c9089e0c487ea833306240cc41978312065a0cac189032906c60cf81b0838306840e041a5834a089a136c2a704d909c61538270886b10dc21a40e788de039a206c46f081910ae2378464881711bc2054405885610121fec42b07f9119e234846688ab11a422a440388d2100a210c49108411176248845c88eb127424d4471894211c21f9c4a107e5116e250845a884f128421344238942108a229c48b08a51136245844c8803122c200446189321182228c49908a1104e24b841287db125c1f64459892e11621dcc4a5077111ce25183b888e3127c1dc42cb88e60b2a209c4710595104623a82ca81cf104c073440f8822039a1f9c40f01cd001e1f9800687db0fb400341f3840207ca0b5c18b02d509be153826e84630aa41184233855208ca0f1c1a303c50ae615282b8905b042c416448f8322123a181c2af0605209e0c88826845b06b411643f787ca0fda1b8c18b06e1150e149854283eb06ac0fa421185660842107c2b3041d085615982148297064c0a5414f8326053a0b7c19102dd05b60c8816c83ab06a40ea42438562090a120c2b1048108fe158823e8293064c0a4414d832605320ebc1a903ad074e0d481d283e706ac0f9423b856208ea11ec2b104790b0615682c084f70abc13d4277855e09da13ac2af04e909e61578278857f0ab415f42bd855a0af2161c2ad058511260c9844888131244204445f88de117a212c491084920c605b80d4836f067c0db482f83260d3403f814c905b0a941f282b8874f0e0c14983a680bf06b402f448f870a05ba195c19300fe0522115c491091d017e195805e83970ac41a981cb0481017e02f822a82e306440b8482b81d203c405041bb83ee06ea116c05d045920a60d6805d0455209e1c28170904b11f41fdc46907f505ce0c88172904706441c28172904302dc06d481f85b20bc208cc115006a046240ec3c507760dba0dac0190369206e0c88321064a05ba21fc469087d206607480f1014d046e184818f0092046a40bc3db033120560cf81b585ba06d2409c035100902a640583e707a1029605280eb015105160c6814490230db421d43f783120fda407c0150369141e10e82170a0d107e250841e901b0204053480b87020dfc169480987060a4c1d44807886611b6237846c87ef042c0ce437186fa02c40b540df863e0b4c1a4833a81bb037407480de86db12641fb430186e20ef41b642c985de0b2418048058022014c020480385ea0c02400c2f706011ffe0da83050ffb10f4242c48b0909124e18c82ee88930d5c045814c882f0c641804307881611bc2494303870609da162c2ad05890b1e18382c706050eb602c805701f10eae1d583bb0759084e159821287eb0fd420b4443892e11221f7c3ef08851fee0d381ba8833125c20c444b801a01ba222c44508951fe604080f888f30b8c0e043f187e211e2222c3f1088906e60d381b88b6b016c0374415892e105220dc48b0835021e02e806e810b0214044800e80fb021c041800e80f701f403d800e8a870e0c05c8276833706240cd453180b60492293c5310a8605840aa85268a8714c42da81530a8514c60af815102ba14c23fbc05b064a04923fac0eb01e2036a3f9c10d0fe301fc05347ef81da03cc06d47ed8f660c643da44f98c3e087427c41b3833e06ca3f5c10b0331) (q (ReplayFast.packedGroup 6 0xfe437787fb00d6079c37f86fd06320aac335406b854e0aa435e863f057a18e443a82bf077a01ac075823f0ce518fe37f86fd06321af415382a90d1e1bfc37e831904a218fa35ec2a7054a19ea31fc2a70c7d0fe635480150d7a0fe401686cf803a1b3a1fcc2ab054a0fe422982208d7b014c35e42f386ba0bca43dc29b07551afe008802c822f0b9400e84390d7e105408b4643866a0c3231dc193069a0f4231cc111057d17d61a982408bcf18d419986328baf194c19986508bab0c8418f83d08b7f0d241a382d28a0b0d0412583628a070d2c280c1c508de13fe07a8214881701dc125887a8067102c4504003858e12240014031866a21b2000c033000200c226fc5e70bad133e12f82be85830fac13082c0832f043c14b8197057d0dfe0be81830b99065e1308297032e0fa41d581e587520dfc19d4197832e07920cdc1070335079612f8634832f097c12a82450a0a0a5c087882105860f4c28185e703ca139c27f84df099e06240af82a906820dec1848501032d079631581e50bd9141614b810f10420b0c1de825f04aa09842f985050c7617540838423094a16fa2ebc5f502ea175a050c07f0141140e2f886390a0607943214857852e21d204dc09b03391ff608882610c2b0fac162458f82f2163a2c6c58d0c291846081885686af0f74308408b86ae022a117c2a7045d1a161ef82b88bcb1ff40d842b38566179434248a78c5e18cc123862a90e321c434148a58c0e15dc140860490e321c42ae465f8072197a451c2e50925227e03d80a6860f056c18345638ac6227c0b1852c91430f8c0ce489381221d8a2f2c6790492157a159c2b31126156a2c6c58d02f206142b7458d8bca05dc2c6426f86f202bc141826e913f158c2e344f789ba13da44ec0f101ea00fc03d45d183061742271c3c7077e0a6c1d444dd89c6131c0bf84dc8afb05ec0be857c819f019c06744e382f2061426241e586660f54083815f03ca12542714857820a03ec26345d182fa1742425c259109513d60b085388987130c27a8161096d130e0ae815f0985134e42b84d309e9215e0af885689b7136c162489b843a17ea0e7c1cf004d226608782c483930724013443785ee10da440c3c7079622022e5c17b0b95225e1f081988c2b15e42e7817f0c2901ae02e806a8c230f7c1f086108c3318642bd817f0ba116ee03b80750b7515ce0ba8181030615ca446c15f0b7d033e0c0888d106e033a44ac11f06f9224e123855688bf117c219489180ce161a447c229051e09da446c0ff03020662188c2cf05a20c42183c07506860c1a445c0eb047d22260e2823a861b0c3c1864887835a06a411d488586460cea06bc0b901ad220e08084c6910309ec078824290ff0ccc2d24361884a0512183c30706c121f6033858890f70d041194871849219da3e6c399072a1f3242dc39108e1022e045814e89b703ac120409780ce025a269c15509a512d626d81610969136e26d815309852046408816102aa14ba408c5c902a615921d1c54102c2185a126c28f0745011e0238688813712541b140478aba093434140438496026a001c0470006010a0e1c81103851b2642d81b685e30b64178443785ba10da020c0110081150e08088708a430b54364441785aa105a28ac2810a29147e0bf852089470e1428f449d81fe128a1f2c28f0939089e1f28226855f0abc2a1487985b2070a43bc3ad00dd07ae0f5804b042121d608782be90e7008c07c4127864e049a04cc105013121c614082b8896703fc0838105096521be2bb80670a790c3618682d2909b0a240f3884d058603a40768279078e084a436c3e706d1158e0ac81570ac521ae131833a8b17162c2c3448d89c6116c24648678cd6219c341484583b206e240fc2850cf51046422881e836b10440da4021840a0082423c1b7108e0112249c2d5092521a617282ee900f042c1f2819d100e20b2432c1bd03b519b619282e780b6049a0e0c661108e2052010c02105ce0702288c6870cda085c34542b3849a1442156c2ad05662194334868304361462432c865042e219e10c851a90cb0acc335821d0a25218e2ad8555042e1572430c05b00d91186192833c8877118421d485f88020fe22c5c58b04fe161242ec38d018605ca1cec3db06f20e72099c17502660dc242dc84505dd20161ad824e8083014c0234037806e0102002c0051009105e17a841690b30c64327469585c61a52427c2e5022d02fe05f816c860b0bdc1824495886a125241dc3e106c2125421a819c904b0f840ce43f587ea1102366c17f0b991aae09186bb0d961ac409c86aa824706440c981228d9706440c981208d2b007c34a46c985c6124a222c02d104a0bba20ec2e305dd068e22281a28807059420e84030cc11b1e00a81b7102200b235fc015088210ec1fe83f1005e056c40f4695840a0702183c3070131002e005806c8cbf0be40d144b5896a056425b41bf85c606fa17fc48505fd04be32f86bf0d9606440c9813b025e1b343638123864a048a330c0350089197e0c9819102421b1c36481290d9505960b2811985ee04620c6c2e3003e0632320c05d00d907960c181e48c5303b407980d48bcf05f40c185ca884705e403c8345023e05440a281e5084610b2280c435077113ee2f384fb0c4e086c28044fb843a085c27d45e78a0618a410c8640864f0ca419345e381e2) (ReplayFast.packedGroup 6 0x192c125865081830d340a64085810a1b5c36e81290dc9021636e81230d961bb409c86c0802706fc06082a9054e021415580130cde09443124013818206fc04282ab0552078c1ad8013037e06940604013837e03041ad8253031a004c1c185a901d2223c19d41e384a219920c6c0850319030604282ab054e199c04282ab055203043328013063e0c8c19081bf010a0aac11f80f108a609da060c1bf01820fa414582bc81830aac0098085037e0cdc1f58453057902f606080bc837f0a940428388836302040d6c10d014506ae12b833a810b06ac0df8085035a110c0d841ad837e09620d5c013010a0d9c19d81ad0356078a0e5c39b1066225a0d5c085035a004c19183bf077a06ac0e2824e835b06fc04283bb077e004c19181cb03ce06b413b80f3042a0aa41528657038a187a0dfc08500260fac1f4833e835b021400983bb077e0c8c0e581e705520a940d681bf0cad072e10781eb042506fe042801307420fac19f41ad810a004c19183bf07760ef40d581c503d6084c0f3861a83570b2410a408580260a941038239010a0c8c0d5823b063906ae10382a7054a06fc33d40858472081c13981ab035a0c3411a81ef03ce0b4c1a981cb010906b611c827303560a8c0f641ab835a06ac0d4822083db0c3421d836301360b4c0f7821301ee07b41e84273840e1af211dc1c50c5d06fe0f38207037d08e612c8207840e08e416280eb01da125c15382f50c5908e612882a70c5a21341fc4207854e0aa410386728187030c1c68170819f057406742298696095c237421f892a0d7a0f6c3c5047207aa0e5c0f701ea0a8c1e881cb038a0e1a0e5c24304e6083a0d2c253067e004a042c30f039a0852009c1ed034a004c0e582c501de03b40758085057a0a2411d82a3095610ec10f83cb061a08a411f421f81360f44109834f043d07b60d280850026072c22a82bc839708ec0d2808500260aac1de83bb110e0edc2278457057e03a4075827904ee072c11482d303da191222bc085034a0edc22ac2ab08a70a24322444f876e0aac31143b7802608ec1db8443877e0ef4280443b859e07341b143b7834a021417ac84d0c3508ee15582a90cca02140d28207909a0bd20d2c1a5040e0aa415283b70876069400982a9054a08ea21dc1a5010a004c15482a5035a10ec0d2820705520a941db443b8cea08a41b1423b847619d21dbc1c50ce90ece0e2884b0796083a05ec0bd001d0e261558668840f0aac1528627010a004c10381ad087608a41868363039a026c16981ef05f50d8e186820f042a07bc07a85f505a5081e21d8085002608ec1b183cb078e081c2f1823e86c70d8c04280f50426079c1c3c2a50c3d0d8e009823b039a06a4042823f078a0d3c0f58213043f07bc16941eb81e6082413d408580260aac15382a9054a02140f5868d0ce2087c11dc23d047603d41e5821483d70aa415381eb0ce50a7e30a834b111507ae0098085053e08ec15381eb038a18b214fc01305560a9c1de83cb058a03b414f82130ccd0a7e0098085077a0b14075823d03520af444c8353069e0e1c0f58363053d0e1e00982a707d20af414a8443070e07ac0e2861c810b078c0098085049e0aac1538387038a199a1c3c2ab054e0e1c07580ed04820f2c10a8666870f0b141de83bf048213fc0f5c2ab054e199a042c2a5054e18f415282a70026196c15282a7055619c422b82a90d1a06b40f580850bea11bc1e5834f041e0d8e0f482d2863b083c10883cb059303d412140e1841e08441e388488027038400982c903620aac15382a50cd219ec25681c5046a2204114830c84b30aa415286748027004c12c4235841e084c11a81cd01e6026c13d42219102083a04dc38707120b4a009c25304aa0944122801301350386122801305920884128825504a6026e31983b701c20ecc2a4809b0bd9088611081be85930aa4152867504b30d6c12f825d048a004c1db80e107660aa433c86030136155a110c2ab0552096418e822084b308840f382ab034a094431142218026078c164822104aa09141db82a701c20ecc33f85590c0a026e0b1809a84430a9c15282c90d26078c1228013044209642b082a5054e1a4430783b701c20ecc0b18363092a2282164c2a503c6095c15382c888870a9c154865488770aa4152863686b70aa431542c984a618f2127c2a70c59088615382a50c79087e22b863c837f0a9432641b1854a18ba0d2c2ab054a19a20c6c2ab0c89004e009818d06320b5c15582a5043e114422a848308fa0b220c6c0130c72063416b86eb049e1bdc15482a5036210e41f78459037e069437886f5046a078c1ad82890ce9078e15382a90ce5063635c843b0dee004c15582a9054a1a940298221089e0fbc22c818d034a1bc437a81d903c510ee00982ab054a10ec23184530442110c35c463f87d60af231cc7fb0dd6004c16b824f0dee0fe615283f888af0aac15382a9054a1a340e286708887014c352443b85520a9440243f985ea186c128864c86b70aac15482f503f20c760f3866485eb0aa4325424f85520a941ad81b10876093a0d2c2a705520c740d2406b80a61afa009c6a90dfa1b8c03586c5011e004c17a845707fa1b3c01741bf85560aa40df41e3846a18aa035c6fd00d61bcc0f1844f05eb0aac15286ff0632087a0f1c2ab054e110c0f182f50dfd01ae1fc86ef0376))) (q (ReplayFast.packedGroup 6 0x125c1aa44b5898a15c410e856e82b7056c25a821d10210b9e05980da83eb015c121407f85ce14c403f81f489ef006442344e58212220a26ec3e908f1133612e82de82ef13dc26e84e502ee1332187c179043a1742010c7d70fb21e7c010878a816b071c187820e807f02d401f448d861a084a119c24b068201dc246823281d703ac16945ab8096085205ec0bd04f5164e07682c48aef15dc06e45618046013a007c561001d145e23283d10a2e01ba2bbc06d00b2036a29bc311067513ae0ba859289d317340bd857687eb0fd442742f585ea05d40c18536842f085c10e84ea834f226c274404b8096069a2b5c1750ad5163e1df82ea89f313e431040a3814603e606980d101f104860908531065209d22c1c5890993132410d858288bf117c205437f86fe18340ba85e084f7026c13d45398a72036a050c111014112ae22683a4804b009407c84ab0096003a193c32702a2057c2e3456180f6009a1a8c3510949157e2af815f0a7914e63f78560872f163c29c81530b5507360e381cd04cd073e3e687d3072e1f2a044c089039d16b634f86a7072a1a8a15cc109057113d627a815f0b59073e02681ce89eb13d42f9412581ea0492289c5130a3117561e282ea8aff07dc107457385b20b743e74357914206741ab8696847315cc11c86cd0c1915262f68635030a15fa24dc4ed0936181a138c5dd04e219ea286c6450a12086c32740f1838e07a416940d581e20352260c09b04ed0bee1e582fa875b0eb403641ed87d607b225fc3e706d512562a480670afd0c46188822084331254283850f0432192225dc4c1097e12ea001c3990192000a24ac4950a19173e10a832d87960f1c196830c8b7f1934284821d0c9d125e10e849688d30c3410a40eb878a0f1c17540d581d6035221fc0ed087d070600c81c082030404234422f850608ba065c0ad01950f5603e814c83970f540e5416182c2182a2d8c15f02ba157a2d6c15d0a9d15662ac81511119158e08f80ad0289056e2b1815a893b12740ae81510a59163e0a8815d0a5100de01b8489100515f62be818102f6173a2bec57902ea15ba0bcc6870bba05e430342f986960c820d1c3c7075105be39487a9011e1daa092c0f1007e01f205dc173017604940b74039850a15fa010c2f9007208140d180208ad3007c00e87888ac3009c059453f86a21faa17dc3c505f60d4228ec87d0ab9075601281d48a2f0034027449d893a14fa26bc4ed097a055c26b4327864e184a0adc5b102b6184a289c51704fe14721aac513042e14621a8c35506a20b4a2acc5ab02aa17ca0adc15b0a7d024e0498545812a151217fc2ff08f5155e04e809f01f1154e1a6836a81271c14049872a8a8b023c3b745438e2e224c3d740d981e603b406c43bb878a0eec1b542b1821a0ac22a0c22105a5111600e82e5088914ee05980f88a67016c0074503897a019c264432782aa16c2092c327024914061cc82c689ff02ec00744f181da203a267c34d04c60c8225fc217097d017e195808b00bd0ab6006806c835720a419181aa844f054411342578696095c1b74025855a00921b2c2ad06c907d615681f4824f0ab409344ad855a18ea1e8c2ad10ed0c9e156832681530ab405443ad855a0eb2149c2ad07a103e615680f8817302e4149883889570ab401281d289530b3c19d449d82a616c224dc2190c01125e10d8668892b191c10d865c83d707ac2fe81610a7511ce42a805b0fee093c036446f81560dcc0b8424d87060932231c1e703f90096012887288b3043441580d4834f0134007409b834e026a05ec1a7017902ce0d380b288af069c2df4455834e190a229c1a7113d113e0d3889c861b069c18640a9834e02a206fc1a701bd11360d3880a80fb069c03e407b834e01ea007c1a7001d0b4e0d382d288770444267442982fa214a0a2c431085a10942138144836700640d9441184d207721fcc10703390e2e1ed838a840f0614103434784ae140a14fc25f04b1094e129829e80630d1c01840cf820a033a0e4c04d0391039e00980e68587043c14b83eb058505a6226865e82870064330414182d205040a1847287bf041c450438b82f2066a103c283071505161038144876b09241da436586ca0d9c1e8436987960efc1b441c3820203fc07e84f08067041401980988353098414a81c2834f12a40d481a703b50dde1f5825d06dd0dd61a6814e85730f6415c402f802a00ba165c37706ea0b2a1dbc3df0a850ed603b809886c30d84214438d830a032c41b84a6845f0624117843309390e2e1bc83db0735052e1a6814a871302dc0b64387822e21e20e1c3eb0ffd00be0e1802e86c70dac1afc3c507490d6e040823c85830444160435384ba0a920fac10d0935035e08680d6807b00f40fa4337869a0c861f3836e863f186418f8571030a17a218fc1770b1d0a3e147830285bf0fac44c42c98592054c16f431d87960efc1b742f58a8a05f429942df82a21502164c52f02ba16ca15ec1d7059a07d2155c5e5058d0a9e16c82e50d910a961f4829505790a8e040834b04b608fa145c41110f109e61c5817084e7098c052425982221fc2127c34d094908ee0bb8490847315cc2be8568846b0c8c19e4221855a1752103c3b502d507be167833c83db0d341b741eb82be05742a941e3820a21020dfc53b02a616b20d2c2dd05b20b7c3f4418d8aa2) (q (ReplayFast.packedGroup 6 0x21fc2d08599040e10ec144859e82b3165c2ca85a30b4a13440b181590a4a164414f8221843a16820e5c1830395087e448855a842f05740a8852a819705ec065421587c2087c01541e58c02086c27641d383a60d4c0dc41678ff20bac0b341d3852a074c1f481e483f30dc40b580ad0b0901ce0338000800f001c03941e3800e0eb2054c007015107560038442834b001c29b40a3800e028a07cc00701f1064e0038516804b001c0124191800e0c420a0c00703a904be0038556825b001c1584127800e0d92091c007024d045e00382208227001c1e840338a5218842f585b70066151a07dc1d903f103de2c58515103e1a02078c26103d9013e003800b009e0eb2072c00700d2034407240ef800e043429d40c780ce1542035c0f1091900063b88773018e1dac38280ef000207643b6801f0a4211f41fd806b0e6d00063b983190ec61c1416a876f0a8a0bcc23e83fb0002014c39b40ef818e06e43b540c78e0a00543b988150ee21d7408b8762805b06240c78594800f00b40dc80068133078c04c408580260502016c02d025e1adc35a82e505aa0c64249847b090a2004356402d818e014c063812f0022007401683fd08fe03bc0428007079e03dc1e18193079a03ec269836f03b2098c10a84bb093a057410b40fb825e1b7c45186e081df06440c984f309c213640ba81510db5031e09786a105ca1a8c18c807f0d3102161e180ef058a097423c80ef0786001c0c881930ff612842d4852704721b6a02ac0fb0c2212ca003c085033e04bc089812d034a1b9c37c86a105ba005400e81230d6a1b4c36c80350806011406280c7000e1b0c02a806e834b04b40428123034a1acc35781290d61069616c81a5046608f434e4233825e0e1c34f81290d35069609786a3070e1b82096c1a50d561abc35d812d0d6106960428019034a0f0c1e483a5046608fc34c85ad086d08fe00c8191047a1b4c37d86e7072a03340628238847b00640978879070e10f436d80450da108ce0d283c307920e940c886e90daa00d411c80c509ed084602582108447091c34240378632014c01b4203856e0a1a015c0ff10490016029801107fa1014002802a82cf11341d4410b821613920a0c167028107ae1fb83568177064405d41d3852a0eaa0e7c15109a9073608682e681f703ec07e80ff096d071e11f823d05d2074a0dfc5ef043a17c2019c157006506f60de83e307b6198a0dec5fb07ae17fa0a1c1fb0c350256383877b037a1de43b48301014a0d7404a854f037a050c0ef41bd8ef61df40a187750e0e09143af801d002a0b7443c82e508720a9c363802f0516105418b8103060e213a0a1c7070efa1dec39d876102861ddc42283190379050e00f8142837b1de43bd8769014a0c041ae80950ac906de0b2816c81531fe40d180a880e70ef41e283cb00e506ae3d487a3025a1f520bfc1cf0f6e1ec41c987b482cb064407480f3016e0f420b0c10d10620e241278120829f15d43c04125824a0bec0a7415b869a12fa014c85f0051050e029881310be1afa08cc7a50e2a1e9c3a1877f01bf004416a80530b1d011601a841b0802121408c804502fe0c1203fc2d505de205c400407385260d9441e80de8083006c02080730f7a1d4400c80c500fe110420281430f3501fe020801b00e61ef42b981b680e701cc020801b0f760b541c780c50e8e1e5406680110e3101ce0208573071e0314039874f003203343cc4073871e0b7418c82aa8083010429383e706c6010429382c907ce0a6424e807307020ea414d81bf02ba087425c407380e60e7c00d820105320104293833500e60f1c06f832105a60b24175849d039a141a039c0410a4e0cd416983e705920a6424e801b07520a6c30d81db038e141a020c07300820a6c0f54041906a0eac0398299008209a4224866d01b901ce1f3834d06d60dd40a5847301a9010619b801b03be13d2018c55f0b62058200dc01b0b761fea00dc4a90ff60a6c3fa85230ff206e42718299003606ac0ec824305d614e4054810d0821006e3fd829b0fea006c08680a6803712a43fd829b0fde01fc3fa87f903721904157823f055a002c14d81fd09c61fd429187f900c60cbc14c838f018a07740de82bd040603c4018822105660f4c039814d02b61f1c3a5801b00221c4c395873306320b1c240841902ca1c3a00dc01b0e561c4c201870e8037014c02084c307fe0db4228802d0002088c00d8233006613ba03fc32500fe2182254c87b0ff5069e0d385f889130874276435f877a0d7a221c4a90a8103960258556819b1984244830480a3039402880cc877f0efc221424b820a092c1a081631075110e12881c50886164c10a43bf838a0efc1e5825109b5068e1df81a28b8f044422945bb853603720e0c0c70381163e18c84448a970d2c43645298b76152c03c8528895712ac2c6c3bf078e0e922b5c30106420cf2298c531030215aa2bac01d0e2d0bfe16a831905fe14822b8c5c10ca205642fb456f834a15bc3f282db0fc515be16a82d70fcd14c62e585748a470f0c421427982a2057c2e440eb82e209e407543138626216a27fc45d10ca102a255c3a50baa12aa259c4b30a4513160ec8210863f098c19f41f5877a163a05fc16d017e13fa0c5c06d0c8207d20bbc31f02ee08742c6404d809a20fa0a0c18b028108be07f822e869f0d3c116435590ce) (ReplayFast.packedGroup 6 0xf6c0c485050816092c1a082d7083a0b8c198847707e20fbc20982cb03420c2c01c40878c82009404340c785ca0bc2039c18700e5028e038850302b1022e3fe8354810b142404580850e4a014c3a840858bee022c04285510a12041c30d864f114210d41f1818910b216fc23c87fd01460a7c1f486510b021704329834301b60852045c0850aa216fc30d829f04be044430a8570810b17dc2df81050312186c32783e3018e091404585c102ae01d40ce8431086610b4212841f01ca0fac12b881d0a12192c0a3837d023a00b418480490236021407340e58c36193c046818d077e191410d8508810b021405581710bb1022e0638245011a07b4045818c818f186c04680e50ca2058c00a82510c96092c06380410bad039630d825d02ba005206dc315072200e2066c025014902e632c850b043a195a059c27f057102a6082845f1049029e024802c8147008c2a840938126150a04ec1ff10d502563ab80950eb204c43a0805b02761ce202dc05b00da009403740958eae1d3c04a873908e604a43a040958e9e04d43ab408987ce00241d3406b80d611a203fc2e500fd01a60128458809709cc012c10d004a012c0d8831d00d2008c40c80a7101a1fd422781bb03be05042d584fa8097009413181b9004613e410080e509f500f61af84be804b008c01e80ef004a00f6034832b012a1292012c025067e00f43a981210e8a04c439f403d804a0cfc0628121071200f4025879d0f2604c43c8404b80961c9c3db80a30231012e10582db02620e543888011019900f61bf87b4804f05fc2884025804a0cac25280a906bd00960348023004e00f4132804b004a13ea025c2650166022427d403d804e008c086880d114e156400a402782aa02740868023009602e40e4883d034a0e843f781cd01b6009c01e80fb0431072643d821882ab006c0ef40ef82aa134a025c0690096072407741a38f0e068c393420b8f021ecc38b80df0f69068e3e980df0fa104be38b87ad0f261ecc09787aa82f705ec0d1420784ea02dc194816c840b0e3c187405181fa01420ffc2d1064a14fa0f9c213078e127a063c58100e2031c0ac41f18b7205442f641cf839e139a0aac327043a05520e8c26303bd072e0ae855c838f0e8c0ae815f0ac9055613c85b302aa185a0d9c3eb0aa506c616783490ad5005e0cf801707da10e40d941ad90ae1fea0bec37b023e05f40b541a3815a21420cbc20f0422016c196403f80ba0c8c01f419187ea21e20c5c071092a056209bc07110de0562091c10b038615e204ac3bd078a0f2c13a8122808b04dc09a8094802b1c7c3e280150f8e0b540ef83190e96004402980370f82143c0fb87c300061eba00ac01503721ee200ac7c705aa005443c843d0e961e5c02287ae82d3079c1d9416785ee0bfa0acc7350e061d943b3805300220c6416a84450eb505361668350825f1a541028169088d04b60dd8124807f0cf401f806e820709dc18181ef013503d605780e681a3019c0c08000815320d433680f4807f0cec004c0f507ce202414c801b008200fc0d183a9015207340b38381001207cc0e881ff043100fe020810d05320a6c06881030642114c21f8457007e07c410c410384c6001c09740f588b20102009c013081d00e600983b88067004c23840218a660f52003c03300de003400381b908e603b4079816d032603d41b3825b04c2040c0f7833d0472050408b820b007207ec150802082071154093839f07060e040f981fd0c3503d619f883d01ea0754105814281eb0e84100861a8067001c034804b004613ea003c007048a01c4081804106ce0cf423980f5029a045c0dc806303220834105818b03f600ca081c33f053209aa01cc62f007218d2078c4df07121522012c04b0259008e011825f032e186a011c023032e0092051c011080500963fd81de8047008c08682be80470a34051808100460092051c5ed051a09f414c86350c5613f4316810706f2028c31987f30ab2179c0e540a38bda13f408382990c6a058407885d3084616e2012c24106b60d3c0d84023810204340d680a300d20344011804b004a071c167822c805b040c2cb81590a4a00b42ca81570b220d341bb8220820716542cb822109a205642928103040e0654219842b005a097411e8567046618fc1298599051208941a9859f04de169a119c22109a205642928103040e0654219840d085a0624119423d805a0b0c2cc423382b214942ce8077055200b412e84d102060b7c31f856704fa01441f980af0b3e0a242cc422189a2168410e85a2840f05640c081830ace01042d341598b2e00b43fe85a104c609cc1808063103a206419782070b221fdc0ac8431084205c42ca84eb02a204f2103c7f30b6a20ba0acc5910fee05c42ca84eb044d00b62d184d1044200b40ac8525032e16620acc599005a13442d185950b4a08742d082990b4e165c42b82510b3a21fc125402d8b461344110856702b2081c01685a70b46165426883df086216642cb85a503a60a9412884ff0b3900b62d1859509a20f7c2168107005a16941ee8597043a06142d085990466086c2cd83bf109a16742cf82a90682092c1418313073908ce2d1859509a20f7c218822b0b4a0f742cb821b0a0a166c1df859c840f14942d1859509a205641ef842f08ea159c2cb82070b4e137411042078b2a168c2cb84d1043a)))) (q (q (ReplayFast.packedGroup 6 0x19c02a833500261244219840d061a086c04284a30352176c065855480cf0cd418680090b05015619a8013061a0024264833500260c340c081e480a312b405d400b870a0024005803980e613a2005c00900a2015c01c8427085a004c005848b0911014601c8427085a0e141cf800905820154028801300e6122a01cc44d07060e141cf8373001201ac01c82c100e20144039800100ce07e409582e1003a0f141ac83770372012c14587a880d70e14004806b00e2014403980010a060874009405180e20142033c53500ce15b201cc6070cf617742be858710a60dc401c85c280e705d40c0856c80d70f141f3836f056a098c035406f80b606da02bc1c30216015c091406b802613f410e800a80c306fc273404d809a073a02bc1070995014643784e90001008609b88070041013e12e833e809b004c0df821d02a216f2025c731003a012c00e83190e61012e385807f0e1901260cf81b4808f068c3a94043842e14f40a985ae807f1d4418c874e8067082c3a2402986320a9a00ec72f0eae014c3d9801d011a023c261800100da016c02b80c109ad0076397875700a600443c687a1003a00a4409402d907a0752006c2ad009d00160dc802d00660434037800d005603a40438103054611942da87fb013e03b4160808d03fa077440e82bd00d60cd407b801f04721f6c39687df0fba1d543d882d5000a0c6423f82f2806700b404f8300805b06e413981b90096044c0dc8263087d00ae0dc826306020c7401580250376077421f8213007e06c423282a303ad00ae13981b8804708e4000402180e2087c0ac401f82ca05c2007c00f00f60182005c0230bba008433d801f0016002400986070a32041c0ba848b085a109c429815b0b8500860058089003d002e00f800b009618ba005c6070a32008c2ee8687071610b421384330856007c042800b04fa0a44138867b03c210a42e1812d03f5002e01582ad0016181c01186870bba1464009838b085a109c24b81fd005a07a433d8457085200842e1402b8c0e146401185dd0d0e05e400f802b002500b6231849680570e2c2178475085a109c1bd8001005604cc33d808505220372015c3e3073609f406e401f8046177430380130b0e08ec216842700561a1c016801f0ab500ae0098607004617742c3823b0862109421684270056170c0198039823a20bc2ad807101a100ce2c38013004617742be808507ce181c11d8431084a10b4213802b0b8602b40b5837106e619ec256824d08aa0d52015c0ad00ea05440be855b112a1a1c0158674805b02b428f817d023a20bc2e140238c0e008c046815d005a161c038806702b100b605b883502da05cc23083ba804718bc28c86070026156c04580810cea00b408381610b0e0604245842d0862109421983e303120c24024824f0b86054403c834506fa039c019811d08dd007e038807280271824009810102a2036c2e240138a36008c33b804300721a2400f843308da004c05380468027146c009858901fa1a0c123822304fa0462023c0390d12007c21884250866008c33b80430312146c009858901fa18c414f85c500f20df4073811d015a02bc2ef80c30cf900e602180230cee146c009858901fa060401c863104e6098c267830110321fdc2e2882700f2177c2b18194807300e402140238046010e00981048047008c015803980721ff43414039802601342c4402b84b60be2011c689003e10cc01181110055008e344801f0866008c344802b8d0600ac33e80e5010900ae28d80130b1203f414080af0156046c318402384aa203200fc01300561622009c0b50d16182400f868306aa021431880390aba008c0098677008e201c13e80508073007c3418631010a0d5430480b50d1604340128097052220c4066867d0bbe098c0584013803e1a0c318808506aa182405a868b00ee09240098023076a018c403827d04fe036407f867c8047057430440138a36101c204845b08d6004c059867c803f02d434580230aba18c42668689017a19dc304816307b6146c08384af09620fe421884350812117411580a90086007c01c40bd84a20efc42b850c816b021414d801b0401025e304808501c21a2c0118683021a0d543188097009619f405888210bbd02c613f86890a360424058811b08660e2a04bc02501ad014613f80fb0cf901363458285018a0f6428d80850c620ad41aa8109012e1574040867700a20a740f380b5009a02f40438272812f129c1c680cf02ba10c407180530812025a028c18507b2146c04282b506aa03d42e2882f023a047c219842d00a2109c33e851f0932177a08fc19b0a3501460c2846d081a20b4028822e81eb06140c4851b010a0ad41aa8109044e108c03c84330bbe103424c805101ea19f2040c0810451046e236842b105a088c1228677038a0ecc1ad81e1044a09b2070c29b01c10396072835482331a0c1aa80850232118c33e4119876e03842c4410182be1a22070c02501b902ae15a8354802711ac28d810903ce00b40c78049002602ac1f2868b02020ae42c4827d03e603ec07082310ced0416038851d02b103fe0f381f281f707140f380e081cb05a43184047848a0ad4046804710e218c407d80e506aa0d2c11a888881f70ad41b4834706a90396004854a80eb02b40ae80ff030201d408f814503320ebc1d8836102f5036e12781ca8073) (q (ReplayFast.packedGroup 5 0x14b2003c025000e006c15d800d010a128403880270155009600d802900e2009406981e2804b00f401482ad001a001c0318561048a08240e281fb004900f600d802900e2001c133823701f200340a1820909f500a604280ab001a001c013c02903f5006e006801a804b09a40158551034e06f40ae809900ee02e200dc201010900364228007800e190401281b900e201b43fd801b00de016400681ef009e01cc01e802703760dfc097403d800e00940dc800d009e01b402d8083007a022a013c01900f2144c0298745012a1cf43a48751040a059a006c007004a01c400d805b0c8200342bb87ef021e173c0478026801b0094003807101a606ec02e800c804b016c0038025010601c405a81db002603c41cb87ec804b01b4003c02503b6001a012c007015603cc02d826304be0094195805100ce0b3c0fa80eb095605dc077803280a3016c1958007015603cc043826304be0094031832f063e1fec413828f00ae03bc00c809f00f2229403f818100a1027e0fb8039025d019e02d832b000e02ac079826304be009404f80250ff60eac2c6857f00cd027e04384650ff602fc039823901de03dc14e87b0800f06e402d832b000e00640258559005603c2003c025013e0234057802b022603c400380ac815f0094195808d0ab202bc2478531003a15a43da87a9005f0b5401740af811a0cfc07880ad8ade06ac2b4802e811f023c055c025013e044a054c03d0591013e048804e8053082401440a7843a14ba04dc0690986135c1ba814b00b60352016c4a5077a0f2c016835e812f11840a54091810a074c14a8200811f218c0ae849a8117071c0a582c881130a5c06e4081843a147203fc1eb0862108409e405180a205d425a407d80fa052203dc81b06750176108805d032d01e63c287c90e9a037c3e5407581ee00da039c09b04ee07dc13d4067813e064a02ac117005a00ac19e403b802a024400c40378f621f8409c8000805300ec2b0401980961c0439180190e321c9401487210632140424183f1090e119c16a80c90732080c00a81b903b2107438d402980321c6439280370e45006639281af0e121c8c3808719003200a201bc2d506321fec0fb871d082e120c1f888690e11000e16a80110006014c06f8319006e1e0c0fb850e800700cc02980df0632000c3c24051898e15e410e857a807b127410e84d68057002401e4005800a0742005c21d0939002600483e700160154015807300a213a2015c06700160f9c02a8127095a00cc021802b03be07c2039c05100e5015602a827d00cf002c1f383a880ab0cd41868355066a004c18681e500aa002403387fd00d701c4281800080cf) (ReplayFast.packedGroup 4 0xba004c00100560014004400d80020014006862901ba1fec0fb8089002a13141aa4015801a03743fd80250056207413a804300760bd4019400d80560026006824504ba005442e829d01ee0084011881b0011008e0228036802b08e4011806b0102087a006c02b06020c7419e8055012e206c1f582390046024c007886f02a20032002c001000a09cc000c001006200040168041002a0914013833f006604ec0234015802a077c0d68028805b00040188001005a0914013851d007a028a016c015005200cc048807102b204ec19f8046802f1e4c0a7802f0e8a05bc08a8065006a005a007c019003a00bc3a280030f690006007803904be001c01680ef027e0274022804b003a000409c87d503221e3a016c00f0072001c415806904be1fec077802d029a027402f80250982011403a4039801e0294066844b00b6171c03e80ee801f0234034804f048a009c007802f027600fc03d8038807f1efc3ce87d303821d4a017c019003a1ed43d4814f005d003e1228027000e20ac278825f03b21fec019813b008e00fc19d8325001e0f041aa404f814a01a4019806f007100ee01d815880130cf4004833a807f22140048234807b0064029803e8053077415981c506a9009e00a800702b100960fb8124803701840ae84bd043a1532006c4bd014e))) (q (ReplayFast.packedGroup 3 0x2400180410315000e00080090006137c2a4800b0009000e31a801900261d1400e87b50f261e04006800305da0bf408a82e506b20ccc3d480490f6e0c6c19c40058002001431a400d80321d1400e87b50f02000c00880c70f510026009839709ea00ac004801a8017043c1c4805b1061002604b81b2800b060c03040018012001c0ef80090002001c180881d0056001423987fb00e2007c0a582c3001a002c04d400d86fe00ca004c00100560024006820704ea0cf41dd400d800200140068009002a097406a802b06ea02a400b400b80160b2200bc15906fe005a00ac0d500562074180827508c20304021803b05ea) (q (ReplayFast.packedGroup 1 0x1600180690002001400485590142001c12c400982220984052844b08a500160018001000a156409283510c3607a427d40058002093c02640038002) (ReplayFast.packedGroup 0 0x4001808d00d2001400785490a62208c40c80071055)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12903 : (runProg 6 (evenMask 217) (s12903,get4 s12903 0) p12903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h38 h40 h42 h68 h82 h84 h86 h88 h90 h104 h106
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u66 := (R u86 (R u84 (R u82 Z902 82) 84) 86)
  have u114 := (R u86 (R u84 (R u82 Z903 82) 84) 86)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u94 := (R u88 (R u86 (R u82 Z1113 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s12903 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1976 u70 70) u104 104) u118 118),Z3375,(R (R (R Z5725 u42 42) u96 96) u106 106)⟩,⟨(R u79 Z545 79),Z2352,Z3810,(R (R Z5846 u42 42) u106 106)⟩,⟨(R u15 Z762 15),(R (R Z2776 u22 22) u38 38),(R (R Z4864 u36 36) u72 72),(R (R (R Z6719 u68 68) u70 70) u92 92)⟩,⟨(R u26 Z1512 26),(R u127 Z3152 127),(R (R (R Z5158 u38 38) u42 42) u106 106),(R (R (R Z7332 u83 83) u92 92) u94 94)⟩⟩,⟨⟨(R u1 Z104 1),(R u40 (R (R Z2052 u36 36) u38 38) 40),Z3566,(R (R (R Z5758 u36 36) u38 38) u120 120)⟩,⟨(R (R Z612 u68 68) u92 92),(R Z2400 u106 106),Z3881,(R (R Z6018 u68 68) u116 116)⟩,⟨(R (R Z1282 u81 81) u90 90),(R u113 Z2943 113),(R (R Z4901 u72 72) u120 120),(R (R Z6825 u68 68) u92 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3215,(R (R (R Z5490 u42 42) u87 87) u106 106),(R (R (R Z7441 u85 85) u94 94) u116 116)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z2240,Z3641,(R (R Z5783 u36 36) u120 120)⟩,⟨(R u79 Z659 79),Z2503,(R (R Z4748 u72 72) u120 120),Z6130⟩,⟨Z1355,(R u63 Z3024 63),(R (R Z5009 u96 96) u120 120),(R (R Z6968 u70 70) u116 116)⟩,⟨(R Z1788 u36 36),(R u127 Z3251 127),(R (R (R Z5618 u38 38) u42 42) u106 106),(R Z7662 u92 92)⟩⟩,⟨⟨Z455,Z2287,Z3726,(R (R Z5814 u38 38) u120 120)⟩,⟨(R u15 Z730 15),Z2594,(R (R Z4846 u72 72) u120 120),(R (R Z6486 u92 92) u118 118)⟩,⟨(R u26 Z1410 26),Z3094,Z5047,(R Z7081 u85 85)⟩,⟨Z1871,(R u63 Z3271 63),(R (R Z5692 u42 42) u106 106),(R Z7729 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z2016,Z3434,(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120)⟩,⟨(R u79 Z556 79),Z2376,Z3817,(R (R (R Z5850 u42 42) u106 106) u120 120)⟩,⟨(R u15 Z767 15),(R u63 Z2815 63),(R (R (R (R Z4869 u38 38) u42 42) u72 72) u106 106),(R (R (R Z6767 u68 68) u83 83) u92 92)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R u127 Z3164 127),(R (R (R Z5175 u42 42) u106 106) u120 120),(R (R Z7344 u83 83) u94 94)⟩⟩,⟨⟨(R Z162 u20 20),Z2121,Z3593,(R (R Z5765 u36 36) u120 120)⟩,⟨(R (R Z617 u68 68) u92 92),(R u63 (R u15 Z2420 15) 63),(R (R (R Z4564 u36 36) u42 42) u106 106),(R Z6027 u68 68)⟩,⟨(R u26 Z1289 26),(R u113 Z2956 113),(R Z4981 u36 36),(R (R Z6829 u68 68) u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z3227 u94 94) u118 118),(R (R Z5506 u87 87) u120 120),(R (R Z7633 u92 92) u94 94)⟩⟩,⟨⟨(R u15 Z308 15),Z2249,Z3661,(R (R Z5793 u38 38) u120 120)⟩,⟨Z691,(R u49 Z2514 49),(R (R (R Z4761 u42 42) u72 72) u106 106),(R (R Z6246 u83 83) u92 92)⟩,⟨(R (R Z1388 u83 83) u92 92),(R u127 Z3049 127),(R (R (R Z5014 u36 36) u42 42) u106 106),(R (R Z6973 u70 70) u92 92)⟩,⟨Z1798,(R u127 Z3256 127),(R Z5650 u120 120),(R (R Z7682 u92 92) u116 116)⟩⟩,⟨⟨Z486,(R Z2291 u106 106),Z3756,(R (R Z5819 u42 42) u106 106)⟩,⟨(R u79 Z742 79),(R u113 Z2634 113),(R (R (R Z4850 u38 38) u72 72) u96 96),(R (R Z6526 u94 94) u118 118)⟩,⟨Z1465,(R Z3118 u116 116),(R Z5127 u96 96),(R Z7117 u92 92)⟩,⟨Z1900,(R u127 Z3293 127),(R Z5706 u120 120),(R (R Z7852 u116 116) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z2025 u104 104),Z3463,(R (R Z5747 u96 96) u120 120)⟩,⟨Z580,Z2383,Z3861,(R Z5863 u120 120)⟩,⟨(R u79 Z791 79),(R (R Z2855 u87 87) u120 120),(R (R Z4874 u38 38) u72 72),(R (R Z6806 u68 68) u92 92)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3182,(R (R (R Z5436 u42 42) u87 87) u106 106),(R (R Z7411 u85 85) u92 92)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z2211,Z3616,(R (R (R (R Z5771 u36 36) u42 42) u106 106) u120 120)⟩,⟨(R u15 Z634 15),(R u127 (R u79 Z2446 79) 127),(R (R (R Z4663 u42 42) u106 106) u120 120),(R (R Z6054 u70 70) u92 92)⟩,⟨(R u26 Z1295 26),Z2966,Z4989,(R (R (R Z6837 u68 68) u94 94) u118 118)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R u63 Z3233 63),(R Z5604 u96 96),(R (R Z7639 u92 92) u94 94)⟩⟩,⟨⟨(R u40 Z357 40),Z2273,Z3690,(R (R (R Z5800 u38 38) u42 42) u106 106)⟩,⟨Z704,(R u113 Z2534 113),(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),(R (R Z6302 u85 85) u92 92)⟩,⟨(R u26 Z1395 26),(R u127 Z3057 127),(R (R (R Z5022 u38 38) u42 42) u106 106),(R (R (R Z6980 u70 70) u92 92) u118 118)⟩,⟨Z1810,(R u127 Z3263 127),(R (R Z5660 u96 96) u120 120),(R (R Z7686 u92 92) u116 116)⟩⟩,⟨⟨(R (R (R Z511 u66 66) u90 90) u106 106),Z2319,Z3765,Z5828⟩,⟨(R u79 Z747 79),(R (R Z2671 u20 20) u36 36),(R (R Z4855 u72 72) u96 96),(R Z6595 u118 118)⟩,⟨(R Z1496 u94 94),(R (R Z3123 u92 92) u116 116),(R Z5135 u120 120),(R (R Z7125 u94 94) u116 116)⟩,⟨Z1913,Z3320,(R (R (R Z5714 u36 36) u96 96) u120 120),Z1913⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u40 Z2039 40),Z3517,(R (R Z5751 u96 96) u120 120)⟩,⟨Z588,Z2390,Z3868,(R (R Z5970 u68 68) u85 85)⟩,⟨(R Z1048 u22 22),(R u40 Z2871 40),(R (R (R Z4885 u42 42) u72 72) u106 106),(R (R Z6819 u68 68) u92 92)⟩,⟨Z1629,Z3197,(R (R (R (R Z5474 u38 38) u42 42) u87 87) u106 106),(R (R (R Z7431 u85 85) u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z213 1),Z2229,Z3632,(R (R Z5776 u36 36) u120 120)⟩,⟨(R u79 Z648 79),Z2477,(R (R Z4742 u38 38) u72 72),(R (R Z6095 u70 70) u118 118)⟩,⟨(R u26 Z1304 26),(R (R Z3013 u90 90) u114 114),(R (R Z5002 u36 36) u96 96),(R (R Z6898 u70 70) u116 116)⟩,⟨(R (R (R Z1762 u66 66) u106 106) u114 114),(R u63 Z3247 63),(R (R (R Z5610 u36 36) u42 42) u106 106),(R Z7647 u92 92)⟩⟩,⟨⟨(R u65 Z437 65),Z2277,Z3697,(R (R Z5804 u38 38) u120 120)⟩,⟨(R Z720 u94 94),(R u49 Z2544 49),(R (R Z4835 u72 72) u120 120),(R Z6438 u116 116)⟩,⟨Z1401,Z3071,(R (R Z5037 u42 42) u106 106),(R (R Z7035 u70 70) u116 116)⟩,⟨Z1846,(R u63 Z3267 63),(R (R (R Z5673 u38 38) u42 42) u106 106),(R Z7708 u94 94)⟩⟩,⟨⟨(R u15 Z531 15),Z2345,Z3794,(R (R Z5841 u42 42) u106 106)⟩,⟨(R u79 Z757 79),(R u49 Z2719 49),(R (R (R Z4859 u36 36) u38 38) u72 72),(R (R Z6702 u116 116) u118 118)⟩,⟨Z1504,(R u63 Z3127 63),(R Z5144 u96 96),Z7166⟩,⟨(R (R Z1971 u104 104) u118 118),Z3353,(R (R Z5721 u38 38) u96 96),(R (R Z1971 u104 104) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),Z1977,Z3378,(R (R (R Z5732 u42 42) u96 96) u106 106)⟩,⟨(R u79 Z550 79),Z2358,Z3811,(R (R (R Z5847 u42 42) u106 106) u120 120)⟩,⟨(R u15 Z763 15),(R (R Z2777 u22 22) u38 38),(R (R (R Z4865 u36 36) u72 72) u120 120),(R (R Z6736 u68 68) u92 92)⟩,⟨(R u26 Z1513 26),(R u127 Z3153 127),(R (R Z5165 u42 42) u106 106),(R (R Z7335 u83 83) u92 92)⟩⟩,⟨⟨(R u65 Z127 65),(R u40 (R (R Z2053 u36 36) u38 38) 40),Z3572,(R (R (R Z5761 u36 36) u42 42) u106 106)⟩,⟨(R Z613 u68 68),Z2401,Z3885,(R (R Z6022 u68 68) u118 118)⟩,⟨(R (R Z1283 u81 81) u90 90),(R u113 Z2946 113),(R Z4910 u96 96),(R (R (R Z6826 u68 68) u92 92) u116 116)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z3224 u118 118),(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),(R Z7578 u94 94)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z2241,Z3642,(R (R Z5787 u36 36) u120 120)⟩,⟨(R u79 Z660 79),(R Z2504 u104 104),(R Z4749 u72 72),(R Z6158 u116 116)⟩,⟨Z1356,(R u63 Z3025 63),(R Z5010 u96 96),(R Z6970 u70 70)⟩,⟨(R Z1789 u36 36),(R u127 Z3252 127),(R (R Z5634 u42 42) u106 106),(R Z7678 u92 92)⟩⟩,⟨⟨Z459,Z2288,Z3727,(R (R Z5815 u38 38) u120 120)⟩,⟨(R u15 Z731 15),(R u49 Z2597 49),(R Z4847 u72 72),(R Z6491 u92 92)⟩,⟨Z1413,Z3096,Z5052,(R (R Z7107 u92 92) u94 94)⟩,⟨(R Z1892 u38 38),(R u63 Z3273 63),Z5703,(R (R Z7766 u116 116) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2019,Z3437,(R (R (R Z5736 u42 42) u96 96) u106 106)⟩,⟨(R u79 Z557 79),Z2377,Z3854,(R (R (R Z5851 u42 42) u106 106) u120 120)⟩,⟨(R u15 Z768 15),(R u63 Z2820 63),(R (R Z4870 u38 38) u72 72),(R (R (R Z6768 u68 68) u83 83) u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R u127 Z3165 127),(R (R Z5177 u42 42) u106 106),(R (R Z7349 u83 83) u94 94)⟩⟩,⟨⟨(R Z163 u36 36),(R Z2133 u106 106),Z3613,(R (R (R Z5768 u36 36) u42 42) u106 106)⟩,⟨Z618,(R u63 (R u15 Z2421 15) 63),(R (R (R Z4596 u38 38) u42 42) u106 106),(R Z6030 u70 70)⟩,⟨(R u26 Z1291 26),(R u113 Z2958 113),(R (R Z4984 u42 42) u106 106),(R (R Z6834 u68 68) u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z3228 u94 94) u118 118),(R (R Z5598 u36 36) u96 96),(R (R Z7634 u92 92) u94 94)⟩⟩,⟨⟨(R u79 Z341 79),Z2252,Z3663,(R (R (R Z5796 u38 38) u42 42) u106 106)⟩,⟨Z694,(R u49 Z2524 49),(R Z4764 u72 72),(R (R Z6250 u83 83) u94 94)⟩,⟨(R (R Z1389 u83 83) u92 92),(R u127 Z3050 127),(R Z5015 u36 36),(R (R Z6977 u70 70) u92 92)⟩,⟨Z1799,(R u127 Z3257 127),(R (R Z5653 u36 36) u96 96),(R (R Z7683 u92 92) u118 118)⟩⟩,⟨⟨(R (R Z507 u66 66) u106 106),(R Z2294 u106 106),Z3760,(R (R (R Z5820 u42 42) u106 106) u120 120)⟩,⟨(R u79 Z743 79),(R (R Z2645 u83 83) u116 116),(R (R Z4851 u72 72) u96 96),(R Z6563 u118 118)⟩,⟨Z1470,(R (R Z3119 u92 92) u116 116),(R Z5128 u36 36),(R Z7118 u94 94)⟩,⟨Z1901,(R u127 Z3296 127),(R (R (R Z5708 u36 36) u38 38) u96 96),Z1901⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z2027 u104 104),Z3465,(R Z5748 u96 96)⟩,⟨Z581,Z2384,Z3863,Z5864⟩,⟨(R u49 (R u1 Z827 1) 49),Z2860,(R (R (R Z4876 u42 42) u72 72) u106 106),(R Z6813 u68 68)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z3194,(R (R (R Z5447 u42 42) u87 87) u106 106),(R (R (R Z7423 u85 85) u92 92) u94 94)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z2214,Z3618,(R (R (R Z5772 u36 36) u42 42) u106 106)⟩,⟨(R u79 Z645 79),(R u127 (R u79 Z2447 79) 127),(R Z4733 u72 72),(R (R Z6058 u70 70) u94 94)⟩,⟨(R u26 Z1298 26),(R u26 Z2978 26),(R Z4991 u96 96),(R (R Z6875 u68 68) u116 116)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R u63 Z3235 63),(R (R Z5605 u96 96) u120 120),(R (R (R Z7640 u92 92) u94 94) u116 116)⟩⟩,⟨⟨(R u40 Z366 40),Z2274,Z3691,(R (R (R Z5801 u38 38) u42 42) u106 106)⟩,⟨Z710,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R Z4827 u72 72) u96 96),(R (R Z6338 u85 85) u116 116)⟩,⟨(R u26 Z1397 26),(R u127 Z3061 127),(R Z5027 u38 38),(R (R Z6981 u70 70) u92 92)⟩,⟨Z1814,Z3264,(R (R (R Z5665 u36 36) u42 42) u106 106),(R (R Z7687 u92 92) u118 118)⟩⟩,⟨⟨Z512,Z2338,Z3767,(R (R Z5838 u42 42) u106 106)⟩,⟨(R u79 Z748 79),(R (R Z2673 u20 20) u36 36),(R (R (R Z4856 u72 72) u96 96) u120 120),Z6627⟩,⟨(R (R Z1497 u85 85) u94 94),Z3124,Z5137,(R (R Z7126 u94 94) u118 118)⟩,⟨Z1922,Z3321,(R (R Z5715 u36 36) u96 96),Z1922⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u40 Z2040 40),Z3521,(R (R (R (R Z5754 u36 36) u38 38) u42 42) u106 106)⟩,⟨Z590,Z2394,Z3874,(R Z5978 u68 68)⟩,⟨(R Z1153 u24 24),Z2912,(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),(R (R Z6820 u68 68) u92 92)⟩,⟨(R Z1630 u24 24),Z3200,(R (R (R Z5481 u42 42) u87 87) u106 106),(R (R (R Z7432 u85 85) u92 92) u118 118)⟩⟩,⟨⟨(R u65 Z233 65),Z2236,Z3633,(R Z5777 u36 36)⟩,⟨(R u79 Z656 79),Z2492,(R Z4743 u72 72),(R Z6098 u70 70)⟩,⟨(R u26 Z1307 26),(R (R (R Z3015 u90 90) u106 106) u114 114),(R (R Z5003 u38 38) u96 96),(R Z6900 u70 70)⟩,⟨(R (R (R Z1763 u66 66) u106 106) u114 114),(R u127 Z3248 127),(R Z5611 u36 36),(R (R Z7649 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z440 65),Z2278,Z3716,(R Z5807 u38 38)⟩,⟨(R (R Z721 u70 70) u94 94),(R u49 Z2546 49),(R Z4836 u72 72),(R (R Z6450 u92 92) u94 94)⟩,⟨Z1404,Z3085,(R (R Z5038 u42 42) u106 106),(R (R Z7056 u83 83) u92 92)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R u63 Z3268 63),(R (R Z5680 u42 42) u106 106),(R Z7723 u94 94)⟩⟩,⟨⟨(R u79 Z539 79),Z2347,Z3795,(R (R Z5843 u42 42) u106 106)⟩,⟨(R u15 Z759 15),(R (R Z2750 u85 85) u118 118),(R (R Z4860 u36 36) u72 72),(R Z6706 u116 116)⟩,⟨(R u26 Z1506 26),(R u63 Z3128 63),(R (R Z5145 u96 96) u120 120),(R Z7171 u116 116)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z3357,(R (R (R Z5722 u38 38) u96 96) u120 120),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u40 Z1978 40),Z3380,(R (R (R Z5733 u42 42) u96 96) u106 106)⟩,⟨(R u79 Z551 79),Z2364,Z3813,(R (R Z5848 u42 42) u106 106)⟩,⟨(R u15 Z764 15),(R (R Z2778 u22 22) u38 38),(R (R Z4866 u36 36) u72 72),(R (R Z6737 u68 68) u94 94)⟩,⟨Z1516,(R u127 Z3154 127),(R (R Z5173 u42 42) u106 106),(R (R Z7339 u83 83) u92 92)⟩⟩,⟨⟨(R u65 Z129 65),Z2083,Z3575,(R Z5763 u36 36)⟩,⟨(R (R Z615 u68 68) u92 92),(R u63 (R u15 Z2411 15) 63),Z3886,(R (R Z6023 u68 68) u118 118)⟩,⟨(R (R Z1285 u81 81) u90 90),(R u113 Z2947 113),(R (R (R Z4959 u42 42) u87 87) u106 106),(R (R (R Z6827 u68 68) u92 92) u118 118)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z3225 u94 94) u118 118),(R (R (R Z5492 u42 42) u87 87) u106 106),(R Z7631 u116 116)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z2242,Z3644,(R (R (R Z5789 u38 38) u42 42) u106 106)⟩,⟨Z671,(R Z2505 u104 104),(R Z4756 u72 72),Z6167⟩,⟨Z1364,(R u63 Z3037 63),(R Z5011 u96 96),(R (R (R Z6971 u70 70) u92 92) u94 94)⟩,⟨Z1796,(R u127 Z3253 127),(R (R (R Z5635 u42 42) u106 106) u120 120),(R (R Z7679 u92 92) u116 116)⟩⟩,⟨⟨(R u26 Z462 26),(R Z2289 u106 106),Z3739,(R (R Z5817 u42 42) u106 106)⟩,⟨(R u15 Z732 15),(R u49 Z2598 49),(R Z4848 u72 72),(R Z6494 u94 94)⟩,⟨Z1452,Z3100,(R Z5054 u120 120),(R (R Z7115 u92 92) u116 116)⟩,⟨(R Z1894 u38 38),(R u63 Z3274 63),Z5704,(R Z7767 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2022,Z3456,(R (R (R Z5737 u42 42) u96 96) u106 106)⟩,⟨Z565,Z2378,Z3858,Z5853⟩,⟨(R u79 Z785 79),(R u127 Z2846 127),(R (R Z4872 u38 38) u72 72),(R (R (R Z6782 u68 68) u85 85) u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R u127 Z3166 127),Z5189,(R (R (R Z7350 u83 83) u94 94) u116 116)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R Z2134 u106 106),Z3614,(R (R (R Z5769 u36 36) u42 42) u106 106)⟩,⟨(R u15 Z621 15),(R u127 (R u79 Z2437 79) 127),(R (R Z4660 u42 42) u106 106),(R (R Z6042 u70 70) u85 85)⟩,⟨(R u26 Z1292 26),Z2961,Z4987,(R (R Z6835 u68 68) u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z3229 u94 94) u118 118),(R (R Z5599 u38 38) u96 96),(R (R Z7635 u92 92) u94 94)⟩⟩,⟨⟨(R u79 Z344 79),Z2261,Z3665,(R (R (R Z5798 u38 38) u42 42) u106 106)⟩,⟨Z695,(R u113 Z2530 113),(R Z4767 u72 72),(R Z6290 u83 83)⟩,⟨(R Z1390 u92 92),(R u127 Z3051 127),(R Z5017 u36 36),(R (R Z6978 u70 70) u92 92)⟩,⟨Z1808,(R u127 Z3259 127),(R (R (R Z5656 u42 42) u96 96) u106 106),(R Z7684 u92 92)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u90 90) u106 106),Z2317,Z3762,(R (R Z5822 u42 42) u106 106)⟩,⟨(R u79 Z744 79),Z2658,(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),Z6566⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z3121 u92 92) u116 116),(R (R Z5131 u42 42) u106 106),(R Z7119 u94 94)⟩,⟨Z1905,Z3317,(R (R (R (R Z5710 u36 36) u42 42) u96 96) u106 106),Z1905⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z2028 u104 104),Z3498,(R Z5749 u96 96)⟩,⟨Z585,Z2388,Z3864,(R Z5866 u120 120)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u40 Z2862 40),(R Z4881 u72 72),(R Z6817 u68 68)⟩,⟨(R Z1627 u24 24),Z3195,(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),(R (R Z7424 u85 85) u92 92)⟩⟩,⟨⟨(R u1 Z200 1),Z2217,Z3619,(R (R (R Z5773 u36 36) u42 42) u106 106)⟩,⟨(R u79 Z646 79),Z2454,(R Z4738 u72 72),(R (R Z6090 u70 70) u116 116)⟩,⟨(R u26 Z1300 26),Z2992,(R (R Z4995 u42 42) u106 106),(R (R Z6889 u70 70) u92 92)⟩,⟨(R (R Z1735 u36 36) u38 38),(R u63 Z3237 63),(R Z5606 u96 96),(R (R (R Z7641 u92 92) u94 94) u118 118)⟩⟩,⟨⟨Z406,Z2275,Z3694,(R Z5802 u38 38)⟩,⟨(R (R Z718 u70 70) u94 94),(R u49 Z2542 49),(R (R Z4828 u36 36) u72 72),(R (R Z6342 u85 85) u118 118)⟩,⟨(R u26 Z1398 26),(R u127 Z3062 127),(R (R Z5029 u42 42) u106 106),(R (R Z6988 u70 70) u94 94)⟩,⟨Z1815,(R u63 Z3265 63),(R Z5670 u36 36),(R Z7696 u94 94)⟩⟩,⟨⟨(R u15 Z518 15),Z2343,Z3773,(R (R Z5839 u42 42) u106 106)⟩,⟨(R u79 Z751 79),(R u49 Z2706 49),(R (R Z4857 u72 72) u96 96),(R Z6667 u118 118)⟩,⟨(R u26 Z1501 26),(R u63 Z3125 63),(R (R Z5138 u36 36) u96 96),Z7136⟩,⟨Z1923,Z3328,(R (R Z5716 u36 36) u96 96),Z1923⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u40 Z2050 40),Z3524,(R (R Z5756 u36 36) u38 38)⟩,⟨Z595,(R Z2397 u106 106),Z3875,(R (R Z5982 u68 68) u92 92)⟩,⟨Z1235,(R u49 Z2920 49),(R (R (R Z4888 u42 42) u72 72) u106 106),(R (R Z6821 u68 68) u92 92)⟩,⟨(R Z1631 u24 24),Z3201,(R (R (R Z5488 u42 42) u87 87) u106 106),(R (R Z7433 u85 85) u92 92)⟩⟩,⟨⟨(R u65 Z238 65),Z2237,Z3635,(R Z5779 u36 36)⟩,⟨(R u79 Z657 79),(R Z2501 u104 104),(R (R (R Z4744 u42 42) u72 72) u106 106),(R Z6099 u70 70)⟩,⟨(R u26 (R Z1314 u18 18) 26),(R (R (R Z3016 u90 90) u106 106) u114 114),(R (R (R Z5005 u42 42) u96 96) u106 106),(R (R (R Z6934 u70 70) u85 85) u92 92)⟩,⟨Z1765,(R u127 Z3249 127),(R Z5613 u36 36),(R (R Z7650 u92 92) u118 118)⟩⟩,⟨⟨(R u65 Z441 65),Z2285,Z3719,(R (R Z5811 u38 38) u120 120)⟩,⟨(R (R Z722 u70 70) u94 94),(R u49 Z2547 49),(R (R Z4838 u72 72) u96 96),(R Z6454 u92 92)⟩,⟨(R u26 Z1406 26),Z3091,(R (R (R Z5039 u42 42) u106 106) u120 120),(R (R Z7057 u83 83) u94 94)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R u63 Z3269 63),(R (R Z5689 u42 42) u106 106),(R (R Z7727 u94 94) u116 116)⟩⟩,⟨⟨(R u79 Z543 79),Z2348,Z3799,(R (R (R Z5844 u42 42) u106 106) u120 120)⟩,⟨(R u15 Z760 15),Z2755,(R (R (R (R Z4861 u36 36) u42 42) u72 72) u106 106),(R Z6707 u116 116)⟩,⟨(R u26 Z1507 26),(R u63 Z3140 63),(R Z5147 u96 96),(R Z7172 u118 118)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z3359,(R (R Z5723 u38 38) u96 96),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2015,Z3432,(R (R (R Z5734 u42 42) u96 96) u106 106)⟩,⟨(R u79 Z555 79),(R (R Z2374 u38 38) u42 42),Z3816,(R (R Z5849 u42 42) u106 106)⟩,⟨(R u15 Z766 15),(R (R Z2779 u22 22) u38 38),(R (R Z4868 u38 38) u72 72),(R Z6747 u68 68)⟩,⟨(R u26 Z1519 26),(R u127 Z3162 127),(R (R Z5174 u42 42) u106 106),(R (R Z7342 u83 83) u92 92)⟩⟩,⟨⟨(R (R Z139 u68 68) u83 83),(R Z2104 u42 42),Z3589,(R Z5764 u36 36)⟩,⟨(R (R Z616 u68 68) u92 92),(R u63 (R u15 Z2417 15) 63),(R Z4044 u72 72),(R Z6026 u68 68)⟩,⟨(R (R Z1286 u81 81) u90 90),(R u113 Z2953 113),(R Z4980 u96 96),(R (R Z6828 u68 68) u92 92)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z3226 u94 94),(R (R (R Z5493 u42 42) u87 87) u106 106),(R Z7632 u118 118)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z2248,Z3645,(R Z5792 u38 38)⟩,⟨Z688,(R u49 Z2510 49),(R (R Z4757 u72 72) u96 96),(R Z6242 u83 83)⟩,⟨Z1366,(R u127 Z3045 127),(R (R Z5012 u36 36) u38 38),(R (R Z6972 u70 70) u92 92)⟩,⟨Z1797,(R u127 Z3254 127),Z5648,(R (R Z7680 u92 92) u118 118)⟩⟩,⟨⟨(R u26 Z471 26),(R Z2290 u106 106),Z3747,(R (R Z5818 u42 42) u106 106)⟩,⟨(R u15 Z741 15),(R u49 Z2610 49),(R (R (R Z4849 u36 36) u72 72) u96 96),(R (R Z6522 u94 94) u116 116)⟩,⟨Z1464,Z3109,(R (R (R Z5095 u42 42) u87 87) u106 106),(R (R Z7116 u92 92) u118 118)⟩,⟨Z1899,(R u127 Z3291 127),(R Z5705 u120 120),(R Z7768 u118 118)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z2024 u104 104),Z3460,(R Z5743 u96 96)⟩,⟨Z579,Z2382,Z3860,(R Z5854 u120 120)⟩,⟨(R u79 Z788 79),(R u127 Z2849 127),(R (R (R Z4873 u38 38) u72 72) u120 120),(R (R Z6788 u68 68) u85 85)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3177,(R Z5191 u120 120),(R (R Z7352 u83 83) u94 94)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z2193,Z3615,(R (R (R Z5770 u36 36) u42 42) u106 106)⟩,⟨(R u15 Z622 15),(R u127 (R u79 Z2443 79) 127),(R (R (R Z4661 u42 42) u106 106) u120 120),(R Z6050 u70 70)⟩,⟨(R u26 Z1294 26),Z2965,(R Z4988 u120 120),(R (R (R Z6836 u68 68) u94 94) u116 116)⟩,⟨Z1712,(R u63 Z3232 63),(R (R (R Z5601 u42 42) u96 96) u106 106),(R (R Z7638 u92 92) u94 94)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z2263 u36 36) u42 42),Z3689,(R (R (R (R Z5799 u38 38) u42 42) u106 106) u120 120)⟩,⟨Z697,(R u113 Z2531 113),(R (R (R Z4803 u36 36) u72 72) u87 87),(R Z6291 u83 83)⟩,⟨(R (R Z1392 u83 83) u92 92),(R u127 Z3056 127),(R Z5019 u36 36),(R (R (R Z6979 u70 70) u92 92) u116 116)⟩,⟨Z1809,(R u127 Z3261 127),(R Z5659 u96 96),(R (R (R Z7685 u92 92) u116 116) u118 118)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),Z2318,Z3763,Z5823⟩,⟨(R u79 Z745 79),(R (R Z2670 u20 20) u36 36),(R (R Z4853 u72 72) u96 96),Z6567⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z3122 u92 92) u116 116),Z5134,(R Z7123 u94 94)⟩,⟨Z1911,Z3318,(R (R Z5713 u36 36) u96 96),Z1911⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u40 Z2038 40),Z3506,(R (R Z5750 u96 96) u120 120)⟩,⟨Z586,Z2389,Z3866,(R Z5869 u120 120)⟩,⟨(R Z941 u20 20),Z2870,(R (R (R Z4884 u42 42) u72 72) u106 106),(R (R (R Z6818 u68 68) u92 92) u94 94)⟩,⟨(R Z1628 u24 24),Z3196,(R (R (R (R Z5466 u36 36) u42 42) u87 87) u106 106),(R (R Z7429 u85 85) u92 92)⟩⟩,⟨⟨(R u1 Z201 1),Z2224,Z3620,(R Z5775 u36 36)⟩,⟨(R u79 Z647 79),(R u40 Z2465 40),(R (R Z4740 u72 72) u96 96),(R (R Z6094 u70 70) u118 118)⟩,⟨(R u26 Z1301 26),(R (R Z3012 u106 106) u114 114),Z5001,(R (R Z6890 u70 70) u94 94)⟩,⟨(R (R Z1736 u36 36) u42 42),(R u63 Z3242 63),(R (R Z5608 u36 36) u38 38),(R (R Z7642 u92 92) u94 94)⟩⟩,⟨⟨(R u65 Z434 65),Z2276,Z3696,(R Z5803 u38 38)⟩,⟨(R Z719 u70 70),(R u49 Z2543 49),(R (R (R Z4831 u42 42) u72 72) u106 106),Z6410⟩,⟨Z1400,(R u127 Z3063 127),(R (R Z5036 u42 42) u106 106),(R (R (R Z6989 u70 70) u94 94) u116 116)⟩,⟨Z1817,(R u63 Z3266 63),(R Z5671 u36 36),(R Z7701 u94 94)⟩⟩,⟨⟨(R u15 Z519 15),Z2344,Z3793,(R (R (R Z5840 u42 42) u106 106) u120 120)⟩,⟨(R u79 Z754 79),(R u49 Z2707 49),(R (R Z4858 u72 72) u96 96),(R Z6683 u118 118)⟩,⟨Z1503,(R u63 Z3126 63),(R (R (R Z5141 u42 42) u96 96) u106 106),Z7144⟩,⟨Z1955,Z3352,(R (R (R (R Z5718 u38 38) u42 42) u96 96) u106 106),Z1955⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u40 (R (R Z2051 u36 36) u38 38) 40),Z3536,(R (R Z5757 u36 36) u38 38)⟩,⟨Z604,(R Z2399 u106 106),Z3880,(R (R Z5986 u68 68) u94 94)⟩,⟨(R u26 Z1236 26),(R u113 Z2940 113),(R Z4899 u72 72),(R (R Z6824 u68 68) u92 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3209,(R (R (R Z5489 u42 42) u87 87) u106 106),(R (R Z7440 u85 85) u94 94)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z2238,Z3639,(R (R Z5780 u36 36) u120 120)⟩,⟨(R u79 Z658 79),(R Z2502 u104 104),(R Z4747 u72 72),(R Z6106 u83 83)⟩,⟨Z1341,(R (R (R Z3017 u90 90) u106 106) u114 114),(R Z5008 u96 96),(R (R Z6959 u70 70) u92 92)⟩,⟨(R Z1786 u36 36),(R u127 Z3250 127),(R Z5615 u36 36),(R Z7651 u92 92)⟩⟩,⟨⟨(R u65 Z452 65),Z2286,Z3722,(R Z5812 u38 38)⟩,⟨(R (R Z723 u70 70) u94 94),(R u49 Z2549 49),(R (R Z4839 u36 36) u72 72),(R (R Z6482 u92 92) u116 116)⟩,⟨(R u26 Z1407 26),Z3093,(R (R Z5040 u42 42) u106 106),(R Z7067 u83 83)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R u63 Z3270 63),(R (R (R Z5690 u42 42) u106 106) u120 120),(R (R Z7728 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z544 79),Z2351,Z3800,(R (R Z5845 u42 42) u106 106)⟩,⟨(R u15 Z761 15),(R Z2775 u22 22),(R (R Z4862 u36 36) u72 72),(R Z6711 u118 118)⟩,⟨Z1510,(R u127 Z3151 127),(R (R (R Z5150 u36 36) u42 42) u106 106),(R Z7331 u83 83)⟩,⟨(R (R Z1975 u70 70) u118 118),Z3373,(R (R Z5724 u38 38) u96 96),(R (R Z1975 u70 70) u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12903 ok12903)
