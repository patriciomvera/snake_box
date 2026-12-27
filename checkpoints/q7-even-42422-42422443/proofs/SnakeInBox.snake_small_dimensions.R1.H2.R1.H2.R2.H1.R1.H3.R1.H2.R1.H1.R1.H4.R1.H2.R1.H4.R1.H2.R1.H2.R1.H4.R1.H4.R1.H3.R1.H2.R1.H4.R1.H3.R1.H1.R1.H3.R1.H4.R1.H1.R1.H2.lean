import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s29118 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 734172510832263184) (lf 1098989367538155594) (lf 90117)) (node (lf 11142328850567594819598) (lf 1135019265948090384) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106488855) (lf 8043744296414825070664) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955258445950943320) (lf 74774038790152) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5033517067) (lf 1008901984982138926) (lf 5033517067) (lf 5033517067)) (node (lf 7010591510958326464662) (lf 963869282075574312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 74773166325768) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 990893079265738764) (lf 2105591) (lf 2105591))) (node (node (lf 12416376969) (lf 1135014321366990912) (lf 12416376969) (lf 12416376969)) (node (lf 1581217) (lf 8265006131814288850990) (lf 1581217) (lf 1581217)) (node (lf 66528037642313) (lf 115455096930340) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490077) (lf 801731996492808228) (lf 3490077) (lf 3490077))) (node (node (lf 4362346513) (lf 9297861653864642740240) (lf 4362346513) (lf 4362346513)) (node (lf 129207314800843) (lf 1008918478931623990) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990771) (lf 1099000917913403462) (lf 1990771) (lf 1990771)) (node (lf 3277139) (lf 9002839861568947552294) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1335435) (lf 1008895936393117712) (lf 1335435) (lf 1335435)) (node (lf 32439150206995) (lf 9150666003643397701648) (lf 32439150206995) (lf 32439150206995)) (node (lf 1549291054346977352) (lf 1008919579919646798) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1121531563521933496) (lf 909801897425715208) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 13892722831) (lf 1135006073083625524) (lf 13892722831) (lf 13892722831)) (node (lf 12416639157) (lf 1008908577555300392) (lf 12416639157) (lf 12416639157)) (node (lf 13060808272824844976162) (lf 122607492284428) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 8658067569) (lf 127550328438804) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361555) (lf 1117002671837872200) (lf 10537361555) (lf 10537361555)) (node (lf 12027736550504451858438) (lf 7379562419573154644020) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1080992019110461640) (lf 801731999512805414) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457321) (lf 828760191729549348) (lf 3457321) (lf 3457321))) (node (node (lf 1368227) (lf 6715425569931664982032) (lf 1368227) (lf 1368227)) (node (lf 7449731143) (lf 1008918479200059450) (lf 7449731143) (lf 7449731143)) (node (lf 16309182643) (lf 1044957723861254236) (lf 16309182643) (lf 16309182643)) (node (lf 3490145) (lf 1044936275599491114) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1114245) (lf 981874339434151964) (lf 1114245) (lf 1114245)) (node (lf 31339638579237) (lf 7084369465202851627036) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191345281055680184474) (lf 1135039061183922288) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 108856348934156) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422724115) (lf 1116992774085738550) (lf 3422724115) (lf 3422724115)) (node (lf 16845856923) (lf 113263388508200) (lf 16845856923) (lf 16845856923)) (node (lf 1876069) (lf 12818137108) (lf 1876069) (lf 1876069)) (node (lf 17248952513) (lf 7248101396) (lf 17248952513) (lf 17248952513))) (node (node (lf 10478164982626875817996) (lf 1008919577168183374) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 7047028807) (lf 1008918478797406260) (lf 7047028807) (lf 7047028807)) (node (lf 13429788193594314408036) (lf 1099000915765919782) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408183) (lf 1044943972181000228) (lf 3408183) (lf 3408183))) (node (node (lf 127005875364007) (lf 8043600150440423374864) (lf 127005875364007) (lf 127005875364007)) (node (lf 7584096329) (lf 981896881838440512) (lf 7584096329) (lf 7584096329)) (node (lf 16712114405) (lf 1098953083653816328) (lf 16712114405) (lf 16712114405)) (node (lf 3457393) (lf 8560181060790966075442) (lf 3457393) (lf 3457393)))) (node (node (node (lf 7305658333200028598407) (lf 119857706909736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134152768102578) (lf 963882480913006620) (lf 134152768102578) (lf 134152768102578)) (node (lf 139103053766813) (lf 8855446079352376918102) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719069) (lf 828753594659684364) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10182836931262867980292) (lf 112163072270400) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 2072733) (lf 1008926169741606952) (lf 2072733) (lf 2072733)) (node (lf 7986798631) (lf 7248535572) (lf 7986798631) (lf 7986798631)) (node (lf 3326217) (lf 1044943972181000212) (lf 3326217) (lf 3326217))) (node (node (lf 1319055) (lf 1135026965952036954) (lf 1319055) (lf 1319055)) (node (lf 57730333745161) (lf 9298239976024551850036) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943823) (lf 1044957721042681906) (lf 16040943823) (lf 16040943823)) (node (lf 3547567) (lf 134148204101668) (lf 3547567) (lf 3547567))) (node (node (lf 10920724715757726105608) (lf 9150449830861283524624) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 16309215443) (lf 9298167925027583557696) (lf 16309215443) (lf 16309215443)) (node (lf 16712130791) (lf 74772696563720) (lf 16712130791) (lf 16712130791)) (node (lf 3375485) (lf 909828285704781880) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 155659) (lf 819744752043212816) (lf 1099005860212736104) (lf 155659)) (node (lf 1071961176664227982) (lf 8855364976076177129488) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116164807) (lf 8265123239698251857992) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445145505848) (lf 7748434226463977652232) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 111061010333835) (lf 819754099167117364) (lf 111061010333835) (lf 111061010333835)) (node (lf 9076653868811560468630) (lf 864791188308672552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321753) (lf 74773166751752) (lf 6510321753) (lf 6510321753)) (node (lf 2056439) (lf 108858899480588) (lf 2056439) (lf 2056439))) (node (node (lf 12349341846) (lf 927851487487967304) (lf 12349341846) (lf 12349341846)) (node (lf 1728707) (lf 8855337970971087274030) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487820872) (lf 14965997604) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3473695) (lf 1044926379994693668) (lf 3473695) (lf 3473695))) (node (node (lf 10805813393) (lf 864770297587630096) (lf 10805813393) (lf 10805813393)) (node (lf 8043708269824413548682) (lf 9150512902146787754038) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7852679219) (lf 122609640079442) (lf 7852679219) (lf 7852679219)) (node (lf 3490135) (lf 8560280133385698639910) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7158066364012550996100) (lf 89620666974236) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92487031301390908245950482) (lf 864776894657396764) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 104575551798932480008470554) (lf 981902380201885782) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615731) (lf 9002956938666584981512) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892706439) (lf 878307492667850806) (lf 13892706439) (lf 13892706439)) (node (lf 16711622839) (lf 112163071459368) (lf 16711622839) (lf 16711622839)) (node (lf 1876163) (lf 122609640030220) (lf 1876163) (lf 1876163)) (node (lf 8658034785) (lf 801731996492808212) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627475) (lf 117661435715670) (lf 12550627475) (lf 12550627475)) (node (lf 127008023060679) (lf 8855301945472603127860) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 1004411579695415334) (lf 1925227) (lf 1925227)) (node (lf 3326251) (lf 1044932977064558628) (lf 3326251) (lf 3326251))) (node (node (lf 10773348921001831055364) (lf 918833289694183440) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532717199) (lf 8855364999165921312826) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528306159669) (lf 1099005865245966440) (lf 66528306159669) (lf 66528306159669)) (node (lf 3342691) (lf 111056580591658) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4764917767) (lf 1134996726765027356) (lf 4764917767) (lf 4764917767)) (node (lf 64324987412517) (lf 918839887569354780) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810525) (lf 8855401038958056620110) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 7247921164) (lf 2072701) (lf 2072701))) (node (node (lf 5570453523) (lf 878307492936286266) (lf 5570453523) (lf 5570453523)) (node (lf 12953542813) (lf 136353133035560) (lf 12953542813) (lf 12953542813)) (node (lf 7047258149) (lf 122607492284436) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 945853783786012692) (lf 3187075) (lf 3187075))) (node (node (lf 270363) (lf 1117005968225271886) (lf 270363) (lf 270363)) (node (lf 57730333745223) (lf 8265069185507607035956) (lf 57730333745223) (lf 57730333745223)) (node (lf 1639378441600868452) (lf 12818513962) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3391803) (lf 111056580591652) (lf 3391803) (lf 3391803))) (node (node (lf 1035927981061849222) (lf 9297978747454954586128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1513271053890732104) (lf 1135019269169315904) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 16980549813) (lf 828737101985120264) (lf 16980549813) (lf 16980549813)) (node (lf 3277173) (lf 1044932977064869938) (lf 3277173) (lf 3277173)))) (node (node (node (lf 9740205152082650513412) (lf 138549404860456) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 65424633159703) (lf 1117004868243882012) (lf 65424633159703) (lf 65424633159703)) (node (lf 139103322218701) (lf 9150593986731289870426) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153060609606975708) (lf 91266713174028) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3691175943) (lf 963875884313002048) (lf 3691175943) (lf 3691175943)) (node (lf 516151) (lf 1117015860944044072) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 105014500835364) (lf 16577798375) (lf 16577798375)) (node (lf 3260685) (lf 111056580591636) (lf 3260685) (lf 3260685))) (node (node (lf 1269903) (lf 1135030264486920288) (lf 1269903) (lf 1269903)) (node (lf 127556839325832) (lf 7600923349557583544374) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040714415) (lf 1004418177973239864) (lf 16040714415) (lf 16040714415)) (node (lf 3260741) (lf 91265371029542) (lf 3260741) (lf 3260741))) (node (node (lf 10920940896786378424328) (lf 7896107262643771342864) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 16309182611) (lf 963882483865796680) (lf 16309182611) (lf 16309182611)) (node (lf 16577880247) (lf 1098953083654012936) (lf 16577880247) (lf 16577880247)) (node (lf 3473789) (lf 1098979471933505592) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204357) (lf 900809545336029200) (lf 1204357) (lf 1204357)) (node (lf 16174817455) (lf 8855401004873196158992) (lf 16174817455) (lf 16174817455)) (node (lf 1108007568553951382) (lf 8855446071655795523656) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775456441) (lf 9002812823478508863496) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1206980094170578948) (lf 112163273736244) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 66524279136309) (lf 1008906378532012072) (lf 66524279136309) (lf 66524279136309)) (node (lf 1153045214564941984) (lf 74774039224328) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023663) (lf 134148204101644) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 981894680869027912) (lf 1269787) (lf 1269787)) (node (lf 178127595175940) (lf 1008918478394753070) (lf 178127595175940) (lf 178127595175940)) (node (lf 132506789404873) (lf 7248273444) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195173) (lf 101158828195876) (lf 3195173) (lf 3195173))) (node (node (lf 1843361) (lf 963849490866176016) (lf 1843361) (lf 1843361)) (node (lf 14765629642) (lf 9150666024534118629430) (lf 14765629642) (lf 14765629642)) (node (lf 16577896691) (lf 127550328922200) (lf 16577896691) (lf 16577896691)) (node (lf 3391835) (lf 1098969576329019430) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483101701) (lf 878301993364799516) (lf 2483101701) (lf 2483101701)) (node (lf 102816619585683) (lf 1080949679992406044) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439179) (lf 1008926176989413466) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255266907) (lf 8560280116893024223240) (lf 8255266907) (lf 8255266907))) (node (node (lf 1140973581) (lf 112163273752630) (lf 1140973581) (lf 1140973581)) (node (lf 1116998273120780468) (lf 1135012667535654952) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1892547) (lf 7248535564) (lf 1892547) (lf 1892547)) (node (lf 8657838145) (lf 91266713174036) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698373275) (lf 123158993854560) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489772093634) (lf 7896107282434980642868) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742763) (lf 122606687289382) (lf 7315742763) (lf 7315742763)) (node (lf 3457327) (lf 945857082320945188) (lf 3457327) (lf 3457327))) (node (node (lf 30239724216359) (lf 8264952072126085890064) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998018190) (lf 7600959383852160712768) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528306044981) (lf 74768132964360) (lf 66528306044981) (lf 66528306044981)) (node (lf 3309929) (lf 134148204101674) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10134560903) (lf 100066497314856) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864341) (lf 9150449837458353291292) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057693) (lf 9150593980134220103758) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227619436) (lf 101158828146700) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12013756563) (lf 963877535123947578) (lf 12013756563) (lf 12013756563)) (node (lf 2072763) (lf 1080977167783411752) (lf 2072763) (lf 2072763)) (node (lf 958565) (lf 115455096930324) (lf 958565) (lf 958565)) (node (lf 3260675) (lf 1098976173398310932) (lf 3260675) (lf 3260675))) (node (node (lf 221199) (lf 1008923975214694486) (lf 221199) (lf 221199)) (node (lf 860233) (lf 8855401024664405458996) (lf 860233) (lf 860233)) (node (lf 7584210991) (lf 134153237332010) (lf 7584210991) (lf 7584210991)) (node (lf 3522875) (lf 127550328864804) (lf 3522875) (lf 3522875))) (node (node (lf 57727112241189) (lf 8264979093723850162192) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 8043744292016778559552) (lf 1728595) (lf 1728595)) (node (lf 8121147507) (lf 74774038609928) (lf 8121147507) (lf 8121147507)) (node (lf 3375481) (lf 1044932977333436466) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13490004101) (lf 864786796906020910) (lf 13490004101) (lf 13490004101)) (node (lf 93696104730989123407757334) (lf 8855446047466539712540) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353181) (lf 9150666047623862812768) (lf 16980353181) (lf 16980353181)) (node (lf 1007735) (lf 134148203560972) (lf 1007735) (lf 1007735))) (node (node (lf 1237127) (lf 1008911880586788928) (lf 1237127) (lf 1237127)) (node (lf 1564855) (lf 1135043453861691432) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 6375686180) (lf 16040911015) (lf 16040911015)) (node (lf 3490067) (lf 7248478228) (lf 3490067) (lf 3490067))) (node (node (lf 1826967) (lf 6641530507245635469328) (lf 1826967) (lf 1826967)) (node (lf 50033081278475) (lf 918844287360761910) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211049) (lf 105015709368376) (lf 7584211049) (lf 7584211049)) (node (lf 3211591) (lf 801731999043043366) (lf 3211591) (lf 3211591))) (node (node (lf 10994736881380318601250) (lf 9150485859658302554128) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1802450) (lf 1117004871196672072) (lf 1802450) (lf 1802450)) (node (lf 9150697582724241866934) (lf 8117315064743311228936) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3383707) (lf 1098979471933669432) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 927831143100301328) (lf 1204359) (lf 1204359)) (node (lf 131954281660560) (lf 9298140877041540218896) (lf 131954281660560) (lf 131954281660560)) (node (lf 66526963769431) (lf 9298239987019668127816) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956185273) (lf 828737105475076104) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5301723147) (lf 981891933230809140) (lf 5301723147) (lf 5301723147)) (node (lf 35737953542185) (lf 864793387331960872) (lf 35737953542185) (lf 35737953542185)) (node (lf 876645) (lf 6375637004) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 101158828146708) (lf 1958079) (lf 1958079))) (node (node (lf 3959644179) (lf 1080973869248479267) (lf 3959644179) (lf 3959644179)) (node (lf 56630687883271) (lf 7379517383576880857140) (lf 56630687883271) (lf 56630687883271)) (node (lf 136904835899593) (lf 134155384815652) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326245) (lf 5905924132) (lf 3326245) (lf 3326245))) (node (node (lf 303139) (lf 1116971880478474256) (lf 303139) (lf 303139)) (node (lf 14765629642) (lf 918844287629197370) (lf 14765629642) (lf 14765629642)) (node (lf 16577880275) (lf 14966161496) (lf 16577880275) (lf 16577880275)) (node (lf 3318163) (lf 1098976173398310954) (lf 3318163) (lf 3318163)))) (node (node (node (lf 106501) (lf 900809546141335580) (lf 106501) (lf 106501)) (node (lf 8929043885775664726162) (lf 918833290499489820) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510733373595) (lf 1080987069562355808) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 2416082956) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731956873) (lf 981891933365026870) (lf 9731956873) (lf 9731956873)) (node (lf 11585104751532957909018) (lf 1008916274136809512) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990851) (lf 6375637012) (lf 1990851) (lf 1990851)) (node (lf 17249018097) (lf 108856349114388) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143888187405) (lf 136353133387896) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486466157489704943750) (lf 9150485879449511854132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 1044957720237375526) (lf 16040943819) (lf 16040943819)) (node (lf 3375413) (lf 101162317971492) (lf 3375413) (lf 3375413))) (node (node (lf 56628540153895) (lf 6863008529720864587792) (lf 56628540153895) (lf 56628540153895)) (node (lf 5302198289) (lf 9150485886046581620800) (lf 5302198289) (lf 5302198289)) (node (lf 16712114419) (lf 828737101985054728) (lf 16712114419) (lf 16712114419)) (node (lf 3309933) (lf 8560118010396182773810) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13355835527) (lf 109964249595944) (lf 13355835527) (lf 13355835527)) (node (lf 12416622771) (lf 8265042150715703230492) (lf 12416622771) (lf 12416622771)) (node (lf 16980353243) (lf 8265123247394833252438) (lf 16980353243) (lf 16980353243)) (node (lf 14020102025498824900700) (lf 127550328438796) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 29139004465171) (lf 1135009371618508858) (lf 29139004465171) (lf 29139004465171)) (node (lf 2072769) (lf 1008923970718318632) (lf 2072769) (lf 2072769)) (node (lf 16376463589) (lf 14965997588) (lf 16376463589) (lf 16376463589)) (node (lf 3326211) (lf 1044936275599491092) (lf 3326211) (lf 3326211))) (node (node (lf 778255) (lf 1135024764781297750) (lf 778255) (lf 778255)) (node (lf 7047028745) (lf 8855446060660679245876) (lf 7047028745) (lf 7047028745)) (node (lf 16175194347) (lf 105015306551346) (lf 16175194347) (lf 16175194347)) (node (lf 3440961) (lf 120953527566372) (lf 3440961) (lf 3440961))) (node (node (lf 31338833158153) (lf 7896071233846752313360) (lf 31338833158153) (lf 31338833158153)) (node (lf 1522266157846519826) (lf 8265123235300205346880) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 7986896951) (lf 801715503818375176) (lf 7986896951) (lf 7986896951)) (node (lf 3506553) (lf 891813887195267128) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2885787659) (lf 112163273687086) (lf 2885787659) (lf 2885787659)) (node (lf 101717107859607) (lf 819754091852234792) (lf 101717107859607) (lf 101717107859607)) (node (lf 778331) (lf 122606687084582) (lf 778331) (lf 778331)) (node (lf 974943) (lf 1098976173398310924) (lf 974943) (lf 974943))) (node (node (lf 14429642899) (lf 1080971125838446656) (lf 14429642899) (lf 14429642899)) (node (lf 1441222253865320504) (lf 9150404811357684154414) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1908841) (lf 122607492284452) (lf 1908841) (lf 1908841)) (node (lf 3293461) (lf 127550597431316) (lf 3293461) (lf 3293461))) (node (node (lf 1318945) (lf 7600761199080276983824) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 9150485880549023481910) (lf 120410416455883) (lf 120410416455883)) (node (lf 13577380161132323242088) (lf 1004423676470984774) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490127) (lf 9002812839971183280166) (lf 3490127) (lf 3490127))) (node (node (lf 1433647) (lf 981896878617214992) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 8265069196502723313736) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 828737101985300488) (lf 66528306077753) (lf 66528306077753)) (node (lf 3506559) (lf 1044943972449714246) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 155653) (lf 89619861667856) (lf 1098993765584830546) (lf 155653)) (node (lf 11745419407) (lf 7896134284241535614992) (lf 11745419407) (lf 11745419407)) (node (lf 65426915254295) (lf 8265105225299742343240) (lf 65426915254295) (lf 65426915254295)) (node (lf 113643749955258445950943288) (lf 1098953083654062088) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 80396297311661228071944203) (lf 1080959579020197934) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 9076653869361651925158) (lf 1008905279020367912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 122604673597448) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 1044936275599491084) (lf 2105583) (lf 2105583))) (node (node (lf 12416458889) (lf 112163609141320) (lf 12416458889) (lf 12416458889)) (node (lf 2105537) (lf 918844286823890990) (lf 2105537) (lf 2105537)) (node (lf 66528037642281) (lf 122609640030244) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522845) (lf 828753594659684388) (lf 3522845) (lf 3522845))) (node (node (lf 6509830161) (lf 783705503087001616) (lf 6509830161) (lf 6509830161)) (node (lf 120410416439435) (lf 1080976072969682998) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986913395) (lf 122609103208522) (lf 7986913395) (lf 7986913395)) (node (lf 3293523) (lf 8560181054193896308774) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1597579) (lf 1080953530431176720) (lf 1597579) (lf 1597579)) (node (lf 63225878454323) (lf 9298239956233342550032) (lf 63225878454323) (lf 63225878454323)) (node (lf 1549304248486510664) (lf 1080977173957705806) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 1153058410315186360) (lf 8560199052099731406856) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11745222795) (lf 1135014320561684532) (lf 11745222795) (lf 11745222795)) (node (lf 136901614297269) (lf 1080966172666970152) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892581) (lf 105015708942348) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 7248052244) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361547) (lf 1135017068199903304) (lf 10537361547) (lf 10537361547)) (node (lf 118211393167559) (lf 918839889179967540) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117020816129425608) (lf 1004400584578973734) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162411) (lf 891810587452260388) (lf 3162411) (lf 3162411))) (node (node (lf 1466531) (lf 6862999522521609830416) (lf 1466531) (lf 1466531)) (node (lf 100949364644899552838074382) (lf 1117004870257147962) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224480056519836713138) (lf 122610311331932) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3514795) (lf 101162317971498) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 981891931620196380) (lf 1105927) (lf 1105927)) (node (lf 31339638579221) (lf 918834390011133980) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029675162) (lf 1135043459230433400) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 115454224007180) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570207763) (lf 1135007172595253302) (lf 5570207763) (lf 5570207763)) (node (lf 1126004372998078618) (lf 119860458373160) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315726437) (lf 6375686164) (lf 7315726437) (lf 7315726437)) (node (lf 17248821441) (lf 134148203560980) (lf 17248821441) (lf 17248821441))) (node (node (lf 14832345243) (lf 1008919579315667022) (lf 14832345243) (lf 14832345243)) (node (lf 4899528713) (lf 1080976072835465268) (lf 4899528713) (lf 4899528713)) (node (lf 1639371844329750628) (lf 101159298072618) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3424567) (lf 108858899480612) (lf 3424567) (lf 3424567))) (node (node (lf 819750800901554310) (lf 8264961079325340647440) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6510157841) (lf 1008918479602712640) (lf 6510157841) (lf 6510157841)) (node (lf 136905641205941) (lf 74769206771720) (lf 136905641205941) (lf 136905641205941)) (node (lf 3482023) (lf 891810590002561074) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 123156241842216) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 981896879422521372) (lf 1499191) (lf 1499191)) (node (lf 15101305037) (lf 9298167937122211463254) (lf 15101305037) (lf 15101305037)) (node (lf 17249050869) (lf 91265370996748) (lf 17249050869) (lf 17249050869))) (node (node (lf 1243022086335799300) (lf 112163273834560) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 1135012671697354908) (lf 1080983764853276712) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 6912794663) (lf 14966161428) (lf 6912794663) (lf 6912794663)) (node (lf 3440907) (lf 108858899480596) (lf 3440907) (lf 3440907))) (node (node (lf 1564833) (lf 1080987066810892384) (lf 1564833) (lf 1564833)) (node (lf 128106595147913) (lf 9298276004821570879540) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943791) (lf 122607492759602) (lf 16040943791) (lf 16040943791)) (node (lf 3178821) (lf 801731996492840998) (lf 3178821) (lf 3178821))) (node (node (lf 10920940896786378440740) (lf 9298023783451228373008) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14430134419) (lf 9150666030031676768320) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 990866690986508296) (lf 16712130775) (lf 16712130775)) (node (lf 3391869) (lf 8560235107285029503032) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 9518673074317735018500) (lf 837759150552727568) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 1581231) (lf 9150512881256066826256) (lf 1581231) (lf 1581231)) (node (lf 118211661586583) (lf 8855419050058031251528) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955257345633878072) (lf 801715506368626696) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 15944059559947) (lf 864790095440904244) (lf 15944059559947) (lf 15944059559947)) (node (lf 1515577) (lf 900819985864507432) (lf 1515577) (lf 1515577)) (node (lf 106390194929471084095537184) (lf 122604674023432) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056431) (lf 127550328864780) (lf 2056431) (lf 2056431))) (node (node (lf 12349259912) (lf 963880277192015907) (lf 12349259912) (lf 12349259912)) (node (lf 21744091208) (lf 9150485876150976970798) (lf 21744091208) (lf 21744091208)) (node (lf 108807456308923179341512744) (lf 122610311200804) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490079) (lf 91266713174052) (lf 3490079) (lf 3490079))) (node (node (lf 15100813469) (lf 900799095143464976) (lf 15100813469) (lf 15100813469)) (node (lf 8634004080183119200394) (lf 8043744286519220420662) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986896979) (lf 1044957723190165586) (lf 7986896979) (lf 7986896979)) (node (lf 3211609) (lf 990883184735125542) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1089541) (lf 783715955829489692) (lf 1089541) (lf 1089541)) (node (lf 102816619602099) (lf 900805692213231644) (lf 102816619602099) (lf 102816619602099)) (node (lf 104576584825608357357961242) (lf 1008923977966157910) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 1044909887320686600) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892968591) (lf 900819991971561526) (lf 13892968591) (lf 13892968591)) (node (lf 12953526453) (lf 1008911876090232872) (lf 12953526453) (lf 12953526453)) (node (lf 1876131) (lf 12818513932) (lf 1876131) (lf 1876131)) (node (lf 8658034753) (lf 828753594659684372) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111123) (lf 117661435977814) (lf 14698111123) (lf 14698111123)) (node (lf 118210990497927) (lf 9150449850652492824628) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449976939) (lf 945860936248999974) (lf 7449976939) (lf 7449976939)) (node (lf 3359023) (lf 97863783039012) (lf 3359023) (lf 3359023))) (node (node (lf 88255274414891845003001860) (lf 7600869285471334072336) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1071978770998051014) (lf 8265123232001670463546) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727329415221) (lf 1099005867393450088) (lf 68727329415221) (lf 68727329415221)) (node (lf 3424615) (lf 127550328864810) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4765048839) (lf 1135014318951071772) (lf 4765048839) (lf 4765048839)) (node (lf 64324987412501) (lf 7600923335263932383260) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057755) (lf 8265123242996786741326) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084845) (lf 134148203380748) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 82814444134824463330082835) (lf 900827140340645946) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16980123835) (lf 138552156323880) (lf 16980123835) (lf 16980123835)) (node (lf 7852630117) (lf 101159298072596) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 97862440861716) (lf 3219847) (lf 3219847))) (node (node (lf 270359) (lf 1135020366734786638) (lf 270359) (lf 270359)) (node (lf 48933166964745) (lf 8855364995867386429492) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 14965997610) (lf 1957999) (lf 1957999)) (node (lf 3440955) (lf 115454627168292) (lf 3440955) (lf 3440955))) (node (node (lf 8486322024707295297670) (lf 7084387473004291375120) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513262256589701136) (lf 8265069192104676802624) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 16443547829) (lf 891787497707831304) (lf 16443547829) (lf 16443547829)) (node (lf 3309941) (lf 1098976173398622258) (lf 3309941) (lf 3309941)))) (node (node (node (lf 9731907719) (lf 810743601377476654) (lf 9731907719) (lf 9731907719)) (node (lf 93694038668630720082395158) (lf 1135019266753396764) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709890863261) (lf 9298167939321234718810) (lf 123709890863261) (lf 123709890863261)) (node (lf 1056891) (lf 1098969576328445964) (lf 1056891) (lf 1056891))) (node (node (lf 5838921751) (lf 963877535526600768) (lf 5838921751) (lf 5838921751)) (node (lf 516143) (lf 1135030259721961512) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 91265840758820) (lf 15638257863) (lf 15638257863)) (node (lf 3293453) (lf 115454627168276) (lf 3293453) (lf 3293453))) (node (node (lf 1564827) (lf 1117024659922944112) (lf 1564827) (lf 1564827)) (node (lf 127556839325832) (lf 8265006136212335362102) (lf 127556839325832) (lf 127556839325832)) (node (lf 1974385) (lf 101161445818424) (lf 1974385) (lf 1974385)) (node (lf 3293509) (lf 1044926379994726438) (lf 3293509) (lf 3293509))) (node (node (lf 32438747488267) (lf 8043681215233716191248) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929206034056095482002) (lf 981896882375311432) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 747672307753074696) (lf 16577781975) (lf 16577781975)) (node (lf 3506557) (lf 990893080339775544) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335429) (lf 900827137522073616) (lf 1335429) (lf 1335429)) (node (lf 1581201) (lf 8265123208911926280208) (lf 1581201) (lf 1581201)) (node (lf 1108007568553853078) (lf 9150593976835685220424) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956283625) (lf 7305739390291907379208) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1171471) (lf 927840490224205876) (lf 1171471) (lf 1171471)) (node (lf 35737953558569) (lf 1080963973643681832) (lf 35737953558569) (lf 35737953558569)) (node (lf 1153045214564941984) (lf 12817956876) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023647) (lf 91262015537172) (lf 2023647) (lf 2023647))) (node (node (lf 1946378259) (lf 981894683016511560) (lf 1946378259) (lf 1946378259)) (node (lf 21744091140) (lf 1080976072432812078) (lf 21744091140) (lf 21744091140)) (node (lf 136904835915977) (lf 12818677796) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227941) (lf 108856349114404) (lf 3227941) (lf 3227941))) (node (node (lf 15100813457) (lf 981863889644093456) (lf 15100813457) (lf 15100813457)) (node (lf 14765629642) (lf 7379562422871689527354) (lf 14765629642) (lf 14765629642)) (node (lf 16846332147) (lf 127558314950744) (lf 16846332147) (lf 16846332147)) (node (lf 3440987) (lf 828760191729549354) (lf 3440987) (lf 3440987)))) (node (node (node (lf 73733) (lf 837759151358033948) (lf 73733) (lf 73733)) (node (lf 133603213631667) (lf 1116978477548240924) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139091) (lf 1080983771027472474) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 1044909887589253128) (lf 8255135803) (lf 8255135803))) (node (node (lf 1140957193) (lf 927841589735833654) (lf 1140957193) (lf 1140957193)) (node (lf 1531963) (lf 112163608395816) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 134153237331980) (lf 1892515) (lf 1892515)) (node (lf 17249050873) (lf 1098969576328445972) (lf 17249050873) (lf 17249050873))) (node (node (lf 8043618171440365453450) (lf 123158994116704) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7896134315035445444742) (lf 8043681235024925491252) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449960491) (lf 1004423674323501094) (lf 7449960491) (lf 7449960491)) (node (lf 3506479) (lf 101160975794212) (lf 3506479) (lf 3506479))) (node (node (lf 25841275035655) (lf 8855247882485865283600) (lf 25841275035655) (lf 25841275035655)) (node (lf 8781650092016033906830) (lf 7896107289032050409536) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329300533) (lf 74769206706184) (lf 68727329300533) (lf 68727329300533)) (node (lf 3342697) (lf 7305739413381651562546) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11208302727) (lf 102265520603176) (lf 11208302727) (lf 11208302727)) (node (lf 64324987297813) (lf 918844285615931420) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101305051) (lf 9298167932724164952142) (lf 15101305051) (lf 15101305051)) (node (lf 14020102025499227619420) (lf 108856349065228) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14161240211) (lf 981886984287633466) (lf 14161240211) (lf 14161240211)) (node (lf 16980074653) (lf 1117005965339246632) (lf 16980074653) (lf 16980074653)) (node (lf 7852564517) (lf 122609640030228) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 891813885987192852) (lf 3285391) (lf 3285391))) (node (node (lf 778267) (lf 1008923977362178134) (lf 778267) (lf 778267)) (node (lf 598025) (lf 8265123228703135580212) (lf 598025) (lf 598025)) (node (lf 7449960495) (lf 134155384815658) (lf 7449960495) (lf 7449960495)) (node (lf 3350935) (lf 7248478244) (lf 3350935) (lf 3350935))) (node (node (lf 31338833174537) (lf 7379562399781945344016) (lf 31338833174537) (lf 31338833174537)) (node (lf 63228026216531) (lf 8265105220901695832128) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147479) (lf 1098953083653881864) (lf 8121147479) (lf 8121147479)) (node (lf 3408249) (lf 9003056040948131495986) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13490069641) (lf 878307492130979886) (lf 13490069641) (lf 13490069641)) (node (lf 101717107957927) (lf 9150666010240467468316) (lf 101717107957927) (lf 101717107957927)) (node (lf 9298167940976811278492) (lf 9298240000213807661152) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1007727) (lf 828760191729549324) (lf 1007727) (lf 1007727))) (node (node (lf 1499287) (lf 1008913531800387648) (lf 1499287) (lf 1499287)) (node (lf 1564847) (lf 6715425586424339398702) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 14965620772) (lf 16577781959) (lf 16577781959)) (node (lf 3178773) (lf 134148203937812) (lf 3178773) (lf 3178773))) (node (node (lf 1564815) (lf 7084252365015470014480) (lf 1564815) (lf 1564815)) (node (lf 1486246157188972619) (lf 7896107283534492270646) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 7584194665) (lf 1004418178912763974) (lf 7584194665) (lf 7584194665)) (node (lf 3260743) (lf 8117369124431514189862) (lf 3260743) (lf 3260743))) (node (node (lf 10994736874783047434250) (lf 9298059812248247402512) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16376365266) (lf 1135019269706186824) (lf 16376365266) (lf 16376365266)) (node (lf 2039929) (lf 8560036922513145774088) (lf 2039929) (lf 2039929)) (node (lf 3408255) (lf 8560199086184591867974) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335431) (lf 927848735286345744) (lf 1335431) (lf 1335431)) (node (lf 1466419) (lf 8855446040869469945872) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 9298276015816687157320) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315284712) (lf 891787498916200456) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3154239495) (lf 1008905283517022260) (lf 3154239495) (lf 3154239495)) (node (lf 66524816023605) (lf 900822184887795752) (lf 66524816023605) (lf 66524816023605)) (node (lf 876647) (lf 105014500835340) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 108856349065236) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107127827) (lf 1080973872671359048) (lf 6107127827) (lf 6107127827)) (node (lf 12027736550504854519879) (lf 8264961099116549947444) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 136905372803273) (lf 105014500868134) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162407) (lf 127550328487972) (lf 3162407) (lf 3162407))) (node (node (lf 319523) (lf 1134986279256391696) (lf 319523) (lf 319523)) (node (lf 1802445) (lf 8265042167208377647162) (lf 1802445) (lf 1802445)) (node (lf 16577880243) (lf 134153237332056) (lf 16577880243) (lf 16577880243)) (node (lf 3375457) (lf 891813885987192874) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483200005) (lf 112160655302684) (lf 2483200005) (lf 2483200005)) (node (lf 8929061900174174208146) (lf 8264952078723155656732) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003407855819) (lf 1117015866581385312) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 91262015406092) (lf 16980598971) (lf 16980598971))) (node (node (lf 87970662170760) (lf 1008906383028650038) (lf 87970662170760) (lf 87970662170760)) (node (lf 11585104751532957843482) (lf 1080973869248479272) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990819) (lf 14965571604) (lf 1990819) (lf 1990819)) (node (lf 17249018081) (lf 115454224187412) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129237020685) (lf 136353133650040) (lf 51129237020685) (lf 51129237020685)) (node (lf 1646665) (lf 927853685504589876) (lf 1646665) (lf 1646665)) (node (lf 16846250187) (lf 105014501408806) (lf 16846250187) (lf 16846250187)) (node (lf 3424565) (lf 1098979471933243428) (lf 3424565) (lf 3424565))) (node (node (lf 56628003266567) (lf 7084369458605781860368) (lf 56628003266567) (lf 56628003266567)) (node (lf 7584096335) (lf 9298059838636526469184) (lf 7584096335) (lf 7584096335)) (node (lf 136905641320629) (lf 74772696367112) (lf 136905641320629) (lf 136905641320629)) (node (lf 3342701) (lf 828760195219259442) (lf 3342701) (lf 3342701)))) (node (node (node (lf 11208417415) (lf 13691543592) (lf 11208417415) (lf 11208417415)) (node (lf 134702591025331) (lf 8855337961075482624028) (lf 134702591025331) (lf 134702591025331)) (node (lf 14832853149) (lf 8855419057754612645974) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245789) (lf 7248052236) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1243008891726479364) (lf 900825483422728227) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16980123805) (lf 1080981565829988392) (lf 16980123805) (lf 16980123805)) (node (lf 1892455) (lf 127556167467028) (lf 1892455) (lf 1892455)) (node (lf 3490055) (lf 101162317971476) (lf 3490055) (lf 3490055))) (node (node (lf 86441664369572614215221262) (lf 1135024766928781398) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7047159881) (lf 9150593965840568942644) (lf 7047159881) (lf 7047159881)) (node (lf 16175194343) (lf 122607492595762) (lf 16175194343) (lf 16175194343)) (node (lf 3473729) (lf 1098999263142838308) (lf 3473729) (lf 3473729))) (node (node (lf 57728185999397) (lf 8043645186436697161744) (lf 57728185999397) (lf 57728185999397)) (node (lf 1522279351986053138) (lf 8855419045659984740416) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 7986798647) (lf 828737101985251336) (lf 7986798647) (lf 7986798647)) (node (lf 3539321) (lf 8560181064089500958776) (lf 3539321) (lf 3539321)))) (node (node (node (lf 5033271307) (lf 927837191689322542) (lf 5033271307) (lf 5033271307)) (node (lf 135802102669479) (lf 864790088797028392) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 122607492390962) (lf 778327) (lf 778327)) (node (lf 909407) (lf 891813885987192844) (lf 909407) (lf 909407))) (node (node (lf 12282159239) (lf 1116998271643877440) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705568800) (lf 7379535394676855488558) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 62129454243881) (lf 101161445556260) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326229) (lf 1099005860212703252) (lf 3326229) (lf 3326229))) (node (node (lf 2214830097) (lf 8043483056850111528976) (lf 2214830097) (lf 2214830097)) (node (lf 129206509478091) (lf 9298059833138968330294) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194345) (lf 1044943972181205062) (lf 16175194345) (lf 16175194345)) (node (lf 3211601) (lf 828753596807315494) (lf 3211601) (lf 3211601))) (node (node (lf 25841409253391) (lf 1008918476381487120) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106587207) (lf 8855365006862502707272) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528305946681) (lf 909801896485928968) (lf 66528305946681) (lf 66528305946681)) (node (lf 3539327) (lf 9003056051943247773766) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 90119) (lf 783715955024183312) (lf 127550597431384) (lf 90119)) (node (lf 16040452263) (lf 8043708236831480463376) (lf 16040452263) (lf 16040452263)) (node (lf 65426781003799) (lf 8855401035659521736776) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445950812216) (lf 6789203534629336137736) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13624270987) (lf 1116988376039227438) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925142) (lf 1080962874132037672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827023) (lf 1004393985495842824) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 101162317971468) (lf 2105567) (lf 2105567))) (node (node (lf 101165808402568) (lf 112163609403464) (lf 101165808402568) (lf 101165808402568)) (node (lf 1630403) (lf 7896107279136445759534) (lf 1630403) (lf 1630403)) (node (lf 62129453998121) (lf 12818513956) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359007) (lf 91265370996772) (lf 3359007) (lf 3359007))) (node (node (lf 6510092321) (lf 810727101253877776) (lf 6510092321) (lf 6510092321)) (node (lf 129207314768011) (lf 1117004869988712502) (lf 129207314768011) (lf 129207314768011)) (node (lf 8255348851) (lf 1044957722653294666) (lf 8255348851) (lf 8255348851)) (node (lf 3342675) (lf 1044926379995103270) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1335443) (lf 1116982327450206224) (lf 1335443) (lf 1335443)) (node (lf 32439284424723) (lf 9298275985030361579536) (lf 32439284424723) (lf 32439284424723)) (node (lf 1549304248956297288) (lf 1117005970976735310) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 1153058410180968632) (lf 909801898767892488) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 13892706443) (lf 837769597188259894) (lf 13892706443) (lf 13892706443)) (node (lf 12953526455) (lf 1116994970222805032) (lf 12953526455) (lf 12953526455)) (node (lf 1925349) (lf 122608834625548) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 134148203511828) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550643867) (lf 113263389204558) (lf 12550643867) (lf 12550643867)) (node (lf 127007486189767) (lf 7600923348458071916596) (lf 127007486189767) (lf 127007486189767)) (node (lf 1117024664621465800) (lf 860288695038050342) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3260715) (lf 945853783786012708) (lf 3260715) (lf 3260715))) (node (node (lf 29139809902597) (lf 7084360451406527102992) (lf 29139809902597) (lf 29139809902597)) (node (lf 131405532717255) (lf 1135019268766662714) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 127550597431391) (lf 2007157) (lf 2007157)) (node (lf 3162467) (lf 1098979471933243434) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2617319431) (lf 1008895937198424092) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864371) (lf 9150404801462079504412) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956933029609626) (lf 8043744299713359953998) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 5905743884) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422740499) (lf 1135014320695902262) (lf 3422740499) (lf 3422740499)) (node (lf 12953542837) (lf 123158993305640) (lf 12953542837) (lf 12953542837)) (node (lf 7852597349) (lf 14965620756) (lf 7852597349) (lf 7852597349)) (node (lf 9482761497348356702400) (lf 828760191729549332) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 14832378013) (lf 1080977171206242382) (lf 14832378013) (lf 14832378013)) (node (lf 5973286983) (lf 1117004869854494772) (lf 5973286983) (lf 5973286983)) (node (lf 1639378441600868458) (lf 105015708942378) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3522871) (lf 1098987168514752548) (lf 3522871) (lf 3522871))) (node (node (lf 1035927981531652258) (lf 8855256889685120040976) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7583899665) (lf 1080976073640771648) (lf 7583899665) (lf 7583899665)) (node (lf 16712114357) (lf 74769609424904) (lf 16712114357) (lf 16712114357)) (node (lf 3539313) (lf 9002902918560800620594) (lf 3539313) (lf 3539313)))) (node (node (node (lf 22541129293831) (lf 131948911853603) (lf 22541129293831) (lf 22541129293831)) (node (lf 31339772796967) (lf 1008918477186793500) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980386013) (lf 9150666042126304673878) (lf 16980386013) (lf 16980386013)) (node (lf 17249050845) (lf 990883183660941324) (lf 17249050845) (lf 17249050845))) (node (node (lf 1237015) (lf 927847087293972544) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 1117012562409111592) (lf 532543) (lf 532543)) (node (lf 108203214782563847118569510) (lf 134148203995156) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3178765) (lf 1098987168514752532) (lf 3178765) (lf 3178765))) (node (node (lf 1826977) (lf 1117015863829921888) (lf 1826977) (lf 1826977)) (node (lf 15570903238) (lf 7379562420672666271798) (lf 15570903238) (lf 15570903238)) (node (lf 16040911055) (lf 1099000916571226162) (lf 16040911055) (lf 16040911055)) (node (lf 3195205) (lf 828753594659717158) (lf 3195205) (lf 3195205))) (node (node (lf 10920940888539839889416) (lf 918844284810625040) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 16309248211) (lf 9298239982621621616704) (lf 16309248211) (lf 16309248211)) (node (lf 16712130743) (lf 1044909887320260616) (lf 16712130743) (lf 16712130743)) (node (lf 3416479) (lf 1044936275599753272) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 864780748316999696) (lf 1106053) (lf 1106053)) (node (lf 1433745) (lf 9298086833846011674640) (lf 1433745) (lf 1433745)) (node (lf 1108007568553951430) (lf 9150566955237920948296) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775554793) (lf 8560090965708674318344) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15944059559941) (lf 900818892459933748) (lf 15944059559941) (lf 15944059559941)) (node (lf 35737953558581) (lf 112162400288808) (lf 35737953558581) (lf 35737953558581)) (node (lf 140752589668572) (lf 1004423672310235144) (lf 140752589668572) (lf 140752589668572)) (node (lf 2056415) (lf 7248478220) (lf 2056415) (lf 2056415))) (node (node (lf 101165808402568) (lf 963880282359513160) (lf 101165808402568) (lf 101165808402568)) (node (lf 21743861764) (lf 9298059828740921819182) (lf 21743861764) (lf 21743861764)) (node (lf 108807751456828358694338600) (lf 127556167467044) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522847) (lf 1098969576328445988) (lf 3522847) (lf 3522847))) (node (node (lf 1319057) (lf 112159850037264) (lf 1319057) (lf 1319057)) (node (lf 8634058123378647646346) (lf 8265105215404137693238) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7718199347) (lf 122609640243282) (lf 7718199347) (lf 7718199347)) (node (lf 3277145) (lf 1044926380263669798) (lf 3277145) (lf 3277145)))) (node (node (node (lf 872488965) (lf 810737553593761820) (lf 872488965) (lf 872488965)) (node (lf 133602945179827) (lf 112160655343644) (lf 133602945179827) (lf 133602945179827)) (node (lf 104576584825608357357895706) (lf 1080981572004216918) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 74774039166984) (lf 8389615675) (lf 8389615675))) (node (node (lf 7600842263877932630150) (lf 900827140072210486) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711622837) (lf 1080969471201902632) (lf 16711622837) (lf 16711622837)) (node (lf 1925351) (lf 122610311200780) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 91265370996756) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627467) (lf 119860458971226) (lf 12550627467) (lf 12550627467)) (node (lf 127008023109831) (lf 918844287226544180) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255283307) (lf 1004418176765280294) (lf 8255283307) (lf 8255283307)) (node (lf 3408175) (lf 1098976173398310948) (lf 3408175) (lf 3408175))) (node (node (lf 10773348927598900822020) (lf 7896017190651223769104) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 999912930287337614) (lf 8855446063959214129210) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867109) (lf 134153237332076) (lf 68727597867109) (lf 68727597867109)) (node (lf 3506535) (lf 7248478250) (lf 3506535) (lf 3506535)))) (node (node (node (lf 79187223900077411688054791) (lf 95668450738216) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 31339638464533) (lf 8265006121918684200988) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555816989) (lf 8855419053356566134862) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732084829) (lf 91262015537164) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12013723795) (lf 112163273785402) (lf 12013723795) (lf 12013723795)) (node (lf 1532085) (lf 963883575726948392) (lf 1532085) (lf 1532085)) (node (lf 893029) (lf 122607894986772) (lf 893029) (lf 893029)) (node (lf 3227907) (lf 1044932977064558612) (lf 3227907) (lf 3227907))) (node (node (lf 778273) (lf 981902377450422358) (lf 778273) (lf 778273)) (node (lf 57729259986953) (lf 9150512901047276126260) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584211047) (lf 122610311200810) (lf 7584211047) (lf 7584211047)) (node (lf 3473723) (lf 115455969345572) (lf 3473723) (lf 3473723))) (node (node (lf 31338833174565) (lf 918836588229115920) (lf 31338833174565) (lf 31338833174565)) (node (lf 1513271052682723344) (lf 8855365002464456196160) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 9298276040563618513076) (lf 74772696432648) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3342709) (lf 8560280139982768406578) (lf 3342709) (lf 3342709)))) (node (node (node (lf 13490004103) (lf 819750800632234030) (lf 13490004103) (lf 13490004103)) (node (lf 93696104730989123407855654) (lf 8265069172313467502620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353229) (lf 9150666044325327929434) (lf 16980353229) (lf 16980353229)) (node (lf 1056887) (lf 101158828195852) (lf 1056887) (lf 1056887))) (node (node (lf 10256777044238822162438) (lf 981890282822516800) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1581247) (lf 1117024657037197352) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 122606686879780) (lf 15638257831) (lf 15638257831)) (node (lf 3326221) (lf 120952453791764) (lf 3326221) (lf 3326221))) (node (node (lf 1237135) (lf 1135043456478969976) (lf 1237135) (lf 1237135)) (node (lf 15570903176) (lf 8855301946572114755638) (lf 15570903176) (lf 15570903176)) (node (lf 62129856946281) (lf 122607895248952) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342661) (lf 1098969576328478758) (lf 3342661) (lf 3342661))) (node (node (lf 58827831894059) (lf 8265042144118633463824) (lf 58827831894059) (lf 58827831894059)) (node (lf 16443482323) (lf 1008918480139583560) (lf 16443482323) (lf 16443482323)) (node (lf 16577781943) (lf 6789149491433807593480) (lf 16577781943) (lf 16577781943)) (node (lf 3539325) (lf 1044936275868319800) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597573) (lf 112161125957648) (lf 1597573) (lf 1597573)) (node (lf 1974465) (lf 8855419019271705673744) (lf 1974465) (lf 1974465)) (node (lf 9076798001593970114710) (lf 9298167929425630068808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283577) (lf 828737104132898824) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3154255887) (lf 963877534721294388) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023607) (lf 1116992771199516712) (lf 66524816023607) (lf 66524816023607)) (node (lf 140752589668512) (lf 6375505932) (lf 140752589668512) (lf 140752589668512)) (node (lf 2023615) (lf 2818867220) (lf 2023615) (lf 2023615))) (node (node (lf 3959660571) (lf 1008916278633300040) (lf 3959660571) (lf 3959660571)) (node (lf 1630279) (lf 6863008549512073887796) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 7248535588) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260709) (lf 111055640805412) (lf 3260709) (lf 3260709))) (node (node (lf 15101075617) (lf 1008885487810969616) (lf 15101075617) (lf 15101075617)) (node (lf 1679562) (lf 8265006138411358617658) (lf 1679562) (lf 1679562)) (node (lf 16443662547) (lf 12818677848) (lf 16443662547) (lf 16443662547)) (node (lf 3490139) (lf 97862440861738) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 864780749122306076) (lf 1409392645) (lf 1409392645)) (node (lf 6863008549520194945170) (lf 918829991964557340) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510733439131) (lf 1117012568046501978) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 9003056017858387312648) (lf 16980599027) (lf 16980599027))) (node (node (lf 2214731789) (lf 963877534855512118) (lf 2214731789) (lf 2214731789)) (node (lf 32439015923739) (lf 927851479636181032) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 134155384815628) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 97859890659348) (lf 17249050865) (lf 17249050865))) (node (node (lf 1286173) (lf 131955086876784) (lf 1286173) (lf 1286173)) (node (lf 8486430125394151096454) (lf 8265042163909842763828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255266859) (lf 1044940128051331110) (lf 8255266859) (lf 8255266859)) (node (lf 3522863) (lf 990893079265738788) (lf 3522863) (lf 3522863))) (node (node (lf 56628003282983) (lf 9150395787665754980368) (lf 56628003282983) (lf 56628003282983)) (node (lf 6510207049) (lf 8265042170506912530496) (lf 6510207049) (lf 6510207049)) (node (lf 13724936103172250681444) (lf 747672307484426248) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3178861) (lf 7748461271151486107698) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13355786375) (lf 105564055535656) (lf 13355786375) (lf 13355786375)) (node (lf 11363716797751741530148) (lf 7600959364060951412764) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 123709890977997) (lf 9150666037728258162766) (lf 123709890977997) (lf 123709890977997)) (node (lf 14020102025499227553884) (lf 115454224138252) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14161436819) (lf 1008908582051905594) (lf 14161436819) (lf 14161436819)) (node (lf 1581237) (lf 1135020364117164072) (lf 1581237) (lf 1581237)) (node (lf 827429) (lf 12818513940) (lf 827429) (lf 827429)) (node (lf 3293443) (lf 909828284765110292) (lf 3293443) (lf 3293443))) (node (node (lf 188431) (lf 1117010366271782998) (lf 188431) (lf 188431)) (node (lf 7047159881) (lf 8855419039062914973748) (lf 7047159881) (lf 7047159881)) (node (lf 7449927727) (lf 1004411580500721714) (lf 7449927727) (lf 7449927727)) (node (lf 3375425) (lf 134148203937828) (lf 3375425) (lf 3375425))) (node (node (lf 57728185999399) (lf 918839886764048400) (lf 57728185999399) (lf 57728185999399)) (node (lf 50033618214931) (lf 8855401031261475225664) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147447) (lf 747672307484622856) (lf 8121147447) (lf 8121147447)) (node (lf 3424633) (lf 1098976173398786098) (lf 3424633) (lf 3424633)))) (node (node (node (lf 900799099506311300) (lf 900815593925050414) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101717107957911) (lf 9298275991627431346204) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 9298276029010826690656) (lf 1826911) (lf 1826911)) (node (lf 1007711) (lf 1044932977064558604) (lf 1007711) (lf 1007711))) (node (node (lf 1761431) (lf 1080969471201902627) (lf 1761431) (lf 1761431)) (node (lf 1581121) (lf 8264952088618760306734) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 105015306240036) (lf 16577781927) (lf 16577781927)) (node (lf 3227925) (lf 1044956066809085972) (lf 3227925) (lf 3227925))) (node (node (lf 1826959) (lf 7379400270195359711248) (lf 1826959) (lf 1826959)) (node (lf 1486246156383641610) (lf 8265042165009354391606) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 8657969261) (lf 108858027212870) (lf 8657969261) (lf 8657969261)) (node (lf 3162443) (lf 8560090982201348735014) (lf 3162443) (lf 3162443))) (node (node (lf 10994736881380117200906) (lf 927853683088670736) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1999058) (lf 7896134315027861192776) (lf 1999058) (lf 1999058)) (node (lf 66528440295513) (lf 747672312182259720) (lf 66528440295513) (lf 66528440295513)) (node (lf 3441023) (lf 1044943972181147718) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597575) (lf 963859940119330832) (lf 1597575) (lf 1597575)) (node (lf 32439284441139) (lf 9150593946049359642640) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526963769417) (lf 963883583645859918) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445854497302812360888) (lf 8560181037701221892104) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5301723143) (lf 1080962874132037667) (lf 5301723143) (lf 5301723143)) (node (lf 66524279119913) (lf 112162668757032) (lf 66524279119913) (lf 66524279119913)) (node (lf 942183) (lf 122606686879756) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 115454224138260) (lf 2105473) (lf 2105473))) (node (node (lf 3959644171) (lf 1080973874818842696) (lf 3959644171) (lf 3959644171)) (node (lf 12027664488512367419398) (lf 8855274923874838855732) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 9150666052579048063176) (lf 122606686912550) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375401) (lf 7248101412) (lf 3375401) (lf 3375401))) (node (node (lf 352291) (lf 6641611572038928285712) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 927853685907243066) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 134148203995224) (lf 16846315731) (lf 16846315731)) (node (lf 3408225) (lf 945857082320945194) (lf 3408225) (lf 3408225)))) (node (node (node (lf 172037) (lf 112163273539612) (lf 172037) (lf 172037)) (node (lf 8929061901273685835922) (lf 8855247889082935050268) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410684874907) (lf 1135030265090900064) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 97859890479116) (lf 16846315739) (lf 16846315739))) (node (node (lf 1204243) (lf 1008913531129298998) (lf 1204243) (lf 1204243)) (node (lf 12550824091) (lf 1117002666804314152) (lf 12550824091) (lf 12550824091)) (node (lf 1597603) (lf 105014500835348) (lf 1597603) (lf 1597603)) (node (lf 17249018049) (lf 5905924116) (lf 17249018049) (lf 17249018049))) (node (node (lf 10477894764999764770828) (lf 138552156643452) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 598087) (lf 963882482523619380) (lf 598087) (lf 598087)) (node (lf 137454927306954) (lf 122606687453222) (lf 137454927306954) (lf 137454927306954)) (node (lf 3506485) (lf 909835981346619428) (lf 3506485) (lf 3506485))) (node (node (lf 88859811120685952352403462) (lf 7379517363785671557136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6510206993) (lf 927853686309896256) (lf 6510206993) (lf 6510206993)) (node (lf 16980549875) (lf 1044909887320064008) (lf 16980549875) (lf 16980549875)) (node (lf 3285391) (lf 9002839868166017318962) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355901063) (lf 113260637044776) (lf 13355901063) (lf 13355901063)) (node (lf 16443154611) (lf 9298059818845317169180) (lf 16443154611) (lf 16443154611)) (node (lf 139103053766861) (lf 9150566962934502342742) (lf 139103053766861) (lf 139103053766861)) (node (lf 16980599029) (lf 134148203511820) (lf 16980599029) (lf 16980599029))) (node (node (lf 1243022086335799314) (lf 900825489529700416) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 1482909) (lf 1117010363385823272) (lf 1482909) (lf 1482909)) (node (lf 7047274567) (lf 127558314950676) (lf 7047274567) (lf 7047274567)) (node (lf 3211529) (lf 1098979471933243412) (lf 3211529) (lf 3211529))) (node (node (lf 1319067) (lf 1008926174237950042) (lf 1319067) (lf 1319067)) (node (lf 5973286921) (lf 9298167918430513791028) (lf 5973286921) (lf 5973286921)) (node (lf 16175194319) (lf 1004423675128807474) (lf 16175194319) (lf 16175194319)) (node (lf 3506497) (lf 127550597431332) (lf 3506497) (lf 3506497))) (node (node (lf 57727112224777) (lf 8265006115321614434320) (lf 57727112224777) (lf 57727112224777)) (node (lf 1522279352254488594) (lf 8855446067257749012544) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 7986667575) (lf 891787497707962376) (lf 7986667575) (lf 7986667575)) (node (lf 3187075) (lf 891813888537444408) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2885804043) (lf 963865988708352046) (lf 2885804043) (lf 2885804043)) (node (lf 100617327796375) (lf 900818886352863272) (lf 100617327796375) (lf 100617327796375)) (node (lf 778319) (lf 74773166194696) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 945857082320945164) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642887) (lf 1116999922857476160) (lf 14429642887) (lf 14429642887)) (node (lf 1441222253865320480) (lf 7379562416274619760686) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 66527500754985) (lf 122608834625572) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277079) (lf 134148204101652) (lf 3277079) (lf 3277079))) (node (node (lf 4362346525) (lf 8264843985735028801552) (lf 4362346525) (lf 4362346525)) (node (lf 113813212455051) (lf 927853685638807606) (lf 113813212455051) (lf 113813212455051)) (node (lf 17248952553) (lf 1044957722384859206) (lf 17248952553) (lf 17248952553)) (node (lf 3244369) (lf 8560118003799113007142) (lf 3244369) (lf 3244369))) (node (node (lf 61026049810447) (lf 1080976070419546128) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426915254355) (lf 9150512912042392404040) (lf 65426915254355) (lf 65426915254355)) (node (lf 70926621024345) (lf 74772696612872) (lf 70926621024345) (lf 70926621024345)) (node (lf 107214463729699) (lf 1098987168515063878) (lf 107214463729699) (lf 107214463729699)))))) (node (node (node (node (node (lf 155655) (lf 810737552788455440) (lf 134148204101720) (lf 155655)) (node (lf 16040452239) (lf 8265069165716397735952) (lf 16040452239) (lf 16040452239)) (node (lf 103367511432038389123694614) (lf 9298122893429356281928) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 113643491687329514818043960) (lf 7305712368694143107080) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 13624369291) (lf 1135002774548742190) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651826838) (lf 837769590141796392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 1004411577682149384) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 1098979471933243404) (lf 2105535) (lf 2105535))) (node (node (lf 10738647176) (lf 927851485340483656) (lf 10738647176) (lf 10738647176)) (node (lf 1663171) (lf 8265042160611307880494) (lf 1663171) (lf 1663171)) (node (lf 66527500509225) (lf 6376063012) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408159) (lf 990883183660941348) (lf 3408159) (lf 3408159))) (node (node (lf 1319069) (lf 819734300642836496) (lf 1319069) (lf 1319069)) (node (lf 8634058124478226456770) (lf 1135019268498227254) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7852679251) (lf 115461539430482) (lf 7852679251) (lf 7852679251)) (node (lf 3424599) (lf 91266713583654) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597587) (lf 1134996725959720976) (lf 1597587) (lf 1597587)) (node (lf 63225878470707) (lf 819740897712603164) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133398278219) (lf 1135020369486250062) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 945830694444744712) (lf 2056315) (lf 2056315))) (node (node (lf 11745222791) (lf 864791194952532022) (lf 11745222791) (lf 11745222791)) (node (lf 136902151184567) (lf 900825483422728232) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990885) (lf 115461539381260) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 91262283989012) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698127515) (lf 113263389466702) (lf 14698127515) (lf 14698127515)) (node (lf 113812943986823) (lf 8265006135112823734324) (lf 113812943986823) (lf 113812943986823)) (node (lf 1117024664621449416) (lf 1004403883113906214) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3309867) (lf 97862440861732) (lf 3309867) (lf 3309867))) (node (node (lf 55528894308389) (lf 7379508356586416799760) (lf 55528894308389) (lf 55528894308389)) (node (lf 113813078204559) (lf 8265069188806141919290) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867123) (lf 127558314983528) (lf 68727597867123) (lf 68727597867123)) (node (lf 3309923) (lf 1044943972181000234) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4764803079) (lf 1116982328255512604) (lf 4764803079) (lf 4764803079)) (node (lf 29140480991253) (lf 7379562406379015110684) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956382669815962) (lf 8265105228598277226574) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 127550328307724) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570224147) (lf 864793393975787578) (lf 5570224147) (lf 5570224147)) (node (lf 1581243) (lf 131955086458920) (lf 1581243) (lf 1581243)) (node (lf 860261) (lf 97862910623764) (lf 860261) (lf 860261)) (node (lf 3162371) (lf 891810587452260372) (lf 3162371) (lf 3162371))) (node (node (lf 120957017759898) (lf 1080977173353726030) (lf 120957017759898) (lf 120957017759898)) (node (lf 7047028807) (lf 1135019268364009524) (lf 7047028807) (lf 7047028807)) (node (lf 1639378441399517284) (lf 122608834625578) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3359035) (lf 945866977925742628) (lf 3359035) (lf 3359035))) (node (node (lf 1035923583015338118) (lf 9150404794865009737744) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7584096273) (lf 1117004870659801152) (lf 7584096273) (lf 7584096273)) (node (lf 16980549861) (lf 801715503818244104) (lf 16980549861) (lf 16980549861)) (node (lf 3391859) (lf 990889780731117618) (lf 3391859) (lf 3391859)))) (node (node (node (lf 40134926016521) (lf 131952334995496) (lf 40134926016521) (lf 40134926016521)) (node (lf 65424633258007) (lf 1080976071224852508) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101304989) (lf 8855446081551400173658) (lf 15101304989) (lf 15101304989)) (node (lf 16980549853) (lf 1044926379994693644) (lf 16980549853) (lf 16980549853))) (node (node (lf 3691175955) (lf 927848738507571264) (lf 3691175955) (lf 3691175955)) (node (lf 516155) (lf 1080987063388209192) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 134155384815636) (lf 16040927463) (lf 16040927463)) (node (lf 3244301) (lf 945866977925742612) (lf 3244301) (lf 3244301))) (node (node (lf 1269911) (lf 1135030262339436640) (lf 1269911) (lf 1269911)) (node (lf 13490503816) (lf 918839889314185270) (lf 13490503816) (lf 13490503816)) (node (lf 16040911023) (lf 1004411580903374904) (lf 16040911023) (lf 16040911023)) (node (lf 3227973) (lf 891803990382428198) (lf 3227973) (lf 3227973))) (node (node (lf 10920940896786378440712) (lf 7600959357463881646096) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14698569875) (lf 927853686846767176) (lf 14698569875) (lf 14698569875)) (node (lf 16577880279) (lf 74774038741000) (lf 16577880279) (lf 16577880279)) (node (lf 3441021) (lf 101162318233656) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1138821) (lf 878307490117713936) (lf 1138821) (lf 1138821)) (node (lf 1974447) (lf 8265105194513416765456) (lf 1974447) (lf 1974447)) (node (lf 999917328870719638) (lf 9298140907827865796680) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775554745) (lf 801715507710803976) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1206973497100812292) (lf 900827139937992756) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 31339772813353) (lf 963870381587218472) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709958095008) (lf 1044957718224109576) (lf 123709958095008) (lf 123709958095008)) (node (lf 2056383) (lf 127550597431308) (lf 2056383) (lf 2056383))) (node (node (lf 12349341832) (lf 963880284506996808) (lf 12349341832) (lf 12349341832)) (node (lf 178127595175940) (lf 927853685101936686) (lf 178127595175940) (lf 178127595175940)) (node (lf 136905372803303) (lf 127558314950692) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178789) (lf 97859890659364) (lf 3178789) (lf 3178789))) (node (node (lf 1581217) (lf 927820693310341136) (lf 1581217) (lf 1581217)) (node (lf 8634058124478159274122) (lf 9150593966940080570422) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 111830139851395719213236274) (lf 1099000918718709842) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3359067) (lf 9003056034351061729318) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409359877) (lf 819744752848519196) (lf 1409359877) (lf 1409359877)) (node (lf 133602810945683) (lf 1008892084880736284) (lf 133602810945683) (lf 133602810945683)) (node (lf 104576584825607806998102042) (lf 1135024767532761174) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8255332443) (lf 1098953083654438920) (lf 8255332443) (lf 8255332443))) (node (node (lf 1187857) (lf 112162401181750) (lf 1187857) (lf 1187857)) (node (lf 16711688377) (lf 1116998268757737512) (lf 16711688377) (lf 16711688377)) (node (lf 1990887) (lf 127558314950668) (lf 1990887) (lf 1990887)) (node (lf 8657969217) (lf 1044926379994693652) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111115) (lf 119860459233370) (lf 14698111115) (lf 14698111115)) (node (lf 127007486173319) (lf 7600959377255090946100) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315742795) (lf 105014501244966) (lf 7315742795) (lf 7315742795)) (node (lf 3440943) (lf 891813885987192868) (lf 3440943) (lf 3440943))) (node (node (lf 1368103) (lf 8043591143241168617488) (lf 1368103) (lf 1368103)) (node (lf 1071978770998050958) (lf 918844288031850560) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867061) (lf 134155384815724) (lf 68727597867061) (lf 68727597867061)) (node (lf 3211625) (lf 134148203937834) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9597689991) (lf 98966985670696) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864357) (lf 8855301932278463594524) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725718605853) (lf 8855446074954330406990) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 97859890610188) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161207443) (lf 927843788759089210) (lf 14161207443) (lf 14161207443)) (node (lf 1532061) (lf 1008919572671741992) (lf 1532061) (lf 1532061)) (node (lf 7315693605) (lf 122608834625556) (lf 7315693605) (lf 7315693605)) (node (lf 3252619) (lf 97863783038996) (lf 3252619) (lf 3252619))) (node (node (lf 221207) (lf 981902379597906006) (lf 221207) (lf 221207)) (node (lf 729161) (lf 8265105214304626065460) (lf 729161) (lf 729161)) (node (lf 7584211023) (lf 127558314950698) (lf 7584211023) (lf 7584211023)) (node (lf 3506491) (lf 120952453791780) (lf 3506491) (lf 3506491))) (node (node (lf 22542605918217) (lf 8043618164838932889616) (lf 22542605918217) (lf 22542605918217)) (node (lf 1513271053890682896) (lf 9150512907644345892928) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 2023543) (lf 1044909887320129544) (lf 2023543) (lf 2023543)) (node (lf 3252619) (lf 990889781804892210) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9731907717) (lf 837765199141748782) (lf 9731907717) (lf 9731907717)) (node (lf 93696104730989123407855638) (lf 8855364982673246896156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832738461) (lf 9298239996915272777818) (lf 14832738461) (lf 14832738461)) (node (lf 1056863) (lf 5905924108) (lf 1056863) (lf 1056863))) (node (node (lf 1237139) (lf 981891934036115520) (lf 1237139) (lf 1237139)) (node (lf 1564859) (lf 1135039055815114792) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 12818137124) (lf 16040911047) (lf 16040911047)) (node (lf 3490065) (lf 127550328864788) (lf 3490065) (lf 3490065))) (node (node (lf 1564823) (lf 702640709391581200) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 9150449851752004452406) (lf 1663051) (lf 1663051)) (node (lf 7584211053) (lf 1044936275599810616) (lf 7584211053) (lf 7584211053)) (node (lf 3162439) (lf 6789203551122010554406) (lf 3162439) (lf 3162439))) (node (node (lf 10994520702000933650442) (lf 8855337954478412857360) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16376365266) (lf 1080976074177642568) (lf 16376365266) (lf 16376365266)) (node (lf 16577650871) (lf 747672310840082440) (lf 16577650871) (lf 16577650871)) (node (lf 3359103) (lf 9003056044246666379320) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138823) (lf 112163273441296) (lf 1138823) (lf 1138823)) (node (lf 1974417) (lf 9150566924451595370512) (lf 1974417) (lf 1974417)) (node (lf 53332287348809) (lf 9150666034429723279432) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905641238713) (lf 8560117987306438590472) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5301739535) (lf 981883685752750132) (lf 5301739535) (lf 5301739535)) (node (lf 66524279136297) (lf 1135007169977434152) (lf 66524279136297) (lf 66524279136297)) (node (lf 843877) (lf 12818087948) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 97859890610196) (lf 1958111) (lf 1958111))) (node (node (lf 6107144219) (lf 1008916280780783688) (lf 6107144219) (lf 6107144219)) (node (lf 47834057990151) (lf 7084369478396991160372) (lf 47834057990151) (lf 47834057990151)) (node (lf 132506789388489) (lf 14966161444) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309861) (lf 115454224187428) (lf 3309861) (lf 3309861))) (node (node (lf 1335331) (lf 1080943082922639376) (lf 1335331) (lf 1335331)) (node (lf 14765629642) (lf 8855301948771138011194) (lf 14765629642) (lf 14765629642)) (node (lf 16443662515) (lf 7248535640) (lf 16443662515) (lf 16443662515)) (node (lf 3539291) (lf 1044932977064558634) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483134469) (lf 878307490923020316) (lf 2483134469) (lf 2483134469)) (node (lf 8929061901273753084066) (lf 7379508363183486566428) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 138003542139083) (lf 1135026966556016730) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 1098953083654602760) (lf 16980599019) (lf 16980599019))) (node (node (lf 10035172900632860393480) (lf 981884785264377910) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11585104751532957909034) (lf 963880277192015912) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1925283) (lf 12818087956) (lf 1925283) (lf 1925283)) (node (lf 17249050849) (lf 101158828195860) (lf 17249050849) (lf 17249050849))) (node (node (lf 15944730714125) (lf 131955087138928) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466154191170060422) (lf 8855337974269622157364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7181262891) (lf 1044926379995160614) (lf 7181262891) (lf 7181262891)) (node (lf 3162419) (lf 1044936275599491108) (lf 3162419) (lf 3162419))) (node (node (lf 30239321546759) (lf 9297969740255699828752) (lf 30239321546759) (lf 30239321546759)) (node (lf 7583948873) (lf 8855337980866691924032) (lf 7583948873) (lf 7583948873)) (node (lf 13724918087124272316468) (lf 801715503818178568) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3244397) (lf 828760193877082162) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11208351879) (lf 109962102112296) (lf 11208351879) (lf 11208351879)) (node (lf 11363716797751741530132) (lf 8043681221830785957916) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14832853197) (lf 9298239990318203011150) (lf 14832853197) (lf 14832853197)) (node (lf 14020088513050675347548) (lf 5905874956) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 945853788618670227) (lf 1116994973108994106) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1581213) (lf 981902372551442472) (lf 1581213) (lf 1581213)) (node (lf 16443580645) (lf 6376062996) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 101160975794196) (lf 3318163) (lf 3318163))) (node (node (lf 778263) (lf 1117010368419266646) (lf 778263) (lf 778263)) (node (lf 5973286921) (lf 9150566944242804670516) (lf 5973286921) (lf 5973286921)) (node (lf 7449731119) (lf 1004418177570586674) (lf 7449731119) (lf 7449731119)) (node (lf 3408193) (lf 1044956066809085988) (lf 3408193) (lf 3408193))) (node (node (lf 57727112241161) (lf 7600923328666862616592) (lf 57727112241161) (lf 57727112241161)) (node (lf 1522279352254513235) (lf 9150548936441364922432) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 7986896983) (lf 74769609555976) (lf 7986896983) (lf 7986896983)) (node (lf 3449251) (lf 7453376419664914595896) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138699) (lf 112161864310830) (lf 1138699) (lf 1138699)) (node (lf 135802102669491) (lf 1008901980485435432) (lf 135802102669491) (lf 135802102669491)) (node (lf 794719) (lf 9298276037806919712880) (lf 794719) (lf 794719)) (node (lf 974959) (lf 97863783038988) (lf 974959) (lf 974959))) (node (node (lf 12282159251) (lf 1080969474624847936) (lf 12282159251) (lf 12282159251)) (node (lf 1441187619047669792) (lf 7379517380278345973806) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15503777959) (lf 97862910623780) (lf 15503777959) (lf 15503777959)) (node (lf 3277077) (lf 120953527566356) (lf 3277077) (lf 3277077))) (node (node (lf 8191210140627507527822) (lf 918820095554453520) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1486246157188947978) (lf 8855337975369133785142) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 8657969257) (lf 122608834773062) (lf 8657969257) (lf 8657969257)) (node (lf 3293515) (lf 801732000385220646) (lf 3293515) (lf 3293515))) (node (node (lf 90068884532267569981440010) (lf 963882480107700240) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1999068) (lf 8043708267617806041160) (lf 1999068) (lf 1999068)) (node (lf 66528306077785) (lf 9002758780282980319240) (lf 66528306077785) (lf 66528306077785)) (node (lf 3473791) (lf 990900776921169990) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204363) (lf 981874338628845584) (lf 1204363) (lf 1204363)) (node (lf 63225610018867) (lf 9298167898639304491024) (lf 63225610018867) (lf 63225610018867)) (node (lf 12691900407449987498056) (lf 981897982155374670) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1153058410315284664) (lf 9002902895471056437256) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5301985295) (lf 1080971125033140276) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023593) (lf 963872580610506792) (lf 66524816023593) (lf 66524816023593)) (node (lf 942187) (lf 105015306240012) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 5905874964) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107389979) (lf 1117002669690388552) (lf 6107389979) (lf 6107389979)) (node (lf 12027736546106405347334) (lf 9150422829054728552500) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1117024664621465828) (lf 860285396503117862) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424553) (lf 134148203560996) (lf 3424553) (lf 3424553))) (node (node (lf 417827) (lf 918829991159250960) (lf 417827) (lf 417827)) (node (lf 5302214727) (lf 981896881435787322) (lf 5302214727) (lf 5302214727)) (node (lf 16846315699) (lf 1044956066809110620) (lf 16846315699) (lf 16846315699)) (node (lf 3440993) (lf 101160975794218) (lf 3440993) (lf 3440993)))) (node (node (node (lf 303109) (lf 963877533110681628) (lf 303109) (lf 303109)) (node (lf 1482805) (lf 9150395794262824747036) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675210) (lf 1117024662674407536) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 101158828015628) (lf 16846315707) (lf 16846315707))) (node (node (lf 1543675923) (lf 1080963977066709046) (lf 1543675923) (lf 1543675923)) (node (lf 16845856947) (lf 1135017065582231592) (lf 16845856947) (lf 16845856947)) (node (lf 8929278100447367282850) (lf 122606686879764) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952545) (lf 127550328487956) (lf 17248952545) (lf 17248952545))) (node (node (lf 10478164982626875818004) (lf 138552156905596) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5973286983) (lf 981896881033134132) (lf 5973286983) (lf 5973286983)) (node (lf 68727060930667) (lf 1098983323579875366) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359031) (lf 108857557303332) (lf 3359031) (lf 3359031))) (node (node (lf 100617059360903) (lf 918834389205827600) (lf 100617059360903) (lf 100617059360903)) (node (lf 7583948817) (lf 963882483328925760) (lf 7583948817) (lf 7583948817)) (node (lf 16980582645) (lf 74774038544392) (lf 16980582645) (lf 16980582645)) (node (lf 3441009) (lf 7748524321546269409330) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13356032135) (lf 117658683621416) (lf 13356032135) (lf 13356032135)) (node (lf 16443187381) (lf 927853683893977116) (lf 16443187381) (lf 16443187381)) (node (lf 121510733389981) (lf 9298140915524447191126) (lf 121510733389981) (lf 121510733389981)) (node (lf 16980599005) (lf 801731996492808204) (lf 16980599005) (lf 16980599005))) (node (node (lf 1243022085866012676) (lf 900827140743299136) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 2072757) (lf 1135024762163740712) (lf 2072757) (lf 2072757)) (node (lf 7047274535) (lf 12818677780) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 909835981346619412) (lf 3293449) (lf 3293449))) (node (node (lf 1319063) (lf 1008926176385433690) (lf 1319063) (lf 1319063)) (node (lf 7047028745) (lf 9150666023434607001652) (lf 7047028745) (lf 7047028745)) (node (lf 16175194287) (lf 1044940128856637490) (lf 16175194287) (lf 16175194287)) (node (lf 3522881) (lf 1099005860212703268) (lf 3522881) (lf 3522881))) (node (node (lf 57728185999369) (lf 8855301925681393827856) (lf 57728185999369) (lf 57728185999369)) (node (lf 14698602707) (lf 9150593972437638709312) (lf 14698602707) (lf 14698602707)) (node (lf 16712130803) (lf 909801896485879816) (lf 16712130803) (lf 16712130803)) (node (lf 3219847) (lf 7748542339243313807416) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2885902347) (lf 981880387217866798) (lf 2885902347) (lf 2885902347)) (node (lf 135801968418983) (lf 112162266054696) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843423) (lf 122604673466376) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 101160975794188) (lf 2105595) (lf 2105595))) (node (node (lf 14429905047) (lf 1135012670153392192) (lf 14429905047) (lf 14429905047)) (node (lf 1581241) (lf 918839888777314350) (lf 1581241) (lf 1581241)) (node (lf 66527500738601) (lf 115461539381284) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391773) (lf 91262283989028) (lf 3391773) (lf 3391773))) (node (node (lf 6509830173) (lf 8855139796094808195088) (lf 6509830173) (lf 6509830173)) (node (lf 129206375243915) (lf 981896881167351862) (lf 129206375243915) (lf 129206375243915)) (node (lf 140753663541480) (lf 122608834936902) (lf 140753663541480) (lf 140753663541480)) (node (lf 3162451) (lf 828753598149492774) (lf 3162451) (lf 3162451))) (node (node (lf 11142328850567594852366) (lf 1117004867438575632) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106587159) (lf 9298086864632337252424) (lf 48934106587159) (lf 48934106587159)) (node (lf 66527500640313) (lf 1044909887320309768) (lf 66527500640313) (lf 66527500640313)) (node (lf 109964249595939) (lf 111057922883658) (lf 109964249595939) (lf 109964249595939)))))))
set_option maxRecDepth 524288 in
private def p29118 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaea217c479085d10ae23c842a880f11ec20343a388fa0e8a245c477091543fe0c290fea0571204815449588fe125286dc1a121b542f624190bca11f13dc84751238d62402a85bc537216d4236183908ca12716848495107899e415a83ac2e720e908261798208876712141d9443f890210fa1c7c307071d0e261838388870f0c1c1c343ad890a0eb21d5c48507550ec624283b085070bc4141428785e20a1a144c2f105110b0e17782c2839306840e441c5834207120e5c1a1039508d60d182348473068c11c43eb86120faa0e1c1a103850cde1828336882b120c20a44138906104a208c48308210a061788280850b0bc4142423d834608f211bc1a3046d08ee0d1823a86730c1419c4335860a0cd2198c30506610cce182833287170c1c1c5438d860e0e32206c4830819103e241840e952b157454a44478902111a221c481088511062408440888b1204222448f88fe123a246c47f0919124e23f8492a2030c1488350df8552440225ec4bd21bd40de2419036a0db068c836504585e241122a4c1a10a91448626b85cca23f2dbc0e484ed06d1447607981068e0f1c1c0ad511b807a0c4288cc0c321d9445e26b851f222b12bc2e6471f8fae1c7a889c0f521ca041a3c4c7a30f111d0e3eb8742a22316dc188910f8ed61f2a886c0c121d9442e37c87caa21313d4276861ca20f017c27b8338a20b029c0518028a20712c400e81c6a2030bc42f280f3050943fe23b86b1091512462328490a1fb03d487350fb82fa045409f47038ec21c0a870c18521c143e62768522a1ef156c2ac84bea1eb0bc40798280a1e71e7c3eac7d70fa943c6276851ea1df1a043448668a1db00f406f90eba1560c42874c30907e9439e24185eb0652104a872c48316de436c2f58412a1c7064408450e188ee1ac4245907b05f9437e258801d03911ca63a98728a1bb436486dc0530391436627a84f10d3508a60cf8228820b061c08250718d6a41c236fc7990dbd435e0798286a1ab068427681c4a1a7025410050d18d3e16bc329450d898e1432867c5670ac612fa866c3fb0845432e0ce807903e9125635f8494a1930d642638310a18f14c40ce8079214607d4862c7af0dc9430e344867f0c4543066198c41089630e285fc6a10ca542f607a8410a17700e485a50b982ba059c08350b7833a02040fa50b5899a0c4a825c4cd0a62067403c803920951dae3cc876aa16705740b3810ca163030c01d8253207240c681880de8df31e6437c50af8afa15ec34d50ad834603c406681c9095e08e2855c76d0df71d4c37d50a9895a12bc3234b6f89ee2dba1d7c47f01420eba853c6a505f54296266830ea14701e483150a1899e14c40ce807920ae07cc3d7870ea13f162406080df04521cdc379509d8c6a1acc34d509b860a12142418338a12b1b0c84a50998c22186434d5097810207ca39bc7dd0e6d425623f81950929043e05080ba8217042c0af810ea12703541f5426f85d209ba36ec6dd0ec9402e172900aa12300cc187508f84e62dba846c12702460e22845c3c7077627d2844c7550e571fc439550878f3a1bfe3f286fe82ab17540aa46358c6e18d425f41c78342071a5b7c1a116dd421629d838b070e008431e84bea107135c30b851ea103045c216507f8aa206c41005027890a02ac813507d8a7612fa83dc75d0f431e8c3d0507985d20a4c805415585d206c42a8820102aa09c283bc0f3031e0a9408650758c66047c15c507385de190c838c5590d3541be24082ef0c8a1a6a836c5a101aa08e282cc4a120b2151a835c4c903554126271804b06411c4638886dd8fbe1b72364c6c91fca135c8248e7e8daf1c5c36b876b0621189631d869a8c4318943408620a0d31ad433450678e461c4a832c1dd2025418e01690618166023a3dbc7670ae61b3e36787b70a85417e3b78762a0bb1edc36787670615416e25090598f6a1f743d25057833200dc0d650558a5e150a829c351062141462988542a09f061c084504d861e151c820c7670e471f3c3db46c9a0820d44799803f03323f9c26084ab0946404c0e881dd1ef6385402981c71f3e07e429883110ec61b2473f872300f207ca81fd03f0e45410638b86d70ed63ccc01f9040a0933ccc01b8fe90332412481c8ed6a09707d439186c90ec60c4a824c4c1208f1c5c36b876b062541162f780ff0509410e1a88fe4a0831304189503f8fba1d8a0d4c039033a13540d4503d89a240ee01e8312a073134c12981aca06f17bc07f8410a06b05fc0ad848b0e0a1fc43cd503381c240c638a86f78f7a1bda817c15b0f221f94383502d8c1a184c34d502b8c72110a814c47f09291526276827900b607222a2c54909321512813c569075d409624285690765408e000901ea04312141d747758fba1dd23b7c6c90edd3c56298852f1e291ebe3ee87228f0303d40bb46d38da61e02365c6cb0f5d1dc63658770a03f14bc1ba501d8eea1f743da47778dae1dda38dc7dd0e3516d62da84210c11406e07c80fd0051406607d80f70051405e07880ef00512dbe02f81c8952b12041bc83ae85fb0b9417e4a8995120a6c146829915292a265448b6f051e2aba544c291053a2a2280ac1a1003a12c40e55013833206a2808cbed078e2792807c3c1076e3082806d00d201e00b40188e38a01f40346e180371b6140360178035007636ca805c18505f5) (ReplayFast.packedGroup 6 0x45328dfc0eb237d477e1e38c12a3bb1d243ab41ffa11207fa89cc185227140e63199038a3b7476c50e8c510772304a8edd1db14160ed44f851db87860ef45fe452793fe30ec1e38c3e8a4b14942518526a3b30f7c20851d78c5619528dad1b5027d47560d7821b0511474e0908146a3a3087483a51cb81d6472a8e7c0ff0825473607a8412a193122c8648652a39711ec17385dd043a472613787450f4d471e1ef86890885471618483070881470e23791c182ce453a8dfc5dd04dd46f61bc91bca14f03ac2ee90a6a37b19fc34191bb888a46e60b49020a36f2cac0a0514988ae45228dac7010e9d46ce07a906aa3630b9c3a386d90572039410d8284a35f1d4c3a751ad87be40da8d5c6ed0ed9044e06c8112a3531b2c3b251a7a192122a8d2c5a523470f441fa51a186f2123c246815d0cfe11128cfc379072546763a981170c56056c1ff842a8dff1bfc0a0519b96de0daa8a5c1950d86452a8ccc0f3021145f6191836488d7062c235917ca32f0bf40a091958e021d728b4c6b722d145fe08a917ea32704840918028a3231b0c249518f8a8e463637687baa317179c34d459b8b361a6a8c4c55703fd461e01c8090a30b0f7c22186890821124635b8490a30704540a0446988d2124a8c0c691041145fe31682baa2fb1afc249478189061e028bdc6a522f30bf48b9c65522c71eac3ab512b952a0de405480a508820f9c0144b6387be42f25adc6b708d244aa5abc7190ed92d3680c8286968b19142234113822604fa2edc62d022a0b9c22886a302fe11dc3cd879d0e8e1bfc3d582bb057204fc0a086550ca61fe403c85310b1203042a187b50f5e1cdc25081f30452176c2aa8708967303cc1424b2b8e061fb24dac9b522a62d1258fc5bd0cd126d65a289b5147f11241cd49b5a2e62cac8b18b5b167226d41de8b4d168a061489c875d0ea628fc5b182cf163e18b4237839706de0de45ab9039823e10b259cc217167128fe8b18b5b22e62cac0c28b63167228fc22891390eba1d4c10b89b5077a2d145a6839506de0de481c8b56a2ef05840b68106a2eb014c0e35173842a2ce28b8c55f0afd45be27681c6a2db1bbc17e516b8d4a0bf28b4c4690919459e0c88490a2cb1afc8a251639672458635f90b096bf049c2224b3996be2d1459c91610d8a19941cd516186062ce28afc4f7066d2d7e5a28b5f22b711ac0c5848e96bf2d7c59c86c30d6e2d8c5a28683147e2cac89f875d0ea6118c8ae89b5077e2d34247816122b640828aec4630326123a8adc36f06f22d5c8acc117089e455e315842ca2ab062c233848ea2a711b41cd5151899e441c8338546a29f061c0a3514d86fa02228a1c379204d2ce65af8b4522862ce41e083c516b626d40c9914b88c6124a8a4c379228f04c43228444a2872d7c5a29143136a0f1c5ad914588c612328a1d13b16b60eec5a6810f831a043a8a0c32307621a44209410f80e6043a89fc17d227b1abc17e513b832640a2377c6ef0eb944e635882fca26f0dbc1cc51358b8e19a2899c10b01e60ac2898c4d70a451f163af87c4a25f1b1c3b1512d88921232895c193092544a60c58492a24f014403a511f8aae0802889c4ed21b543963698768a1bb0b1c11d50d78c5610aa070c0e100120242869c16d021943263d5879ca163064481450ad8ed61bc2028c04f00a205da36ac6d50de1429e0ad870ca13f15741d8509789a24442842c44907ed42060c38106a0f3061c88e50718aba15fa835c323082540e631587c0a06b1a8c228848a8ff703542d0823a8ff3194c26586548fef11dc81a47f58342447a3f9c1a122251fc617890d68fdf068486e47e5833e427a0aac29702a91f8e0d090e48fbf00bc06f449188fe12423eec033219118de31b90708faf0bac86947cf81e642b23e4c2e5214d1f1e0cc90b08f8714dc84b47c188f242023dec03b20711e8e0cc906a8f331ac483c4795860e42120ffc2eb03fd07c60ce81f083eb06740fa41f7833a07da0f9c19d03e509c61748270837b066c0de420185d60802136c2e904d909ae174826a856f0b9c15b41ab833206aa0f7c19d03dd06b60cc81ac85f70b9417d42f985ca0be217bc2e505ed1d8601e830c885311e4214442d88f210b236dc7610db51d7e3b0875e8ea31d843a847458ec21d1239ac7610e69056e3d1815a81971e8c065404d8f460132380c7a30e011de63d187788ea71e8c3ca46ef8f461bba005c75300151c663a987188ddb1d4c37646e18ea61b8236ac7990da91bae3cc86ea8f071e643c147ad8f861f02398c7c30e611c863e1872089cb1f5c272473b8fae1cea3c3c7d70f0d163e3f2858e8f571f943f147918fca1e423a4c7e50e911c263f887088db31fc436c478f8fe21e3a3a3c7f10e8d1cfe3f8873e81db1ef407647a98f7a1f223c6c7bd0f191df63e7877c8dcf1f3c373478b8fbe1e2a3bdc7df0ef512863ee84a08d8f1f74363477f8fba1dfa33ec7f70cf91e9e3fd867c8f4b1fcc33e470d8ff219f2385c7f50cf91c263f7867c8b1f1f1c2c744e58f561392382c7ad09c912863d284a08dfb1ea425046f18f4e12820adc70b02b51b8e384815a8db71c340ad46d98e0a056a076c6fd01d9032e37880ca81071b8c041404d8db60132005c6d900151b5636a800a8da31b4400546cd8d9a002a363c6c7001544961cd838c85730b9c15c42bb85ce)) (q (ReplayFast.packedGroup 6 0xfaa18ccda7195e00d42418481060e343c6c590931ac203042428319071e007c1f585951b5642ec12592a5a4c61db218cc4cd1a9e14c4657803500f2120c24083071a1e362c8498d610182067494684ad096a0fac00c90bb2096426c3b1876d1afa1b1c37d831901be088c2504d0f995e343c66e52a385660b8a950c5970475343e6d38d0f253f00d406180db0def1bdc3b490ba9a1f030c9468171090605942408485027636848d28dab0cce364c08483fb04be13341a78d7d21da497c25184ad095e0e3c2e68d0f003e0aa412382391ac10276241848506760d5c1998055191d026604c809d0d8d4a768b18650a537120c2409282a49300fc92446dd839e1b7294cc2cf0475462604f9188985f120c2408c29089630ba94bd0ab01b54a56210878b8f161d92946d28d25271a5c342857ea52305c40b28106a51f0ef460e528da51a120c2428c4908fe318494783bd14214a3e2428483189211fc630817502ca0ed405d807318094a3694781750906059424283bb078e0f045fa928d14054a3e0ba847f090605942428c4718c20edc1df8c03141e4a3603980baa5171abc17c5289830a1ac4315844b0f924a1e8b186529917106c20e8ad886bf0d7c64547b18f621dac185528599523284941c30921253296652910119394a0602a8332a4ff1a8c32c51798d4a18ac8bc5251899a49428f8c24b20e9457e02f915ea3df47c48f78a54a4fb1ae431146258d6a189293dd1a90a15432e26290caa4f313b4933524780f6491a93bc7490571371e6e382490496370a6e3cdc704a6376293ac2b31a3d49ce27583348dd31bdc37452718d72186c937c6910afd49b681981aca4d701ec04752698ae6150a80fc07b203d499e13981c8a4cb09cc11c52638df6037a818d031220d479e2f791e6a4c3005c1c5525f86620ce402a836c993f135464bc03f0359324e64b84d5007e328c64f8c930182091c918525d807640c20dbc19b036e06e436a46d9a2d61b643aa519782fa465a1eec0c90b1a0f72674c4d5007e33a292dc75f0fb549663ed875f05f5495e35582fa9947328c64b5255a4aa1f2a651c4d5194549563b5903ca4a712bc2538522a4a30c4c8208542a08f0c4487283da996700fc82381aa994f165c12e82369947324c65181ed007e073412681ab0e2e1be469f8cff194d328e64981ed007e34fc0cd8ca71946494c659825324a21ef2929c2ef05e2165c12d8236a4a3030c818524f862a0ec2926c2170a41492e2fc85b6a493411c8095247884e0dda833d0670a850bce17982ed043149161cf8374a48715fc10c4cff8186037a67ac0c1018633d469f8cfea48340fc187523f8f5e07d20f6c1ed243a488291ec4b50b9948ee01c830f2356349290ac03f0682077490a83108daf00fc36b81aaa473011c03441cb846e08d42578019039548de03c808ea46b1c5c3b590a4a42b00c490a52338a621282915c53706e9442e060824b0ee61f7e88587de8ee71314125922a8da71b4c3b9522f88fa027c0ad522b8b12432a697c51b0c3533a6189922b0ed907b667481ed047e135401f81ad0e2e1dac187834f1a5d46568ca813ea44b015419b51f580f60242865c5f70b6d34fe17782f11a7703542d0823c9a6b346c04747358e6a1e9a371c7310dc534ae2cb82369a4b01e40484d1f8a62432a68dc6e70e2532f601f91f4993713ac19b4b158b1a03241ed41ed85de0bc467481ed1a3e08dc83685971a5632f43e38d3e95e700ec3f241ed99d248941788d2505e62bcc1778b1519d234d464d8d3b1a3600dc88381ed03d61c5c38986eb0e460bbc1768547012248a63249227826a0b8a90fd227056134d62668d3a9a4b34946749229243e13242698d34a43f32f49178ce90076487c918c0df0dee1c540d6522f85de0bc405e80c1046a347a916c4d30b121f362db87cd24571c640d6522982de058c0844d25a43e0bc417689b50562349414a829714f5489e34386950c3548961238cbca44716fc171521fa43e347c65e824719d1487e17782f1243d48860b78163020d34d669a86171a7d487e11b8597197a34fc1298ce8a43b0bc4179921b80a6070a90cc2e70c5a1c225fdc75f0f4d279e5fd89e717f20efc4f649e7878e0eec4f34bfb93de2fec1de8c10a42f00fc185921596ae404a2cdc59f0b35484e2ea821d052209b232ac62d0ca908be11780d70b2a0982908c5d308361802907c161204148360b38446a41703d40835209810a0e52286c3550a191c4601881d909a6093c034871103551b76022803300d21b7418652078d6616fc30f50c98d464322902c6bb0c3d44a623386bb2251480e0918121240301bc035802888d31adc23446ef8dde0bea8c8c1150c5a0ae20cac195232147fe2f68288a3fb1aec81451fb8bba03ac13851f988a205028fbc7430e9547d626a8310a3e7112c61a51e5a3ca0f041dd8bfca3e30f041da8a6ea3df0eec52d4c6f981e0f0463751ed87da111a8f5d1eb1fda17ec80451eb8bee17fc7f851e98a022bc28f3c0ff082931562e98604819f034c06781769417282c62a8c17077e2ff262ac3b9078a3152505ca2114160edc4f8500b88de0e6a216c62b0d62047c21687970f1e1d7c3a887e1201641d41228652a3cb305c1da8c54a3c7478c6388a21077a31528f1d1e3078e0efc62851e3943a0eec50551e18ad202ac1d8514d814a) (ReplayFast.packedGroup 6 0x338e22a91a0997f1a2c8104439810e10e41c64ca58d061a2c3344ca18d66186a642c5c50c4131e608b8c7898f705fc09f4c7982fe0502635c17d23051e8e3548c5484531624114462f84a6092c67c43d98682446a1e7c48309021134614432189062982003c4f9000e31fa024c3fb1629001e26381750682001c01e83110eda1bec38c8c8500924a6c2cb8321017a030c3178d0301b21e8c0ed8d6904e6096c11c4321a536131c01e83110eca1b2c3b4878d000e05d424b90ed047e0c8486685090ae63632190c17102ca31e2024c175062a13e464283650682131c01e83110ed21e343b686fb0ec60c8487683cf064205d40cc824700910c8605e83d917e9012663d877f0ede125c24184750902036c6358d5707f6433418d8321084230041ed85f5009131ae1f68d5d027632821e7c175062a13e46428365000e4a440298341098e00f418887650ef61da43c687630efe11fc67c80c118d60fb41ec8d0b0022122403a8425157202bc28183ce990b131c0ba8341190a356c06090ed190f091c6844c85800e4a4402981750682131c01e83110ec61ebc24084852536165c6c48d0901860664876823f049a35b41399267038608e425681f9003e0e3c6a587c31b0531e62f98c85021131ae1238d0307f631aa5fac0c30182355a485c0c1048e43b2317c0e301b608fc05e80c107b2355c6818597047209341398d688b170a9408443d9890612041d0c59507d506ae2cb85cc813309340d540079a6213e463f8cbf098e32940ba834918f2125c23f848308ea121418887630eda1da43b7877f0df61ea43c680071a66338c6438d2d07f60f6c1ec890b17ea300c190858b009318bc04c80490692036c86685fd022e05fc0ad83a10e19321e24184810612424c1f68c8699c7120c24080c3018234b49418d22993b0fb430d4007997e05d41a484c706221db437d87630ede329424b847f0906120464e8c0118060c84226800701b5327665f81750692131c188876d0df6120c24083fb1a5a0c248498d230182327409d80da997f00fc6764ca582ea0c546b34c879a461dcc6a04c8584e61ede17f82b089b700bc91c417582ea120c2428da082eb05d464280310fba136c3b6450d84e60ac226dc71920ad05d665281751a5233f4264805309f21edc6bf8d4700f214c493487b50f761ebc38c81f31a9e07e4123824d038635841398d26835311bc0a34175890a120c8808ced090613e463f8cc50676131c01e83110eda1bec26d84b1095e12040ba909307d6358405e824701bd05d624284832202125c6be84f918fe331419d84c7007a0c443b286cb0ece1c8c3bd87630efe321c0618175015e34f42b992690a120f3c24f841907b505d627c8c7f090a120c8808cc50676131c01e83110eda1c64652869702ea13e468e82090352076c69382ff2526086226dcc8f19fa136c6b08ce31a4e125c26481db007e35f42ff850c89b7323c694805302e21a4c10d84db050a072226dcc8f1a52436c8ba8cfd09b6132412381f91a52351c652803b00f206b438787af0e6e07cc24f8cbe9acf13e41b244db89f231fa24bc4f909b6137c26e8d67190a323c24b8c7e99c7323c946449789be13746b38c85092e136c6948ce3048e09346b08d931a4d4aa61f583f49acf018c9484d61890612146b3449789ba137c24b8d7c997f098c1398d55018208a224bc4dd09be32fc6b0849719c54a366948d9380a6499a24bc5f7092e12746c94cbf89ba137c24b848309024a346438595197e0fac1aa80bd21d94a3624b8355223232fa6c9c03f1b2541ee0b881650211359e6aa91011a45321e24184851a5a44046b94c858906121464391011909349e24184851ace44046934ca5890612146524da783a207746424ce3890612146d34cc5890612149404c7f99c6027463f907b0a62331283dccbb013a132401f907aa48f1d8c1855233833a130c91951ab84720b0a3dbc09d19c6331429884c30f6e42ea83dc7b7061d14361aa907b0a1946a62c385b698ff31fc1a08ccea2231324829c7b720a5426e1cf831ea0f746a41885065a31a418a82bc4c920c936ae26390529b4f137c26e8da199da440467e4d9386aa44426c5c1850d620bec83d90fe9b0b0e542394c7f8906121419d83590666015463f4cbf8906121426f84dd197e44046674d8194d2113461d4d7d8906121469891011aed358624184851a8244046c04d4f8992415a69cc2b3209533763b686ed012132be69291ab216931be3ea870a863f012c271831e98d716341ed43d398de31aa1bbd0f30c110c6661e847114c9027666e809d1b420ddc6c583191b0a369c297803d216a1d8c3ba9247195d0dde04e8da11b4e120c24083092126358466e803d018242d43b686fb01b604ec657409d813a0c646c280811a9d027604e87630eea369c18c8d850a5e0ddc66e8d3907a6362a69cc03d013a1db437d848309020c2484983ed1ac24aa46d54c8f80aa426a04ecda7099a02721e9cda7099a4a341ea83d3255a323c69c8763013b0c2c04e8d929a73369c26683191b0a14bc24184850eea0dd41cf8d7d2202015469c909b0336136c25052ad9b4e133418c8d850a5e120c242803306a642443b1877506ea0e7c6be91011a72066c02286c6813b027419f8d7ca5572d0451c844d167d4aa6060824b01bd4a9e257823886330c6466e4d0f896a))) (q (q (ReplayFast.packedGroup 6 0x4e669cc8f0303ae3cda9ccc1dd039e3df29cbc4cd098e3d729cac4f1038d4e4e0e88dec9c13161c2c48e089bff37fc0e88deaa7234ce45dc538f9c2a3ccc0e78f7aa56b2af455c8419156d322e64592b4a71b141c2828c3ea7174e2c0eb81dd1dfd4e2e78d81cf1ed54e2601e9096a31f14c403c918f011d4e1e5e28bc307822eba976ca67076e297a63dc115232d181e355860705f52f3608b844d18f52ec65e68bb517622eda5e6cbcd07824bb29c2c39f12114e0e35782fa971b174c5c6538189aa485a9bfc3bb17cd4df62ea826c97630eec5d8537b8f5a15e29bcc6af0af14dde35785790f8a44f205dc15f02da02ea9bac30506cd4dce06a83f4a6e318ac08b844f085547968ec847298a347946388c51076e304a9a5c12b26954c562368bc2a4ef182c98a4751a4ee35fa3a2c2e70baa0a4410e87a70e8a1d449b7cd7f26db053c15c536b88b219a29b4c127229d4d9e20c933ea6cb26ac1da89a6a6c70ef45d84607a4b6181a9b0d25b25751d263a49190a4ef49dc3a047b38df61eca984c6ab26114c9e9938bc8a6bf16bc34f818105361f249aed25b18a94c0698092baa6b7353c4f252f9859a4be2300c7090c961802972d2e520514d661e38bc4a6af0ed450652a988ae4aa269ecd3d13b94d563fd83f0a6a714c48264b1f8d161a0c58f52fb8d161a4497d53098d3e2f827e6c03726113bd677a8f57048e3f329a8d2a10ff60fd29a7c44d17814d362778338a6970f9c22353499d46092c79553478b2e08e29a2c0a107594d0e35486ab17b94d061248ecea67f1aac95f533d89de0cc2336d3130cd94c462cb9310a6771aac3578c16960b107420c8b04a673107420c8bb2971b17545c65337889e30c2652c5c719494cd629c838aa127424c4c65333801a003c0565331932a0ed44c7532f81a20af411a532d843a46fa95acae9082e2b72632d269256930166028c65082e305a602c41d0832301298ec41d26394c4698883f4a6570d646dd5329834623b496488c6975718ac5d551a188962cfa3cec5af0d521e723fbc44d022e1fda7a2c4511e8a4682993c44f17813f461238fd0a64b13e4304525fa4be0d92697c6830d2234ba273c4e70a414c3e150930e81f70a1414180fb038d4c869908288a6470f84208531d8d3e05fc98e532182ce0b0a98fc1a103460a0a98ec4510b5e1e763ce848aa637486431687e10ca54c66273851ea36b464408a91b499db159467653178b4a0fd298ac4bf26270c24182840ca623068c18485a1097d08b61168284a61f08b459c530d84963c9a985c633023e10aa984c4cf20254c1e2d083f48cdb406c209460b87c242f2303c60b0cda181a982c44907dd4c0e2e986088da30f8420640ed81da1b423cfc17f12e51e763cf879d0faa1eac30293018ce2434297dc44702ce1052595c62b022e194c595813e96bf1f543d585af25f511862308b5ea5ff175490c4b0f96220ef458752fd803e006405652f78456411293fc0ff0511424e2439092a34f469c93f50878d061a4430d4f45a10e122a696cd2d1e8a4bdc7af52c39b8e4b0a97dc6510ce2181297cc23d04c14bde12582531e514bd60ae8442a5e711446c552f188ca0fda3e9c7ab0fa53d166968ea09a6334c47a242718e8609c2977c03f06254bb61db8bcaa5d7172c26c52e981860f6a973c0ff050d4b960af8412a5c73aa41248eb2a57b034495e52e182fa1f223c8c7910ead4b7e237914ea5bb00dc91b8d1b20254b6e08b91b723ad371e6e38dd3048e384296cc25319d13586963805f0ad2358296bcb4b13660ef45ac52d5932e263c969c3bb13294b461578524a59f092c74a4f459e8a3a6c1258f22a59b1fec144445d88ba19a2965cc3f083230b2964c13105854b1e02f81c6979b2f341da8bdca58b135c1a98de8a587371c6f452c1979a0ef45ee52bf85f6496c30452bd857a08ea95dc69f0b5e181295cc24b1e014ade82090b4a5674acc1ab833f1bb94ad60808412a56737841a18f3ea563415c8629236a55f415c81f90baa55b17e48035293819e0faa939c36300aa49ca946c0cd047149a602a8334a49749ec187522f818208a290ec7d10c09048609080d6a06300dc818504d899a41328fcc4c5249534ce0c08d32a39f130c93451a182fe47e28c1c2a123311fbe90e87ee8fcb092c3f24d4187863502693c17f1a4d31e62268c78813300ec04c43d9898e0f62312c2ef0c4945ae175922ea26b11b489a507f85d641fa866c463091d224e0be916a8f8706743e147bd83321ef2446c89311360ed4446509395820ef4562505780f214c40f94da188620e326c9c37d014a0eb26c4c5ef239d360e27384e90d3535f622d8d7c9aff17541374d7d87be35fa503cd7d181227ac1de8bf693cf281c4f34d7f824e110a6becd7d07860ee46254d7d94260ed45024d6d8a0e14044334c4f80ba0cca504c353067a386a503ca09140e0ee41e28c4e940f282450383b7143535a629c838e94130f0c1e083b51411358627783349abb01640bb4d4f9a9e27ec1dc8c209a9f0f0c1da89f49a8f351c1e183c113f9351e4fd83c5187135061e38bee9a7b2f2c1dc8bb48747027c2ab83a29a670bdc84487d69a6334c412482471dc934c676382531f8934b66968fd304a63b32696c249048e3bea694c59b0475349e226848a8f4710643d14d1d843a095a676c561097d) (ReplayFast.packedGroup 6 0x11f423c83c5183e02844fc4c9188f230ca640c47d08f211dc6258c8119220e9c1ca8c30992311e423b8c3108fa11e423b8c4b1922408423d8c5919020cb44ae830900ca0dec1f084be992311e423b847b18b2257423e8c4b061201946484c8188ee11e44ae847d189611ec62c830900ca32041d88c9187c233b2640c47708f2257423e8c4b08f63164032816d280a104c34885e7075631f625f837b1861283e1bd84be88830eac9a2855d141e0f14630443f887e110434591b8968b04c45a2477d88ae30aa320d2fb075518f631e8641097d1c462ae90208e0b0cf46bd45b581420ec2272c47b08ee30aa262c691074a105220fc4e90bce12fa1ebc34706b635d21e5c47d08f20c8c1ef8c1e81070d4467284c501050dce35c857e863b1ae49f842298d764fc20acc49d0a11032e229940a80cb339466b84c100ca020e041847b08ee17dc185878b083d020e23e847706161d943bd83c90ae6365a032cce519ae08a43be876d0e32019464087bd18f901963b2877b08fa11dc1eb83cb079202cc64c84c10106019490b40838eda1c643de876300661da43c687a90eda1b84272871100d2073c38c80830492327a041c72f02b219ec100874b08f61dbc23e831d0e3206643ba837309824a543d7867502a6055c15c85b50196002c041853103e116d633d86790fb21c142da45a98b521282272c7d508f61dbc23e831d00661c64370867b0cf21c4403481cf09ca16d60cc84c1193e3244250853f0cf219bc23d84770b69324624f85ab20991df626090911922320401f90a487af3454a0980b3196108a66728cd70982491c3bf83d719c21df423e8477192a340465c903d0eca1dec1e48c990ad61cdc3d784a319e2415c68f81f9056608648ba82d505fe33ac3fd8cfb19ee094406082650451325667084a7197a1db438c8cc719863252663c7bd19a1325665e876d0e321ef464a4cc3a20e1ef411f8249198e035411d82b32096330a670cd15197a1db438c87bd19c1439687283108efb02bc260877ca52b0c4487283d68efb11f423b83cb0efa0c2a6cec3511b230d3c6c843d78b0e11e423d83d69a0f0f148284cd789820d3c683803f06261db438c87bd19ad0dce23e84790a5e0dca672cd9d281e339423d8477252a1d82a0cc3b11889505e2f190bca82b1afc838541388fa11dc65e877d0795504611f8b56a81f0d3c6ce540d878e0efc5a4535ba6b62fb41de8be6a80f0bc42f2869a80bf017ca03520fa41e123aa05c191091d502628a850f097d501e27b8334a80b17ac209540386120f8c8825401895a129429147cd8b3608da269c4d30f994ffe2ce85990d351f4e3e990d08efb1df43b353fd8b26164434d535d83021aac9ae82faa7f7146c2bf511f813e447a9fcc55703621f5a9fbc5e10bbe12fa9fac2ad0a494fce15487f0a7e3178c30d53ef8bc64fb6191906b02da0ec29f5c51b24f94fa628993e8a4b31aa414d92590f454fa628c8634a7cf1acc33453e5864647829f1ce390496393a967d2cf1e1d4f86010838ca7bf178c20951cb851a472a9eec6bb09194f6e279869aa7b342e40a353d78d76124a9eac50115094f4e0d08208a7a3004c00d8074a303460414443a187ee0e841f8433380b20cca9e7c18105f94f3668d8d248e6b11f417585570e6a0802303c1810c0d08be25c822ea2db06048b680b6845f12ec1178028a7974db41d553c9989e041a9e3c075009e01541d8536d866e0164810475180aa01d20a5c53b070d05260a581490ea109be3ac87550e861d1c9b6826ea78b19fc344861ea787144428b8634a59b03fc6c4903722564b329e0c5bf19414efe28a850f0c694ef600b838c81c703cc1444007800e027206ec19123f9000e071800301b94e5e27583630a414de635686a317c94d0e26a9396a6131aa498453238bce4c8a987c6a7268508b62f4822c8da3179c36852e78d7644ea963c5e9261d118631c84608c17179c305519d8bde4b9a895c4f7258d386623c919c970b47148954b799c322e145bc8bc6970b0a4c14f8b8496f30a5c5b34b65a6f22de414b829f16c935862788d60a56b322c95a53bb9fca3ccc0e88f7a96f32de41498bb8a7734ee40ed81d51e094ee67a881cd1f094ede354848aa76b3e040e88f3a9b03360461a53b3806e463a9d8c1e7275f1c7c3ac53a98a720e1a807d3a9201e0ed461153ad8776246a9d5c3231b114ea68078c38a74f13bc1d29268a74b014c9ca53a382ce110a9bfc087087a04ca976d2ed14a51b5e26a86d6837b012c0de4f89a6fe0a4c14f8b8e9eaf063405d81069bc7378c7ab81dd039e3e229d0c09f20fd4e7e27881c48f8b1f149c15379954e2af414a8a8a9c332b2455482951519074e70c8f3903a6379a70cce1903a607346fa4e199c32073c7bf41d383b2074c78550a19c5637bc0e88de0a06303048184dfda14237f2862d0a3218a415a6f9cdf31f1a3d740e78e329be737cc6f381d11be937ce0ee8df28f8b1f149bc537f97be0a5c5b5522b95562a4414a8ae89c634dfc5f74df1810248aa6f1cdf11bc60744718539d9cb2073c73346d580961b529cdcdb503a236f29ccce5903ae39327abcf5703ae3c1a9c9c4d11ebd37ce78581d71eb92d5e64f8b5719791c963d487249bb74e646f98de51baa07546ed4df3a726076c0e68df2a7274e4c70b5399a732077c0e981d91e11)) (q (ReplayFast.packedGroup 6 0x11ec35f86c3082a2f4462d848f074a300428087c4874b0f5c23d80830d7e11e420a8c5b0d862f442478065074a135c6d2850315ad0e9623d8479129a253c04183a50d0630a4866846317ee283c907441581061afc23c841509ca325460544e581061afc1eb85f3067613146688d9d065a147220ac08308f2325420a844317d5123e03285a50cf2053433785731ae9110e231940a882b020c34093130d860f5c1d2868300ca169433c8479029a19bc26283c50a02180c3ed875f082a0bec5e0441588c6483c247837b02c2064c382881f097d0f5e041841508860f5a20ac083082a0e94341847908ee257c4ae8c690d724fbc6338c09098a0f146188a1301421c14507902088870a2c20a843f81ea438a1ebc08307ae105623c847b08ee316435d8c5c87af0f5c04186870d0619fc032847908ea11dc63493ef205a18546048d6f06b635aa1ebc08308f21aec35f8c6d192a30341e28c3522ba285a1d2c08307ae1b0c35b86bb074a01942cb86810b4a19d423c814d0cde11ec20a8c5f17a23174a05844908760a2c14a8b39171510ee329916324ad105604180650b2a1a0485e43d7874a01942ca80830d0211e423d8477217a31621d2c0650b2a020c341867f074a0de41eb844302ba059c247847b08ee4c8c61543d7810619fc34180650b2a0e941bc84530c1613921d2c3ab19724082041c06521621df404185950b220e941eb8cbf08210f5e032859508ea320467d43a580ca020c2ca877d08ea33ec1d28c98810710541eb877d2162019423b808309ae13148be845717d9020e3be841508760f5c858847508ee020c22b893088770c2418383050c81020e676808319c218f425f8381204205cc21d869a882b0f5c3be90b100ca11e423a847712be25741f68c9906460cb46048d9d098a33b425f84150bc6500220ac41102da05bc810853b0d350f5e3be90b100ca11e423a8477082a257c4ae843f07ae0c8c19683a5181233ec63e84c5898a01921ebc77d00ca0f5c2ca8c9887af42c43be841508f211dc1eb843f12ba257c67683b102da30c41bd8cd687af019423c847709ae0f5c1b28c08887f42c423b8479082a0e4461844158efa10541ef843e898b135c6ce44158efa42c41bc84c502d20ea48e38414898b0de41c0877d2162019423b8705098a1a2c2c983b1064624c4183806508ee439c25f44c586f21df4858806508ee0f7c2218167098a0ec41918cf721cf135c6ce8bec99ef33dc3bec77d216211dc23d847918b2467c85884e4a0fb18f425f838108891df6858847b08ee11e43be8c589b3f0c8c64c4d978fda1d7c17e4d9189d648926bdc5e320d535d617d8d15a4b6180a21dc689081232e220ac0a102e605b423a869b082a0c14196832300ca11dc498863d09ae15fc6a38bec882b105421d83aa9a031ed482847058aca0cb41d843d787ae1c1267dd3fd0b2a345267bc3b1065a0c8c810838106f20c1c032847508ee340467d84bf19ee34562c8816f082133ee23b8cfb22c224c2680c3070b2a10c425f848d126133ee4988935120644ec1e2881499ef18f434d90210bce0e0425f4c958d061a049f64083895e12cc1968ce080cb0194065808288830abc10c406587ea3254041806508f611dc184844107be25441f28ced075633c621883f688830c2464a84410106019423d847706460c944a8863d07ca33b425f8381204205a43be844499d70c8c8d98691075504ae095802899cb0ab40854cc38c1612fa64ac47d08ee11ec623808307be0fbc644c4571841110623e847708822fe4668847708fa11045fc8c8909d63252644c47708fa11045fc9269191111060418cc307be1102670cced07560ec41c0816d19af501425f4cd1869e0cf46ba4cc78d721a6c9e8863c980715742734441810611ec23b8c0309ca0de42208c9509d64894644444188f611dc2204cc3810611ec23b8cc3198e0de46154c89869e0d4c6444cc7810610fc23d847719861df265fc16702da32fc2234cc38106326466186910d160e949068410998703d464c832d060a020c032847708221a242f38cb920420e0425f8915192a326419680650822178c2914cb982d20e9c2234c99881e10340b686910761020e04183f4990311e423b847b18b21a4485e4c2988f611e46144c45a2e60bea1e5c6812161058e9f084be810711e423d8c810796020c6488c5e8107320484a847b08f20f2c5e8808319ca19ec0a68c990d7e316c0b1864f26ed058e1e58c8102c6326435d86bf00ca31140418cb90a3e367a65cc47b08f2118c6144c9988f211ec8a28c2899231adc8b343cb82c601946408c451922064486683ca9923064424a91fd0a3e0d92622cbf720521a0c1f090fd095e12b423e847908f631141f58325003e0e341d54bf788fa11e423d815f02c2439c62283250aca0ec21f0c46307ed058e640806508fa11e423d8c9102c6118c246848f0d021a0c35d86bf02be0f8464a851d09d65014a0c43e1861211f423c847b18022fdc48883e1082640841968a0e82c73204648847902c61a0c35d86bf17d6019423e8479192a147427583b1183d32560418d9082c73204648830900ca11e423a847b227640a464a8163193215749ff9021076230a44968409065a41f434d4cb18aba4efc34d4c9988fa11e460f4c9597d627e41e28c329923058424790290d7e118c23c8c9117d6) (ReplayFast.packedGroup 6 0xbfc21380231dda1ffe6c589170fef118c4824371a6ea223c25c80271bc20dc411c87fe86e337844078e1509aa1fdc9ba888f06e21ffe70582471b990dc69ba83050612479c48783071c42389c70d87ff0972009c139823b1bde0acc02588cb07aa0c443b1876f0d8e0dc418f480fa6ea223c1268dcc8fef00cc01f8de08d9f092484b44038aa2153c1c9c8791ade249a011c3931202007400a802700461b3c183839188da0e421c9c8e3080620dc183846f072511de28d83648807238c201844311e5100e407840311fa1a7c6cd8d7510e60bac183830908ee05fc22887f709161e6c3d0870d24322322407cd7510e60c14183854b0aae0eac47347f78832361c47544039b4235d443982eb1b6e23cc23b86a302fe11446bc88eb200a23bc08b862b0fee365470c88df101e239c2ab83fd8e1a0ff4201902f0855203e1828307268a0d94407851b078e23e23fbcd7911d635d443982eb0fee03ac45490258bca440c9f94da19aea21cc1828307012a027c6d0880ea00b238c1838309168a115c91485c507dd36de4718da58d7645126d1c305060e35aa6d0d34511cd35d61068d74922709ec0e448cb860e0c244658b45122536769cc81dd273935d61058d74928f0ef41e389469b370c1418485d50ba622a48f388ea9aeb083c6ba4d958612107420b88fd282e23aa6c3c305061235fe07a840e9af3178c9894d759ade239c47c83bf101d35be2b48d6e919323243158b4511dd35be182830701560eca6b5c55d0755356609391c49a9b02ac8124d49a5421fec068902a9a7f1794141910901f50c7628d831c9a170aa48cc4d058022003c0a1813299f733a479b4cf7a5e628aa670c4f30bde489266bca9b02922afa66ac3bb15693346043838e998713cc2f19224997f0ed45ac4cb99de63a7c1248eca996317949034cad889a362a655c4a52479328e56883bd15cd32663e880d5206d3236042853c99131a44341862299033d442fc8f5498fb4ab480246d58d7a1b52633c3e307e9317e01c830e98bb0ce4256838e98b741742a24c598bca0a22625c43108e530a6239843107e930069a5847286530c141948cc297ef2f0c20c8bbe97a33cdc2fb8f3a930f262414a898697172aac14a8a9096bf00e403c808f0dca1bb43d7876d03e6126624c830e962f15749a64ad78bc61042507c297162d24c63598cb0903f43ac00147d18bde49fa3e2c64305851ece10e91d123ee46fa320c64122011e1600b800f00e9011e21b814a8017011c1fd800b0f0a0f6a3a5c16d02c201c408347458bca4fca176c44f25b506ee6ca82ef05e21d146cd81bb1ab2165c6828237044708fc67441bb9a9214c426681ed195600e403c8d05044604d469286e50dd61ebc38b8d1f20ae06ec0d642239a9232ac6828079007214c426681ed05da1ebc68f90570376441c38b87130dd61dac391808f061e0f142a141bb8336088c11084a103761b1a176c2ef05da1c3c3da81ad0a8e08fc32482e28e8b352466a87b321761d2c3a28d588f6733546518d590efb40f43a5c24b018200f495247458a6213340f6819b1a7e328c66a8d87007201e485d80c30b0e1d8c36387af094206ec82b47398906462a382c3f71b420fd237ac203038d1ba63528117089e465a36ac2a70bca188a318c42b085218c41ba46cf91c6238401446b78a06079a33dc6a50d56310a143c691274a0a1a33cc4c7272519d625684a50a3d19ce25884a90a3d19be25984ab0a3d190681b8b6e8c0b3624895919c8b2b133c8338fcc8a8f14c42a345938616443c8fc42918522342a2c8c19d00f21b1a2b6c6e901bd142e0cd86d4852332b401b829109aa0cec188876d0dda142c3b387231a9a02bc23f84851b460e6c828908b077e3082148ccad006e0a440578cad1b4642ec3b686ed0a1748dc6a6429188fe1214148839b26b5137e1e38ace856f42443b686ed20c10a462428351067a0d4c04e8d7924e632320cac6a505361f243ac8b5f0ead055e35191a682a700fc01e8e9682930a4410e85d50c5a1a7c2d785910e721f443f08d1d04aa180c328803b098605243a5919105720adc0a981190a621d142b680db0d9e1bd20a4c5af0c5a1a7c10e82910b221f843288653089217543e88603098613e439c8d1d2576095401d826f02921f2411f82630be61d0c1368d7f03a2137c072815701ce1d142a5856d0a16164c0ca82b121c5142e228841d01b61ecc285459395ce2aac360857e82930a4410e81488b231cfc3a3936e8a3b11440bf90c889cb19443398578898b17042dc84be891f36dc6e082491b65105612f8108829b0974822412f89d60cc2032c14d00ca11f423c812f082a118c60f4415a8160532097c0cb029904ae097812a87af03d4840414d88fa11dc032814d073630820a6c06508fa11dc23c8c891895020e8db865280cb020c340814d16c601921d2ca71078a25f20a6c06501060e9423d8477029a30aa1d2c45723790536065806580ca05341d2844318510e96145843e829b11dc23c808307ae053460484c512ba11ec62c85f30d0247341969277280236720a6c47908ee11ec64a8c5880cb020c23c847b08ee0e9462c8065192a3022032c3d700ca1f6c3af83a508f2053423b841524ae2f6220ac08308f211dc3608c67078a084c509406580ca169433c866f0c0a0d6c30143a587ae020c33d8479029a)))) (q (q (q (ReplayFast.packedGroup 6 0x14de0a987f70836118c06e893a89730b941758d7510f112a62e290e882a7361c0a943d5860e0e52132c07326e907de2df83f4809b46549e7402785ca3864011c75d112500566c3804d047e12e425480150be643a433385cc803b05f408b813e802b0054145804d047e12e425490e90cce173400e90df03ee0bfc0118027129e258445c91bf0e7e1d5489192e112be119c42141f7809a005487485a50cce08fc25c84a90b9a007486f828b055e008c13283d512b607dc8df43d588924a2403d87e70fda1d0c3af91bf25c2254c233883e84cb1124462928900f622f43f684670ebe4b8441841f788921d0439f87ab0eaa448c03d896908ce212c0be82f680f718ac3528652804f0c1c1848b4508b60b8a00ec23f21d212e425486670b9a009c18b4015809a08fc25c8027060e0c241ea81f7047208ec5a2801512ae32c468581911b09005625c823f004e08ec159830504ca005400e807b102639ec1268e4080f70c141838edf049a3f5a00ecf9b049a3ae200ac01d002a0c141838e9b1e7a3c4c729803d00f614dc0fa87270dd61dac047830d015e0cec03a92b284cb0c1c18483fb0ffa21cc74e8f471e2e0cfc132876090e70c1c184824d1c863b9c75d881380f600dc26a8537062648fc3b1426584ca1d8a3fec30706123f7c7988e7d1f3a01ec29b81f5067e1dde81f8cbc83ef01340fb815288e305ec8da43d5809a08fc22484b909520514233845b08e243a42e685a507aa07dc4ad8953129e1a8c685862b116a194c3f0874723a223441648023051a4a221eac4b9004e4a620fbc305061207dc1ea824d1f660fec7da43d5860a0c2479283fb1e4507de18283091d920fec7634153860e0e54495404d809a43a208dd1dd2321013625c80270952169433387770b9a054c11c823b0552228c1848307168a226431582b31af222543fe8449060a046c1fd83ff07aa33a47298e9b1e7a3c4c01c807b209614dc67f86570de6042c3a287eb0f5e1b1c03181af009a026c0fb411b86120c1c5a28899114618ac2f2844906120d3c44793eb113e42fc5ab87eb1caa3a743a98039061a10ac3b6811b24c51dde12e81538eee204c0a9833f10e62d5c74b4873867e216667f90ab0619204e1828f231d8e054c26a903b215633fa3bbc30506123c947df833f16ad0a0e2f2828283bf1ebc680408181020c140ef84b1867a0d447fa41df81020cec0ef801d095212c400a924d00e90fbe26a9248873f0cf479f408181020e7c184881307de43a43bb83f11266169441e83070612199c49f84730a3a2d1431688cc8eef43a425c84a906120fc423280dd0b990fbe170877712662164184846707dd216625c84a9103744a42e6477785c224fc16788cd0c5a0b5c01181850eee1694864844908963564497477785ae008c44883090eee0a2c9828d8a902702041cf8307072212e42548309102617341fa47778972009c1838777049e09047e59001047632f4159876304ca3eba3bbc4b9004e0c1c40d823b197a0acc3b187af0eed204e1849381197a33a43b187af10260fd240dcfb704923fa2409c1df0962204c40d8241048e3b5c30b82a91dde436c0e88eac9037077c2588ecb049a3edc30b82a91f92436c0e88f70902712e40138307047608e415982a90eee093477490b71d791dde7f090b71f3d19ce23783f089330c241f84317855208e2040cf19060a3cfc1848f4b060e3d241cf84b9004e0674040853709321c9c85b82b304763c9c33980c9061a1d8c3ba877f0d8e0dd418b8b148ce700e472b4499860e3d2429b8081060a3cfc3bb9244873f08fc5ab8305060e3d2479f839f09320d9448493451b460eac1d68813123a1a0c0b083c72052245a24cc3051e7e0c1c7a4839f0ce602bc72b803900f6023c37286ed0eea1db424c83748ce70c1479f83071e920e7c42c881b0ce615ac7a984cd0a5e150c3da87b90eea1dac811830e8ce70c1479f83071e920e7c4a3894301ba19ca42ccd6f1b461ffe16a8218897b00c4267906720250dc63518f4483bf0c1450481de84cb1ebc85b41df84ca4dd43ff84bd06e2216425493750962148c1b882ad03bd2166439885911533e140e78f5090e72164407c1dd03ae3c121b8d37510b20dc485047ffa6ea21643ff880f06e238ac0ed8de0906f00e4920905686e30c1c71083051c364dd425484b106e1203e13282a11c291ffe13282a103bf4dd40ef8859060a0c1c7f08fd9271e440c6b7938483bf216425484b1060a0c1c0ec81df1e923cfc7a883718a42368c9c242a787ea199c1f84265a6ea223c25c8027060e0c244078f491e960a9c45682391e4e087446584271e9e099479982ff0ffe008a132c28d04ca35d480a8f04854f4dd44078371111e0a9c41b829910b120de83b8022854f0c2479988370b4a0fbc43982a710b121ce22487fe854f12a42588d750046440c1538f050a46075c7a848379eaa3ccc18484b909520fc433382a90b99203e9ba8371111e203c45488370482092442c81dd039e21cc7f28f8505fe440c0118e8b1f5607e45af83050612479c48782a926ba2482454d37506e2203c9c081dd03b2073c4398fe504e63e12439c4a909621484291820f204920de25484b1270207740e78fc91ee214841079102901f12e40138239101e21640e784bd1ee1203e456888f060e0c241208247043a232c7748ed71dd6) (ReplayFast.packedGroup 6 0xa84156884d0cde21b44428503044a089c2ea86030b5a14cc000854d037234dc90c40018de21bf437c872903e6000403c80df027914ce299853f0af11ff604081a305160982216c5d90ffa21c20dbc88705ba0b3c437887710d61764438915b110211bc40b8193889644dc21640819106064c0db808105ba20aa040c193110e16942ec8871010221fc3f6882c810317644388883032606dc44385a50d5e04c4437862d106202023f6c7ed0ebe224a418c13110de18b42ec887102fa1abc1728451110221dc67185c510f6221423e854f106221b42ea82950e121d543e448318bb221c417281a303421f4443e85d30e121d54970828b21e906de44385a50bb221c425d81a30956068443585cd036e220435d9129105605f440887550eae1d1c3d5882d10fe04c4229886f0926464410e815f18b221b2416c44f00f506de2ec8871110e21ac2d28185036e20ac167886f0c5a20443ab87ab217e11242258817a6d221fa408c5d910e2068c0d087c905160a3487a886c836f17644388185110e21ac3578451078e201443b81b710de04c443f92890ffb0a6442641b7826a176443888870566045431681b70105064e2d285d910e2220c357819305c220ac0be82df0cce198c435849311020f0443a884d053244fc3ac87d50b7e221428183bb24b2180c43d887d0b9e46ca0c9c883032622040c683c71009064e2ec819304311b660d182608bb3084c10a880511060f1c84a8880826304c436c43298b4a16fc68e888510da1e8c3e8887c836f21bc41580af0652221c449875d0eaa1c043a390fb006a06da194cb5b1102085c441826b87760f0443d810f10e906de0be862d22fe4ac48bd414fa27e20ba08ec563041104662f194170cb230c407a81190c2a1ae40848c33031a0f1c4fc41198b8a2cfc2e085a50bc6505c32c8c31278230dc35180f50826120c496862305160abc1548ac317822dfc0c282fb0ffa30cc08c927706520cb45f583b5183d04663ab87ab0eaa1d1c3ac87430e7614a48398b9f043a18b415c8119023a09541378651029e133c0d285d9036e09aa3fec5e307822fac8d983bb183d196635d8c9d27b9195e32c866b0cad1fde00a93bf215d16ae11882c28a1726644c884191329134e00a85bf0d124fa465044bd982a29642278c088973457c254cce10fe106a62af828682c700f40b1417384a61ef401d903282c74a5c188400b82e6121435c855d00164ffc9fe83f4801706a40058162891f1a9494382f882c7157435c857f002a157405080a902e6121430890990a36143c28a8337075614ec0b19409198e240c18cc34f1411002e00a81a90016157435c80a102da15fc28d850f09720dec18c94088353002c050816d1af606a418cd3d1210106a600a816d27be0cb415482ad282e0f4435c848502e615742f1869b1af6002c09a80dd055e0a2c050816102d215fc28a80c90c7a06a40a38449091e2d0418c8c3117022e8408f91d1235e435a247c48f2246362c3aa8747069e2cb45cc8b7123a22faa247c7f7175d002e050816d02c2002c2f18d7b091e4f44905448f802a1ae424281730aba1a6c15782ad0afe032449882e2868b11cc1d040c9802a18fc3219408801700542ae86b9014205cc0b68161090a002c2bf86110a3624c49e881068017157435c857f002a1ff406e84a90aba15ac05582a90152070c15782ad014205cc04985f3090a426430b851b0a1e12e419b837b05c60acc31f9409004a068c9e883eb102e20b400580c91c1238442c68e288193127c28585ab01920d1441840c99d22397425e8e6a80174f440d1819709a6123c28580c90016193c1a28e711cd614c425e434586ba2042005c1a3032e002c73b8fc3068a20460598810801700c41248ffd20063a440058fb0819320e40648f2a9073193c72e90c71e3d032672d8f1d1e863d34016800b80f20324005450b90d2209c0338922891f068c0cb848f1072142c6eb8ddd1bce37a46ea84e30a62193c26590589073068c7078e110c9e12244b3450b806e09246fb8e371c06387c7148531099e01e427180c90a1520b6416889b089a225a269c1a3106236ec6f08e2f1c1600dc12484d2906320f44188f871d1a20e47a9483d9ed23c647378839839e02cc40148318a62431c72b8e63097b073c25e4817a7a2205c1a7881111ba20e4491890d122205ec01348179412245487088dc8ffb12a42ae80a9014a05cc24287fd2132146c2878337075614ec1c647fd8aba0dca3fbc3c313a91e2e0bf817d02f6277236cc1a30c8a0b0a29bc17d02f6203225cc55d0d7202a41d593fb066d12a62ae86b902e6121425490990afd12a615782ad0c721914171449982da042223bce130682385a201c34306b23f6a1fec2e5022e1b621ecc503267d0f5626383d909ba42b21c9c6a91a4d0c2674a8eb504923b0a183c45121c102069438892802b00540404305889a05fc3518b2a802b005424c426582ce04220fbc42502a71e2c186401587aa09940a9847b002a086c18489330832105c49d890521be22c42ee81f7060a0c1c23b8936860f24cc49f86a30436437c4588403060e11cc2548891043a0b3c466430788920c1c1848b45119a4c5c98d426587aa12e423281530a6e0f548b0893f04ca205c49b84030d42114c497862b072611ec2248467107a05ec08b8e1907f90e4e04b80950725)) (q (ReplayFast.packedGroup 6 0x220410b887a9103068c0d082a3050521ee00081b1115620241e188af1b4a22ea402c01b0026085c03a4469a68606846f9887f065201e482887b90f761bac3b5871920c6441c6f2835118bd074e00081f903a60bfc43d880510f611a40d081a301e60a24340913a90f7074c17f888111e2226410b88f70342068c23487d10e8a19bc1e0887b11b922660e982ff110223c40d081a308d21f44474828b000207e410c880d01e61d1414485cf0d021a443ecc8fb08321aa40c1857f09f218243ec88e10f4228fc9db488188d2074c17f828b000207e44408219004a208489c86b10eb21f540d081a30fa220740798745051220942e786810d221064992857e804b0bfc00081f9043206840d187d10516060417b87590eba1f543d0889901e61d1414485cf0d021a442bf889f004a24e420c8928804b06840d187d109760094255839b08da1734425489f89f21ac430490ff147e24e22bcc55d0af12266145818105ee1d543a3875d0e021d643ea889b0342068c0798745051225942e786810d121a44355857f09f2180c2d285af12ce0b44170886f0cd2211446a895d089247c487d489598be00e489748919122247c48a841912192246448841d082e2552448c96508362542440c4690342068c07982890d22173c10b87450cde1f440e9828b003612cc43d83370b6a314435582f90eb21f5444085070c12106c20e89509103241c9d6891490f7006c2598073021e0ce41b5446983a60bfc00081b1056211a410b88bf01ba22ec1e0887b021e22aa234c1d305fe00040d882b103f2086445786b91012451445d8883078615742bc88aa83a700040d886d9111211a440481d30532229c10a88bf115e452c1e388ba83a71b6400081b108d2202444481b30346065c0e9867d105e220479c8f111e42394403c808d216a412c3b182210d8d22060d181d11f72091c76c467da01622ba0e9c1d322c200040fc826ba12a08620e9c0010362202445d81d3114e085433e41d3800206c445d8809078622ac00081b103f20bd410c851b118222ec89c87590faa1c7c2b586b109f22024441889104d6074c05988811e2122461b1888fa13e221e0b0849883a700040da81a3032e06840e9826b0a6202cc70281e9034e09242a186030f6a17442504469800206c436c8889095612cc10b8213117e229c14c846910224934442c10f10f511a60c688890976068c25581a11bb601cc455850507823ee479b88bb115e092406e84690b9a3fba441c8bb10120ef44594881834237e40e68dea90ff068443ed38b1bfe375a43dc8bb11660eec45f487983aa3c6a43bcf6903a23eaa22fc45f07290c3601c830c90eb3d940e88fa090e739840e88e829087129c421437182fe0dc2438c18105f521be31c936a90db353c9ad45ab825216aa435c6b126f1213600a81f900024412425d2a907ed210e2579310907f113c595483d88ae2e1222fc39b08be0e3a3d6c6a50f5920e622588ec90630f0445540a181424082399c5e3278119f61e388be84cf1ccc398815b04ce19f23fed13921120802385c7fd10c507f60fe870a9057092491648238c4e18ac31693288fdb230c41187ed105d208e41788a5105a04c445b481b824e116c8a74811842e12ac2598810902f1bf446147ad8346068417c913905161eb44314811a5ce147a402d16104311ff640183c710cd1eb614990f511751e8e9dc93ba8e5343d442846fd85421b660d181a121e9176607a93de8b5b16fc31041b79d46090c79540018002083c0db45798d724fea29fc6b50afd06de29f81b7000204f42bc854d8a9a25041df88208af306dc000813d104625141de89628a9b0f1c1dd88188a7f083400045339efe3fb40e88f3888ab06049c1442d9ada14144b541b7885a068400086830412058486681b6885b45140db432983420aee6ce939b1b6509ae0d08e611ca2073c6dc41b9897612ac40d41b78002083440a8001034206dc49a855f0412058424a41b7800204f41df8924827b02ac2b493d28103115424640018bb221c409e882b02fa000443b8081110e0b4435a82df10de21ac08a842d05ee1d643ae87550e761d0c3ea87010e8e06dc440846d037209ac33486270c720ae443f824b048e11347ad426b8bb221c4358884d10d610b40d181a10b4a16fc44287a310fa1f4443682b1043a17549098f2103a2180a0dcc42d034606845e6887f0c720ca433441b78102221c8b488768103000409e882b0ad61764438864901020b3443781b91102114431681150d4a05f44498c7b22f61d543ab87470f5606dc15d41b9827a192404082cd10de18b441581150bb221c4352800102fa15ac35f88930eba1d543ab87010e8e1eac15d912d18d645ec0dbc7f9027f077c82b4081910e20ac2ec8080827b04f4224839b10ed04f6167886f00020b8416e888710d604f410b8804827b18b42ec8871030220443ab87ab21a2221435c912911020f0c1de887510f6146c83840018002220c6488881078e09ac40240018bb2221c0db882b00020206435808110fe04c417140818bb221c40be88110eae1eac3ae87530e021d643a1842d0342045c227862b105a434409f842b110a092c1e88745282e21b48df887c8003221c2ec8871036e20ac0be87fd0f921d6c3d687550e8e1d7438087590faa08fc04088830d5e065c0d082cd10de04548c8917f0db2) (ReplayFast.packedGroup 6 0x3b40d181a11e1a3de473590311f21009600980c5004a0aa41568889050603b404d4283804a16fc01280130b4a0bfc15482ad0cfa229c17182b30fd902d605a8f7684cf068c0d0824720963d8a076c1a3034203b478682471ef103b60d181a104a64ae204dc1a303424b8c7494025813623040768025018a06840d18e5f1c9a1bf44da810f848e38ea076c09b018a06840d188c11e163ddc37e89b5016b091c75840258136230408780c50342068c3e886fd01e60a243408691004a02bc10b80b50cde03b443f40258dfa0094412410f80260a2c04d82ff11f6065c3ac871f118203140d181a103c203cc14486810d22043c7824197a5160bdc4b58181042e2092087c01305fe0a2c062800103f21d643aa871f0e56078c88f84f906c2252448f810f2485026e00982ff051603140d0809b114e0ac435582f9047e097c3ac8283056a1c7c0cb81e303c23c342fb880e8137026c37e8266856b068c0d08e4d1cbe38ec5798e6a8507068c0d08f0b1eee3ac45798f9084cf004c17f800103f208640d081a301e60a2434086910afe06840d1801305fe03cc14485cf000207e410c87d1051613e48b08025101a2074410818526cd009600982ff000207e410c91610342068c07982890fa20a2c01286910d02173c47487d911e107ee1238ea683d7155c699409b8342068c3e880c5015e085c337809b0dfa03cc14486810d2202d443f83291be603b626780370a6212ec0d184ab0342463c91b86490dda1bac2e687bb0e2e473c8838f7504923e3a05ac0c50346006c0d084b300e644ec44883371d5a3dc42da82471119026e10b866f00260bfc14580c500020684784842d0a06246c47b86ab05f21d54395911f021e2512009c013018a068404d8f0301da02d40f5829f03f60b5436c888883f7068c0d090f5114d07ae4da86fd118102d600980c50342026c78180ed053a1b64460409b802603140d181a1016a026c0768f6f1eca39847bf814f83f642ea076c28f052e0a4c4da82d511f502d600980c50346068405782170cde02d40ed8e671eea3dac7c680370482133c0d68d1b246d02d605781a11cc23dfc076826681371b6400980c50976068c25581a11182026c10a82d505b222fc33788890b9a140c7ba8249053a3fba04dc0011012004c46080c503f212ec0d184ab0342229c10c829f03020bdc3558f6f1cc23dfc6998759032e19dc2a587d5047e09247c086030b9a13e429f4013818a00040fc81a3003606840098283016a026c0a781eb03b2076c37382b51cbe36d43668e668dcf00040fc81a3003606840098f771bea3e34366c24100ea222428d87fe829f03140008217042622fc453829911120b740a787550e56447c06e88b31176043c41841eb818a00040fc81a110121b344538219053222240f588051156019c6ea46cd8342068c0628f0105aa22241218e92856b03140d181a1032e09341208ea8832f133c01b8889220e0b7c16e82d5059a1c5c38988c3105e229c45286eb0e46224c3aa874722fe065c0579236832f00040fc82b50431026e05a81a103460a0c062800103f23c0c7b28e611efe133c04d80af032e222488382d50e26086439182b58ad641420cbc0c50342068c7b78f03048e3aaa076c6ed0eda42ea04dc1a11cc23d9403c8f03006e3dfc0d18f6f0002065c40482170426099c45f88a70dca1bac373855125161ebc38b87551a3e441c39582210402026c36640b5818a068c0d080b501da3c0c7b78f651cc23dfc01b923703a71b9437587af0e2e074a133c1a11e0600dc91b8f6481db02d4147829301da085c10988f701ba23c41e083bb11ba043c47240ed900e0b5440640b581da0a3c05780c50036068400980b51c9a39a40ec8db500ea0cec01f9235193d02d6032828f0002025405780c505d6068c00d81a1002602cc05a80390e1e13343968eff1e02375429880750676317c82687630ece1ebc3918d1f20a218b415a85510d42099c83f472d899a00e4062800100360684009910708d21c5c6f5876b00ea0cec187470f803606840098f0b1bea135464f80750e2e0cec3b58c5e88d314c41758037099e441c8a8870f0e2e1c4c3d786eb0e46347c69285430c5a04542a886a120fe1cb4133874881db02bc06281a3003606840098f031ede3d947308f7f006e133c076807506760c3c0fdc7630eda1ebc38c81d39a3e087488340ed818a068473080b31bd903160e982cd000206c40e980c505be205a062c0c508d2074c00081b1042e03b416a81eb8dfa4584453829f118215e444140ed818a0854062846903a603b428d86b90afe171469740ed83a6031410b800105ba06c437e9161114e20bc4528809118222ec3d686a50f1618b408a84510eaa10ec0268c7b0e8e00d43f29190818b11a40e98001036606c40fc82df05ba0b54166821901da0ab433786fd00e6229c461882f114a22fc43f86a502fa224c08a855103f607ac3ae80c50ea903b600081f903a60b5410c8469036212ac25980ed0a3e2044440888481db00040fc81d305aa086423481a100e6376a062c62d0e8e0ae437e800105d6065c0d08ddb201a0ab403288c12432056c2e980c501d911a60e98001036211a437e88ab117e0b7416a82cd105e229c452913f115e0edc3ae8395073622cc3a9836f06f2112481c88b688d3074c11f84ab096615ac40284690a46))) (q (q (ReplayFast.packedGroup 6 0x11d42ab8803042a2f0c0c0829b0d562fec17d420188fe12046188633090a30842418c2b02e21a4c10b820d042630e45888bc3158a153c04f86af0532472c9458b810eaa1cac3a3820123aa41d2403c47f090a308440387ff9622083c3ff480788fe121461087ed1682155c401821517862b1414c8d33035e06c4402c7451701200e23f8485100330843ffc3bf187119a62df86688fdb0b7c16e87ba8fcb4d3c52447df9402112c4fc4175808a05d23ecd1f318851f2e5e0844b17911eee23f84810f5b1eb461e8c31089e29923d6c78314d6112c5314783889a114461b472988fe12040d1c1a3168d1bf66438d5a8def11fc24092aa8c5f363c1298d028b87170c6738cbb049233222e1c62f1aca091c68c45bb8776299c2268c32879f11fc2408485183e30842268a5e86430f3c19045b388da16fc87745618d221a0c2b2856108f6187a0a6c25f029912ae9a48253268111f672482531cb511ee2e185bb01bd11ae8958d88881b103407c840e84d3135c30b81aa834746845a04131800604c4427826905ba0b7c16a882910d22154449875d0ea6216c1ca836f06f2456443041938ba6106c99f4131895604c41458003042a1bf414686f68263000c25582690262085437e82e1059e21a4429885b08d6218c2378193072e0de44304131800612ac2b5847d04d20e7410a86fd100620a40c082f70eba1d543ab87530e8e1eac0d1885302620b4443088690dd220b48ac844f22f216cc80f901d20a9068e0c08001012a000c414823f05d6068c0d082b3022a0b8c35a872910a21f4442f847b02b6039414490ef08da216a396c2531d891ca608a821d23a20ae4313866908da21bc496445d8c721172385c5e30c3d1bde0d181a10e5119be0c38265229d1536227866e88fb11f4255c003000207e410c90950e1511f6255800304d21ae4838851b08fa218c6d2885a8957000c11f84bb09561734333839b10b514de0b0902888fb200c1e1885684d31cb4134847d128a0ef44b18443126911f6396847d077a1bda23ed1610e9109a62a6847d103220541349169104d09a600085510d42452c0d19155228a4334400867f02ba09a4161880a88fb00042a88065077e24948b4894b0d4211f48a588e488fb4f3c3aa9169129611f46d2894888fb068c0d09145219a1a0433f815d02be0a2416188b325fe233a134c1150002027c23e81a3034214dc40682fd0eba1d548b5872b2432039410085cf04d20a2440447498006218a3a0c191020d1cb600188028e1f000c42d46fd8006215237bc00310b91bce08c810680bb01746ae46e78a32144c06f46d988d2051a366d133210119f605480288cdf045c86b879125c1179e1df92d2881b10346c485e704710b0616082e28cb31e0c3dc465789a249542db463d8d221a0c30e463588a6124c0af91d88b3b00bc03444ef89de4f6a262c3e90b2e035a25fc29b26c21f2200ac015098912de00a907c8967005431e441f802a107a095c015025511a600a9192885b00549f44329802a4efa182c01527ed0ad600a8b4c850700549e1426d802a5022133c01519d9089600a920083fb005490141d3802a433a0dcc01521ed065e00a909c82e7005431a414f802a406208cc015202d03b600a901a8053005401440df802a12fa062d2e10137458c32b4025a7c63972010c59d08660faa009c03b2461000e0d181a1018a004c14582ff004a098c001825f0562183c30b809b0b7e00847588e931d5238ec75381d3006e3492010c5a5026a0b8c098802111fe23b42278305023223c48fd8659282e23a204dc09b01be16fc09a861704be169414582e30262008447f88ed089e046444591fb01da23a41f694168233208c3a087ab0ca61a8c06e88f081db06847328f0704ce3e2a010c5a5004212dc0be82f70eb21d5c3a187ab23f603b44168959282e0fb48928399127903b601084b7129a505c1f691250732046206fc25f0b4a0a2c06f80ed059e06e446388d911aa4a2440d88d281db0b8c41a884902622104944862b108a123c22493dc81bf0b4417088328137097c04d80df0b7e0acc12f85a505160b8c0dc80ed043a228444d862d091e11242259369112d03b60d181a11cbe3ddc7b18035195d037e12f81a30342222c41a821d05c206e447f88f111c211bc9b488391ee5026e15981352445000e01280ed018a068c0d0809b00063ac47498ea91c76053c753400380260bfc012826305620b3416f823f051603140d0800301be23ec4b688d7032e1d643aa871f0e8e46442c4828301820ad206fc003004a098c00982ff056208fc14580c500020bac0d181a10baa037c72f8f771e0234847b1826d027214c48a884690e861a7c32581fc81bf030406f925d0f79037e06081a11c9a3c2c01a86f701bd000e012826300260bfc15882cd05ba0b7c11f828b018a068441a88471066212419480030d560be42d382250de61d640b9871f1dfe3c2c0f184fd2465026e0d0809b1d650a0e415828308590ca60d181a11cbe3c047b18ea9006a4f343de40ed818a068c0d080ed06523aa42f981a11d260684415842d806e38ea194c0c503423aca076c025018a068c0d080ed06523c347bc8e6b1f22053c7b643298be603140d181a1065233a47804329818a06842c482831c9a3c2c26585b70f961dac85d42b59e0a078c0f087df21950a0e01d882a8137) (ReplayFast.packedGroup 6 0x11f4748484188ea08e241ccb0117964e845b54835876e29b240ac815106a0edc65f4835902a2d2c1e08b48906715ec27348318a760e3a417c61704be1eda415c2150561209e2d98196904b4ec417d482393160ef455a47cd852606c43e64821a6c6274a40fc81f18a60ee450f481f87864d5a064c2ef019205da2b6c0350ada49aa1fdc3fb103b107420d8b4e903304b401448179972094c1238fca902b2cdc59783bb16692046228844b14ad203609681290051202e30f85df0471202699883b907862b3a3fbc087071907f60c381fd028d1fbe0b090d28fbb0bc407981388f9b079c9d791228b6b1f343ee898b157216d466a47dd87820edc4ca85b5159d1f3655d8ae7132e0ed42da8ad08f9703d4084473789aa4bba37ec84d0411016e02d805702711b861238ce88d3703542d09264856f00cc15b469789aa242a28ec62d0a391a4e1298b568caf178c311405d951229e44da829514f5001e003805c89df001c2774637800e1fda317c0070f9918960038d288b87001c9ff459b800e4ff224bc007224d121600394068907001c6c14481800e42ba23fc0070c4911d6003859a819f001c0674051800e014219ac0070c6d0a4600390d8851b001c3f74201800e42620cbc007032d067e003902c82ef001c34d4139800e05da09bc00727fe4a4a04ec3050c3d023e003805d066900be257859922ea0a22003c007051a32ea003c02f007a001c2e18858800f00f42e1808f214a1db438c8007005e027465a91071a31027601e85c3011e42943b68719005e080414883ed1952441c681408f800e08041488daf07da3632003d1a50d2e120c2408007011e0274942400789a2170c01e83110eda1c643de800719e502762e18068811f13442e1802f2231001e26885c3007a0c443b387230eda1bb43b187370ede1ebc2d284852522001c939802f08fe120c23a853100f2412c8289057209a0b9c316856f0aea024404781f9012a04e409b83c7077e16ec62390a70c5e0fd4917831f2536348a003c19f007a02746d587670e46001c0e884c719e6195c68b4007807a02746d587670e46131c00384971b5e354c32bc57320a1125e04e8007007a36ac3b38723098e067c8d184970a0617dc6cc90511a95125e01e809d1b561d9436584c7092e170c01785090cae15cc2c48692851b00bc674419f833e170c3b0419f833e1db437d828d007a00bc10082911a320fb440446978b8601a4349419f8b860a342d291a31a064a6c0cf462f8b4a170c8d18d73253601a46aa45c3a522120c24285c2851b4a442418485051a170e19d833d069e4a046bb45bb80a645ba2cecc2513fe0ef461d458d842e21b226dd107006e34d225fc217134d128625784a70a410fee59a841916610d7e20c8b0503622dca189c4e309410a3601786d6833f01a467c4175894e147a0b8c33b16ad01a62688068809345bc10790f0808b4a0c1fa402f80920fd483d823f04020a441f6866702e205d40cf804504d2027400384971a06342401e84c706221d8c3b687650ede1b84365872919fa00bc64784a3035617cc28485731a2d00be25f802f19050116022817519f1067e0ba82010522199c83d8045047e067c1aa809d04d233e20cfcd0902eb05d404e828d033e0d541af428d82ea02740cf833b06820d542dd419f82ea001c3c4809c82eb05c401d82010522199c83d83ed008a08fc242861709ae09a42e68d571ab62fd42c084d5252249cc929828d0676411a0b8c2010522199c83d8045047e31fc1348cc882cb014c93c404984020a441e883ed0c5d01160ba82470436067c1008291009202742e183ed000e1bf4681858d02ca05c464184bf008a0d842ce86e10eda1f720b8ccfd092e120c2429281067600f426383110ec6128434b8d1682cb0d241fd4049848e086c2e186fd04020a4401e83ed1a0605c40b284851a2e133418987630efe012467e9273020d05d610d8175047e0804148817102ca333463f85c319760fb4333861709ae336466985cd020e00fc26a821b090a49cc92987cb067643940244175851641ea034c24b221900be017806909b605d2404cd0319fe32ea403c03d254a1d82369c4eb06710fee1fd87290da62c52401c4d5049a32ca3ffc2c305c51fb627685208fb31a341c747cb999e091c6aa47bb807a207a3c4c1d12701080651f82008e530fec824462f8902120c2e192830c5e334a37bc41d0832301a34bc53119e51a4e24184811ac64a0c6c6468d803e0faa342c98112f6112c4be46698a02141451945bb998a35da25fc1af1b4e075c64143cf8f12101a190c1850832174c25f428d9aae0fec6aa426f984e0ef4500420184021204242826f183e0ef41dd89f9042e30ca137c17102ca09bc145810884df080422583cf05c2120416b87cb185e1fb439481850d620b3c5d2863304de2e1c19082fb0eaa1d1c83a821b21bd09be2ee828d043a09bc17d43cf8642112434686850cd21eea190c20108fe120434987bb05b21f946c08201030a1fb437b8321079e1a5c34284810832174c14d933f09f215fc2dd469384021fb423f8481090a0b5c17087cb185e1ca43ec81850832174c25f8c2707760ef486082171401080623f820117420b4416787ba840311fc3f68b41090a308410089fb0ffe120c23f8c2b0fda2d0410089fb100e30ec2e98481186218cc17384851842)) (q (ReplayFast.packedGroup 6 0x1a444664b45894644524aaca2318e60ef462b40cd819a2552598c6891af92cae5458cd7157906260938188963f4b3c78f418988b6062258aced91e6e091c7dc490b8a720e1a218c3f507ee1c142188d0e81a34d1c2cb80d1019a242c11b4b05936a2c1453e8503166d2c1628393d495132a249c68ac70a022b22579c43507d52a6629c838c8a772a6465e45398a7214ea444c5390aca22224fec985150a0f1c541480193fa2002568cab3158e0f0456249fda11627f41de8c22959f2b0456383bf13192b2e8078a7293574b5ca0689ab077626c230dc65d0c352b0e24288b087cb0f941fa4ab1968626a41e38b4091730bc445c45ed8bda45d2552c4ad094a1482550d30710952a7623d88ce8f6312743d8491180722442400c80113f5186e344867f0c3529e653c8a669533417c18f4a739c622fb20bac4af02e929c64778200906b47bc52c883514e119a63348a730a0e28c254bc3c7077e2e9a2f3ca6f12fe0ef453844dfa5aa328c96a85e709bd2a4613383b0951b2b1c4c683c715892a265598bf10a062fba543ca670a0629a253fc29f23c529ee1fb83f508a60faa53ccc41178a15346194a519f2e091c75f40c98d72032215bc353056d24fe1a5923887fb05f41fe483d89a220f2017c5a1005d151e2678546908700e4657459f896a210a134c59f127d05fe0bf903484b7096c134459386c63642268c21702610a460d78290809b05ec0264027889e009a23cc4d10b250ff623c83fc948317bc9664a29830a4962513c18727b1283e4ea88a7178528268498ac493032bfc55481b116cd25ee90480ac92db02b409c496b8a6224b244ac04b112925a6266830b0ece1c8c82890551f5124ae2668f151255237610b813111b9259e5fb8bc692cb0a843f8496387ea0fdc22d83ea92c30e541c7895f88ae0e6a142c285263e053a46ac8d50a4525764ae895f053622a4564495f95520a745e3495d94fe22a4591495b870e0e242568959802e071a461c8c317c110ee34f843a856b4c7c15a495785a21fec153495581a204e20ffc1ff05f5254e00f812d2355254652882971481253e53f8acb151a2a740a48ac8852b2a645438295154925365f88b9917e605245b8494b95222bac5418ae902922a824a4c6a518891f26352929d0f91251e34f85af0c0503b6076841091bb06e446e435f883a0d7a4a2c3f1019e0e82477c8ef07ed10ce21983f49287086c8c847398e7205da4a0c329040124fe15f8236927b08fc158493b810e0e2249cc51701bd24de15f82590c4924d6096878091530a6414f89b4901f428440788a892671aac17c412982520892498c57f125f15642ad8014925b1334495d05d0a8524a607c86d100520dfc06f463d8ab2156c23d863c924b32944924927835e0714148c1ed0521249658f81b8924716bc315848e92431ae42bd8611019111ae23587d0918f19fc345857e9023156c46344bd897a204452e844d181d247e5f68baf17e64bcc52947f782561fda39ac09f0e6924768708854836706cc363491787ee0fd40a1843508e524560d8911e921b08ac45944b1869e12c247dcab311f62c0a42ccbe9121a2fc2429c85910a6244e01f8e508f63131c3d84911807a38e2207c34f208503e607c840e921f07347c7487390e63942486c41917d9242e177813880bb2a2402e49098b7e4f9a483ca33144e0a5451449058d0e1a642bf49038d0249ba480c0cf07e923fe2568338835709740d547b18f62142247ec32b005123ee0d88b7091f3046408448f7975e0a4c3a28b70873f0d3c1cf447597da1f345b840fb85e2037c44c847501f50cc65a08d8b1645017e02f8331189e47fa479c7d100be362202ec05d136a0a7c50748f1952e2ac414a8af091df00841fa48ed89d217c2475c40907e923a65f48bf3165a2ebc5f8832117d9239e40b83572585239644c8b3891c7058408448e18a92041a46fcb8116fa0ef44df48dd8a7a037a46cc37b0a79103e1f1840e87cb0f94239463f8c8618fc37348d78906420a46ad0f923fd1826353860891a7134426a84cd1ec1228e161863f114523462cd85c307e9233e34886830c3d2336344853d1131232e32292c891930d4419e8f40918f156400a8d2e918b0df481048c3964e16bc5ef48c197762c842d78bb8917f001c19b48bd80b6070a0c4c189028d22ee44f82c304ee05da44fc689057e0a2240cc65f113d16ae2d58818917322640bb424b9e763c841258e98916f4ad45538abf19ee2ae2442cf39110a3b6a45ac253004922ce1508b3891630a440e448af84f605da0a6cb6f029a4402206d06d08191ce639c85eb01bd22b62288a38902f32e440b930d1ea908be08c822e91570d5419f8f40914f0ef45de48a597362dd460a81491825228e32180de914347ac63e489f8cca05da44dc89b1b9e0d0c770489b86b20d046e548998bda17a406f4897896622360958444911707e400085670ac6222600a90868a7714ec0bb4885848e3eea441c60f0c2a05da440d32b1d1521fe7d285f71f4121ee27a8912876b34f41da89d690bf1a2433f861c90bb0d441a98de490b7061c3c04197860a065a42cc4c72495215e08181010271214e263927b18bd21461e18b26909f11a409c4083822e18ac041484982d205b406b46f98232413a070c0350df21bac07043fb87f626d2423c015013921169b289b088fb) (ReplayFast.packedGroup 6 0x205c0d1481381e60bc41b390b9210244ac45d82e283d7083c1f28215056203cc8b083f708920fd42b5828b067604c4481836d06ca241426c8071005e44ac34e828904364dcc9418aa10ff62e9c1598d21193e204c4b382f90eb21cec3ea859d141235946ad8c2b187a07ac2e985af128e074412a481392d23ffc7468fad10263d4a64fc92b0661310614188c69853327c46682b092d704dc97e83ea925734bc4da492998762f0c615935f187924161b6836500aa2dca3ecc9d51b1627ea1f2c2a122c20ab410783f507ee08fc2b5813105be096416e82cd0fb2144428b857d0af60f94614890506c648844688c40920b2e9c1fa833b02620d9c081806d00e224a44828d1706f60fa406f490592f604dc5ab8ce712d633ba3ecd16107ea0fdc2b584d906da0d944828103020201b43ec83e5199a33dc61447d986ca0fd419d84ad095e43f4192892b174e1f62495cb571256339a219c07100510f961ca83e508e610cc46e4cf7827248241d380ac99cf3d8479580691d4503b600f83e301d910366c4840c81ef0bc40bb88ef01ee33da59bcb371cb90eee1dd92c1078e339a346c68d07192106684884095ab0ef456a4d6d919609dc8374cb199620b8a6b1cd6313691bce03686f29acb27ec20c89f6975b11445004bab84be185c88b4a97952e2eb2377c62d175502de0c086ef016d1f7e3ef89fa9ac726c420c89ac9abb2cec1de8b408da71b4c1b34cdd99ba317a6adc3bd08323072423c3050c46144c42348498412212437e4d3b810a2a4239cc73924ed1e0e3c18d3a926f19fc49b491b8262085c48d48678262085c43346018d3e1802117c4bb045d255e16f89568107113c041402782fa009a49bc68b126d35667c4922a91430a2c4504cd58ad22314522c3271a2d179e2f38a45078e179c66a8a449aaf4d644ea4d5580e201b401447398d021ce266ec03919b91e7e0c1879e9aa70a7c14b89ba9a97033411a4d3ba66e30f25bfcb7f178934de9938a489a6b0c942b283aa9a5f2d0420c8b3c9a1f40841d68565066d269e68789a69a5336cc6d882531b81349e00f80d707ce0e32691c1690fee0eb21d9cb6f1a9a0eca4b6d027225625b2690c0a51a3f099c8104a5592ea296c1df8a548b5716ac3e24aa1a6e62a8268ec2f1243d346e93284af24cd346613b82bf02ed345e05283b09a1f343c4d983c316b1343e1e283c1136134261778234918b00a405288c487770eec4ef4d0185c60bbc6804d038682381a680c139058205da67fc35106a638d220fc41f23990eee1dd89dc80b301640564c3988322d425d4d2cb187128ee1e383bd175125c651d8971078e28f267ecaf115d2114451941cb84e6072a4b6c3ad075602a49ca405b80b609e44b64cf9a0da0fd267bd373051133ce71a81cf1f1d33c60ee81d11bed275e0c8911d05610eee1dd83c713ad0ece89581c3273e015c1d9499787860f044cb4c59869e3162676c98b15720f1c55d4ce7877e2f2a66cc5510e191cd64aa85af23c519f60d88734814b029433e4cd79a8e40445f74cd5877625e2071c0e30561053e0a7828899a747a45774ccfa82e40dc1584ccd81a64dfa65dcde91ebe075c7864b378bee39624d3cb37166a0f1c4d34a6d8e3e2d5c0f44911807e2442522c5e712fa0efc53647398d121a4434a873892a347845b78c52920f444c5b7836483d72f0c58889fb03d630822a1ccbb0a8513be4838951053e0a4c522400789de005c00c8006870b0e140144cc991321fc20efc1df1a3d151695b8544998f1e4481c4881895a498223bc88106ae0d546de4403880611da428c851134924c610b813112612ffe5ff89f3077a305264fc5e1193d068e0d18330998b00e49284cbf8a624942411c085071920864108bb4901320244114cbba0820c3a65cc20f2255311e2de85c701bd102e1fa840b188d32d635c8c890afd32ce2679067035932c64658472995f320c5538a7d05362af20ffc52b03fd32a656283c3131904be9b6812e993b2ba4555829b15050ade26682b69883327462080de994b262c55a83bf1575328e35f91709047208c55c4ca181ea3624a0281c8993f1a242ef88dc993b037c4768538930f261c4cc406186560182540ca81136a10645414c8f89d622fa643d1e113cd320e4548bb9053a2c8263fcb571e6d31f62ed817e98e70ec4054916e98d7120c06f4c538ad2314a62cc35306a238aa1a6cde1069a3cfa629c0ab0411311e1fa83f708124792622c8310a793106204853882a7054c2114c37898e13347f6451f89ae147a61ac0cd0479001e0998006986744ac1b34c2f88da0fda611c44f14252fee8248f0297ef18140e1912b038a03f4a024bf5819a08ea5f4d02110d92f3613383aa974f33c41fa4ba5a7060bec9878c70963f12bc425430986122c7c12382531f312e8e7e38eed048e3d3a5cfc52515122e6a418c84b086110de1cd8395086e20c25cdcce91ea12e665f68d8b175d13be2778336970f0b3469d40b583a202d25c2c57f20e24cd25bfc9d516fb0efc5de4b0f961e267a4aac95516fa287c1df8c5296fb0eec1e38a0c96eb2e8c81c8c34823b12b486d811c96e72c5c2bf477382da082213ac275057a04e2392c7730e4a415a277d0a909dd2d7e104856926992d6e08b8428969b0c945a5c37b01bd05160a2814302712bce1fb8af307e9111e0958446919b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39e42dd8e1100633cb40188fd50d2a44ac3438fc51f7a07647e687170dbe24fc7e546959faa07e48628f988d0f000c7968fd5099e1a1c17f82191f3215ac83290508d0f01e47cc4671854a086203ac00300e919b60fc90571f31198626683530a85196e34086c101c518d629890528c3313341a8857318b503b633680ed11f917fe330865b0b3631aa2f8c6ab0c05016e02d88bc8bdb1574191836507561b4428b8511169505460a880b1028117165e885ff0bf63d7a2d5c5730c0514de2d5853681ef085c07b410d821a35fa2dac0f90e9602922d9c36f072914de1918c950a6e0ec22d5c3230d061a4497245998da60db22b0c561076107d629881f489df2d5c79a411b8236224a273c75f227912ae22983df0c6a124c34492f489232fbc4f283bf17cd11d6008801900e910d602780ac869b0d5c1a64361865a1ce21a6c33f1c390d2e13d81c486930d2c1a483611c3d06261a681891bc90d2e7fd834b1c690f4e2828c7686bf0f7c3d64339919a0a2218cc34b06c23fca160cb35146e2c846568b3283fb2edc52d8c0b0dd230620c6cc2123122c420c4c34b1e8105be20484f30b3217c20b5c6710c0504a614085ed167103967a885731ea5034e3e891ff067102e6267867880e708fc171406f89563f547b082471df900be10288ae8007000c7ab818d00de0b7416780b9021203cc07782350cde119c237816f05ae062417087cb00e604d410b820d0e1e486c08c8077005e034c2508aa512c6191c00a86130905034e10b938715a2034c072829305322c62072d34319ba21ca069c34f2772103a05ccf57000601cc10680b905e205ac0f681bb25be22ea05ccf570172000c0808145117207f205dcc5919360c6204fcb47115a2d02035cc39136900be292805d15122c542928b0519f5000e05d80b9025206343ee802f000602ec84a915d192201cc10b913b01ba502c33f868708a604e43c0806b047e2e7c1a7852516ca2a2463f406b81de204c9a38044800702ec094818d01721f7405d80b9042600bc0c680e5000602ec0398129005e063410b81390f0203bc035809f0942034c1a282c10b8a4be2160c2e30472232a069d2070b7e1acc153869110de04da035c129031a04e407787810176000c039806f00d600bc10b84351a1e034c1a283830e1e0462069c2170a4a4d0c32482df01a5000e017818d000603960b78108800702ec1ca836f073611244af915300d608340e1807300de04a4017818d042e02bc09c878101de000c04f84a10b26212c2d284d70b8a184c29084e709060ec43138bb1106a16d440a817d0532123c17b875d0ea61f041e9409f81de18842e282c08007027c8a681190006224448e8862813f14940728c4f09622d9404f88b717623144870835f0b563df221ac525250212c453943af95420982160c621218616fc9a38812817700bc0c680ba813f2ed45fc8b0714b2302404f8c14852b13bc6ac88f10a3a0a52112c5b3240d04a60b3802f031a0422069c217015e25745448e831fda3cdc9d98fa0805f084c7ab818d005e097c069849105c60bbc080818d017204e406e902902520b0415e82b10d02068499040d3805e097c7ab8101031a02e406987dd02720ac434a86870d3216fc68040d3841a3d5c017825f00de01ac11282e3054e255c2df85bd22a6034c158846b0e1e04ac1f542258b4a0a2c16882bd119604a400188690e9221549448860805f3d5c1fb802f08a60634248915d07ea0f4410b807302020a2c05c90290d061a1c1128139025233341d78a7925da04b41db8bf3175e15345f5412d983e2ef42a68c26805f085c7ab80730202063405c802f047e4fd416f82cd268604b409c81bb069e33a465b8cf521d904b61fa8917199a0e52017c20d1eae02e41fa8101031a04b417887dd005e240495e846b15e504b61068f5701720fd41fb821700e60404031818d20da0ac421a84f90c22186423a82e31a0232c4177812d072a4e9c2ec447587ea30bc23a48bb869e23ea23ad06d08ea2d045a183c1165911d640b8ad1270e0d3c23a8b02886b0fd41e883f702020a2c0c68d1d027210d445d866505c6089409448bb87ea347484393f1026d22e61cd870e912b005c47f4829a2be0824629933c8bd7185c538410da50249a42f590bc817702ec086409f813e0ff21a6c34d06c20d246ee44bb9c6a373c1298de4844b000c414885510c21534434412d831a02e446580cf02720fac09684bb0449204e0b387fe825304b409445ab8b5630142818c508b574ad440985030b55204e6088c61083631c22d5c505182511f67ac8ef7048e3f3a1f2c4871b010cae0b680d7014907ae227845115c103de0f583e501ee1ad40988c4105fe0ac41788c2f07ee21bc978844907ea15ac145833b041e0b444ab8a41120a145c2bd81a31172234429483eb017a0cac2d58363193e0c24698819d125a339c255847d1f22135403c88948b57327c961892d016611f2195cc9f13fe359440b41eb8a3649c207bc0f707ca08541588d89065617bc9d58c6701e60bc48b08131041e32e4520889f059e1204205836d12f601c408189350051068e2dd8c3281ef0f9410a82b105e245842b5828b067604c410781eb0a22145c2be857b11a2037c294881300da01c42dd80f70d1209dc61485ab174e0b8c09a900b034624ac184892d19ce11f426a923a8347) (ReplayFast.packedGroup 6 0x1c043a987ab003a05048ab842b21a2030c2b642f38a0e1b7a178c16b0ca10bbe1758cd883db17146408f328377200c0dd8cdb0376200c68692d91b520bbc3708d5e8377324c01c800305e606ec2b58355115a0d543c481ec85df0bbc1788ca6915f0e545f448ad99de344c417c5310a85200e0f682f1122222b4417800305e615ac45788b3197e33044018d44916707b466f8d711007073440148ad9222000c179856b115a22be6778cbf1a2522b648888ad115e14c42a1834f037522be66092d91aa122b66d692d919bd049e0b48127026d2246241862290d31ae48b848639dc604ec74444938926088242cc419276d21160018cd69087334c55f483594762a5a40ac17d24ad1246001849122c221b2397c10320511b8e17586e320fd09e613c88bc84e309c439741558e561cfc0aa466b85e217bc19a416b8cd605aa238d04b108611c491b479f84b2346a15bc079056d1b6612e92a08bdb133482a44d189a217b200dc01b0db11c3e348870e8deb015c37a468f8d1e24da37dc18500061e7a372d1231749150e26685428db30034522412f89d604ba330d3811ca117ee2fd86528bb705fc2ed8b92897f2cd45978815077a12fa2e6c94b08322a3c56f8149153d159620c817e89ef31bc30144db965629f224ac38d1a760e1a1cbcbf308962faa197c1870db10cb62e085190c41088622483970f5905b60b686a90d562ed20b6cc130d622ee2050cbb5078e2eda04fc565204205b4471809f0aca028481082af204e002c10c409f8aca40840b68161021208842b2902102da05841d5832d065e13ac27b80a11a6a12bc251809f072a14fc66b4341869e216204fc475072a335c10a8b73013e10542e6409f872a0a2c04f823f210a0e541a0885917310d061a783511735027e145865b11d208ec167809f210a0d3c3ec83c31251027e04f8c9e8443159481081610142409c110426b8cfe1ffa110c49504d5072e4cb8cec806b00d406dc30f0eda1bec66e800901b500b61508260800b22447529381005a3bec42280051ba500b64488ea5270200b40ed8edd0396076617f80f0839722440e58efd099a392c18787630f5e20d20e5c03f1d4900160ec80051db900ce8c69050805b3b0c77e8531005a374c019856b0cc100b60e5802d1dc9072e0e583ef1d49072e4228efb1d4a074465c8eb2805b211477d8ea5068232f43b687670dda1c8c43188451df60d047528cbd0eca15ac264831b1de500160e58efd108a374c7528e4b1d86133c01680b321464b7400286e483973b0c77e81f9108a374c8628e4a805b21148638dd2800b1ebc1598079108a374c0168531039e136c759823f09da072c01880050442164218dc4dd0ee21b2c3bd831b0a1210641e448459d4a135477e8e4b108a3acc2dd81f91d86415c39387af0dd61dac3da87c11a0e32f2422c891035e000c422836310d23bf426a803f061e4e043b381cd0e463b7462988ad0ad6414476148ada5a20862448c34f1de521a693988459dca0cf426a803f061e1d8c3b687670ede1bb43918efd108a3acc18f88639dfa13547258ec310ab41441df87c0908b00fc26a830f0ec61ebc2dd81f91d86415c725483583f2415c7614829908a0ee41e18b488ee705a40b081468667457c6298333105111062288c2286571ae430f40f180060862053c549055a03c40c38d0b059e185417080a706564204220888b0ee511062a4843380061102195c00305e6000c098807100da11a40c386d90a920ab417082cf1a1634ac15780f102420cac441820704310cae001813107da116c667832b2152497a053cd2b035e07b48cd807121b60a34090921b109a42a41f380a68243061c001813100e201b4080884e814f000c098816d22ee029c051812108651bbe377848e8a93061c084810b01e23224685816d05ae241c43140f1800604c40c380f10c2e042c6858613106a146416b8219023a211a078c8552102042c2a482af0006086462983d701e2166242ac835030e342c8898855119e0b5c431c00310c3082410c4855800604c4038806d08d2061c08082f3027120d60018887055e20d40558218906b000c894900b10011486038852090272cdc72b47c1806e48da3dcc53120b641423a4c5731e6d010e0e484af18690016002804303e607e40e3434b8d121a04148834a8e1f1a0413b88408dbf1aac14f92be8dbb000c4bb46d380060f1c4bb469987862eba343d0c319122b0a1a9c59d141e0a7c504409993e227a420c89ec806300c43438fd28123000c1b187508063024476880311ef23cb41a98e110b260fe43e884d50e6e39e43b687690e321e3404c8fbd1f963f541a78423220e17cc336c23f0f6d0d4e0188f791e5a0d4c36e40919da202447ea8fc51e5a133c2b5803b067a0c443b387230d3102467e2833d000602447ea4099839a0262048cf2d1da200ec26a83110ec61ebc0188f79270207347de82ff1cf219b410c4031812238440188e78812302443438fd3041e3f5479691130da20cec65e87630f5e19b473c46d1a1be1492343c6871fa91a5681f90568d0f3cb4768803b1f3214c488840919e5a1a1c7e984c90342000c8958fc50d2a38448ba93a52436128c25684f511ca22cc1528ed11faa086401d856b1f3239e403c90510f6a1ee43d786eb0a7e07d404882b3244d1a667ea90511f311a5626492148d0f)) (q (ReplayFast.packedGroup 6 0x278414989c688e30e540704401a68e217a189c76b0e6d019676d85890aa63a6430485731db215ac5ab851f1d563adc74c8cbd0ece1c8c3b1876f047e066430485731db2000c09885750ade13342b58ccb0a6211c42a385a509ae19249cb91171da61834309909b063e41241898ed71daa0efc2c086290bae1ca420085390f4a163c03286e704361b444de451f9d322d5c01f80030262153c27685bb03f23adc37084711daa147c30984548c133adc74c803f1db614c42a985428b1313fc6e44553869e3b5a2a7c205274913fe031810a88e3001474c803f0496086c39b876d0ece1bb439185470c9e11c471f44fd92d62d12272c589007e1b3a22ac60d0a7223da0ebc6ff0e0d03863698a610f7e182453286771492448c3ac8743145a153c2e98455042e25dc27281830dbe03840eb91fb14860ef452f855d09f2362c9ae853f14d60c843278a3905423f9a070c4550a9e139451686d314c2174c10b89770cee29243048a650f7e0ef452f855d1b16060c36f84ff09fa13e4891875f26ba0b94354883b0a7e083c5358a350642193c2d3864d012a45b43d385531de203843784677842a1152304d16108a9139622a86d314c2153c20c8a4488ab1b4c530854f14ce115420d841914a629946488a6b212a2924a05844908a613943158a6288ab153c2f98a2d150e299c3df86d314c2174c30487db0ebe1154524867712ee0f1c84a8a648cef299c3df854f0da629842e985f3145a2a1c30487db0ebe19dc22ac7bf08aa1b723dfc7e90f7e290a3f4c54f052e28b23dfc7bf09c629223dfca790a9d1b4e49b8a53000625dc36983c314891b4e49b8a728cef084c524454f8a9e19dc3698a668cef19dc52f821712ee153c53485790786294a33bc21712ee0ef42a7ca6901ba2992272c00312ee29c40018977030224dc53085d305ca1a9c0c88a7927061d543ab87090f5615442a78a3514be434451c918312a10bc635084e50faa0bc430187e90cee4dea272c6a10f7e1f9c2724a7394a6299c00183c512ed24de49b8a7294f30a7c5164a7394e60d9a49bc00312ee04c4038893714be46cc191869101f2345a539c00312ee0c8c49b8a5e94e30f1c5324937873a02bc49b83bd148b4584532426582ba099251dd3b51fdd217e7b781d11f71162e0ea8f0c89c7063c079858a837b138c0de4811842e04c4408461d8c3a217c2f28926946f0d5c1aa8e32921705dc259890a94331afc229846312091a16236846510d9110634284411432113450f49ed87860e5a472c977175a27ea414c24d11c912fe41484be93d341042a3421f97a64ce45eb41d38522071a0dcc217026206e2000c1f90002074a032c065043d0bbe03282ee8dc7019437144f780ca13da300c0650c012756032931a932f019490c497b80ca46c2383c0650e0d056e032815a8db7019436d47a780ca1e9a3d2c0650f491c36032870c8e130194384496b8cc619740bb48e1a2262382427c0f3109d23de26b859b01bd12ae25586810cfe23c2241c4830a4517b680f901d0bd922ae01c90a48faf0f144ea427184e21f5a10fc21f0c52472224cc8ab00060a2c4b5857b05ae0b744ae91550a3623dc6a784991292164a24cc499076120164028c3a915725ec10a897b000604d414582dd268621cc4ae88ab00ee1e1419d8cdc91570a2c0018131277249f437c88f7198622ac19f8355039a3e0a37cc0710df125ee001896b85ae086245dcbab0cc622ea100c50d040a08024b4d1770761252e46390688de7003400b86f2807700ec9364499830e12621a6c35506990cae25085df0655252607a904e85e7060417948638d56345440a472d90c63fda125c24b0e5a00144a2c24700611cb6124872c9283027c9128d6a90e725044394943928607340ed8f8c928325040e681db1ccd250e7ae81d51e15250672c81d51c9924fe01e8ea0926f25dc52f83bf14cd06ee71d8e3903a2391a093c1bb024d09e60dd8278912306ec44848578376215a021c1bb008504860dd81208bff06ec2ff405b8376016a343c1bb0d0d09d60dd8274805f06ec01749358376352a496c1bb1a3117ae0dd85ea925306ec4b540078376001a48ec1bb17e9245e0dd8c8e921706ec54c490183762402066c1bb019905160dd81448a7306ec29c49058376242a47fc1bb128123f60dd8944903306ec40c48d18376234245fc1bb117d22c60dd88b0910706ec44148bd837622f242dc1bb10b5209e0dd8826832f06ec0cb4137837604da047c1bb011d18de0dd86368c5f06ec3174625837618922e1c1bb0b85166e0dd859a892f06ec24b478183761e02241c1bb090512060dd8480819f06ec06740518376014219ac1bb066908060dd8200833f06ec0cf4177837605da09cc1bb0271020635f808091f706ec35a8639090523c68ec83df274520860dd8217026241a419a8c46876b23c41da882091e320841e18d3c91d3000c0e548e5849e00120e5cced039626541e28ae691c7064468548d792ca2de22b1c563153916362c68aca917706ec46b865d175522e60bd817d1167000c4ea484f8376061c4274285802208c4142475b8eb60bf2456c5bf07ed20de5a68d1e806b04ec01a48038aba478463946e1899a49043e1456d899a20da215c62d0d4a10ac1458948885719543f0874712860982061c55d025e35aa00ec44f0c56045c0be875d0eae) (ReplayFast.packedGroup 6 0x2b841e38992885f05ac16c816b2296139c2b584df02620b54805914b145e1f9c57581eb15060e54315836f06f645643c787e1085d139e2b5816b2296137c8058131078e25bc2269153133618ac1ca836f06f645643c787e105aa2614217d0d10e9a084a0b5c16b22a6139a0b5c5b3078e402c2b581310886137c5558a2f0d5e06043f38ae1022e0e5441c8aeb08da0b7c2698c9d04260bec3ac875d0faa1d4c1f883f707a216942de85c7085e05ac5a68d669073224c3c891588fcf115c8cf44e7a0160e54221836f131225bc0be856b09be0de4273899289a711b4269890889cf26244b7899b22b2139c3cb474d8d7a0abc14047318a36228218ece5f1cea0744727421d85c2455440d8bd9043a243c145831d176a0b74593873116d60aa455582cf172a42143f34731a2aa243c16e8b2717c2206c5ec821d119a0a2c8aa81490f6647445ef8bd30e9e505c3a983d1210a4c2a18ed15517c2206c5ec821d121e0a2c0c3800302620b3c16e8b95164e24745ef8d0b16d62aac3d991d117a61d342f180f52416505c18e873120d601c4090940310722f7248ed155059e2e5416e8b27030e1bcc001813102922dac079908100e211a496f8bc2843b08742379155178508768aa821d05c22f8210ed155121e061c0a3821d04be19246559369024644941cc8bc2843b4554487825f164e0a2c0c38d0b059e16fc5b58b9517c218b448e814726d204445ec821d0f661d3c5e9875323822f6456b83d1085e44dc5e1491da2aa0b3c5ca81871a162dac22d83ed17b2505c3d98bd2921f45540c387cb17a619bc22d8bd9021203cc5b582dd164e0b3c5ca87b3051e2aaa466c2cf17291f9e5f0823f0c662f7c461930921a2141c3f387eb0faa1d4c30192112616173c5e983d121790f4e1e98c1a91431ae44989270829f23340a74891a80243e46648b64908f106462a90f310b11bce00181310de51ee60018a8c8f4b1eac3d246f1896a23b429c437d86fa0e5231ed1eb11420cf2267c21702621ae431e857e84f343f43358c4701ed049e0ae812681fb133c828406181fa01820b3c16704f118962f08890813b146c04e44678d5e18920c5c18b08cd19362df864c8357255c0d54285803e0a1200dc0190035173610b86f0868f08fc2e6431b868e0c6a0cec19d0f7121062e1892887b30a7c1ec44c7898e414a372c2f50dc914ce4a185328bff135c2ff415182f60542094c0f3025102ee19d80ba85030cb4423413d827a3352115c22b050109fe420827f057d091612282511d2d1b0e1bc896c8b1728ec36181db0b15242e032890b03b60754749490b9d42073475748d7800a00c4121824a915f32a455947dfa33e279a1cbc003072d1d263a48f38872f0e5c243858d0892335c3ef86390aba46ec83483810262311c47d886c8fbf0e5c22487df07862fcc228936901c120f6912810a8fbf121c22488e526d20e5e243883d072e27b410b87de907b000c45783c3107a27e2457cbeb107b113417080e0872f121c1cb83c121811ba617f8e828d87243c7af44d1800604c431a82c28427084c57484d10d86451456444d189a2084c57488d7192222ba268cac90dd2084e46b8487121633f45788a331592084c55788af09a220f45724213842626641e3821515d9242e8a98ac891af402c56446e9a2ca2ba2268c21713321ba487083c3077a02c455e8ad3004e134456e483d95d2085c4cc83c3077a2af45698a9502d21d2c41e48af915e2bc4519800315da2abc4cc88930eba2b243a988d711622b9246bcce3077e2b4a458c5b322b122be5768ae9078e000c4cc48958c4e194a444c8d712b921b6492853e90ab26fc5c083c7170520ee109821519ad1fa66b289fe8faf09441278ea28c6f2edc1e18bdc8bd70bf489e862488ab1f5c5e241d38cba198c458802f03a50cae2888938813b143c28a8003026202743088481055a11d431b89211066040415787850d720b8c195890b08aa31942f5445580161c42195c39b086e002c0a2409d8a2a20cc00186b901ba221c2878131013a1154457409d80061454419878508ea1ae409893c5013a0cac3858c448fb715ec47b47bf855a3212394c0a500521ca4810455f982a362c5dd455b8abe156c2ae895926691dae2e7890309f2218a39bd16f272a15fa394c0870271099e2dc8267033d1c1e1c3889507111bfe66b8d6b10d91bc62af855d25f91b7e5988b6285731a946cb807a843b18b410e82b88dbb44ac9cf83b0808709cc02143ad875a22241d846d38006279a021c06d0206070c10188570c6a010a367c37b179915b62b689f08d9303cc94640d1831e138c44380d08c6b01b4038880c8adb477c60b44ff8df61e2c526446788ce474a19ecf33067a3f942648f9f1cfe00dc31a8fe6867b0cf42b58fe71cfe00e465f8f9e867b13fc70a86c9272e3f6419e8fe7099a3ccc65e87630eda1d9c3b786ed0e4615b410585bb1ef60c7c73f88551f3d15b627f8e150d924e5c001821903f23f6419e8fe71cfe15b47cf45d181ba279a2d3c5d10c52169c34f870924391a5e3ca893b07124ea464681388cef064490544ab88a612aa327c0f523091936359886e8c4b1aac3528c768c13174c17945d784ea247215fc177057e18922c7c6db0f2d16265f58a53089e2fca2bad12b1bc5147e4c38d530a3d0eae60183aa8aa71a5c002451f9332))) (q (q (ReplayFast.packedGroup 6 0x420485c866709ae2354288800302620a0c410827b0b9e16f48b082630516169427c82f705a21d6419c87d506de17c42ce84b707c9053e10a8617056203cc09b90812172199c26b88d5000604c413c85bd22a6135c10a8617056203cc46a91610a22000c0988a0f096e0e1209bc2150c2e0ac433384d701e62354288800302620a0c410827b188e09e449286b504c60a2c2d2806d020601c41f8823b026e05a464682c3029e0e6c1b7916105c2038445c838507cb03843b582f7100a0f943c88b74870b2c8c5e189670fca2e8a11dc89707ce0e1210cc59d10c6283a106c18102fa25fa0d0c23b03420d2c89582d90006086440185170d6a120485883ab0b19068616f823b05b2129c25281a1041a1b9c158827b040a119640c83f6841b1194106820f040a08ec29286b304f62064246839b19ad119616f823b05b20ac43088205103222b211dc23b0a2e042c8a9804484770b7c16884a709da119410b86f51972083c2bd83b122de435400c823b16721a1487744658a4a1acc23290ef0c3d119616f85250b461acc32f85b3041a11922d9cb6f1ac21212232c46505be149464385a288cb149423290ef2409168e25386b322de435469f801905a208ea1d5d16f02ca005c21b40bb81760eac24ac09d02150eae19d857b092a0eac1fa44958176458419d857b042e04c40cb83ab2802454c08584750f0a1ad4437838d092a197c1fb449587d605dc20486fe87571ad426b819f0cba120a0cfc21702620ca40cf40bb87560fdc22c857b042e04c447f833b07560fdc40c8197017617bc16f87b68177085c19d83f507d6006423a80ba8757454c19d857b042e04c447f9401032e1ad42ff84d711ee23ec27584950af60ceca008217026223dc27584d7075612342c64197895e12d4253819724a5089e11387f90339164607a8d7a8a3b097c4b582e2884f20e49b8842722f113265238a5d22f2295a217c42f115d111e2be87da879715bc32587a686b723dc3099130868703742c643218386015c36e4317a44a42cc45f403b8d7a16ca004c4d5220e00ec38b80090dd6461a162c2c51a063832162c34306b23f020aac2cd0ffd01161628155212a000c0988219008a028c8aa819121623244341820922261f748c1863505c5011602282c502aa000c0988071032223e2022c2c506c6055484a80030432478419d813100c613e4145872f01ba4554038806d19220c5c34e867500520e2c23888b9159e2dfc41281af0642055484a872f0cfe1a0406e80030262445c07180d5088e0112190c23f11720a2c5bf82fb060f29b43ac42c582aa0a1e06e852482ab000c66b8363151a0b140018cd7151a0a1c42a880106c6478418381b100c613e40f3871d0e7e47ec0aa832101ea221c8a04321985a27dc1e38c2a82ab000c66b880106c64784219800319ae01c4546828710aa20041b191e1060e06c403685bb1a8e04c433a85271a46215c052832102aa03e45d443219e0a19b45ab430796222c4c1e3899e850f000c66b807110020d8c8f085bb0e8a19d433891e10b7603cc0018131199243d414384d726e6345a162c80123c2086416284e310a90b1614782d5156105c60b8862e854b154c3f5424b8796084c125835b15de0b1415282ab15262a140a48306858b092c2648ae70796084c162818f08321f2c56d42c584960d6c57784c915ce0c841e58213058a2a142d7851d060f0b1c55142c584961324573835b15de0c84432823f18fa0b14551424b89922b9c1e582130006219c1838419083a2b6c55d80f50496137a183c32106b62bbc55684c9060e2b9a190ca310796084c1ad8aef09922b9c16b8aad05ba2a142d7829b06424a2456d86df15c50f2e2c88aad07960b5c51843cb8992000c26f83cb0b222ab43f38ae306b62bbc3158ae708a21a8c2a987eb0ca616941578591155a000c26481cb09be1af41e588670502233c9e288d88b230f2c1ad8aef0006132426f900b0fce28c457180238046154e3a988b086b713241ad800310ce2b1c26981ca879713243dc435b89920f2c54282d9000613241ad846d15190d6e55684c915ce0b84109835b07ee0fc42d283df14522b6a264c443158d0f2e2e48003185e2a321adcac706b60dbc1c8435b95c628c441c8aef19220b445738aa3089a331c89c43478bbe168a18bc3cb239905c611a85cd1269059689588028193085c098861101910366094921a8087084c1a38a80806f0254371401386b615cc60b4011802600dc0089009000611d44698f61200e3a441a78c5f0aa61db4018871900863e440e68ff101b208fc387868f09021494250831681b3234c64b404391a6401c0089009069e3a4462f876d0e323d842a9803102ca3fc44148c9680233d8401b9007002607441aa81db1f223fc402980750022154c3cf8030806f3d84803834f2701004e7b0833b00963fc401b804b1fe2001400181312012010c0098f90809720a40b840439ec2010c025900880870cec3c44013808600c403780c100260012025c33b1ec200de1b188d31ffa00dc7c8816500de2d5a01bc33b197a1db438c86ed0ec63a4401b804b1f62164469281ad01b20012009c4c90025093e41b8a9084970c8c2da9140840309cc1348200848b092c46b824f04891d366798cba8b670c1431144e7a43609fc094442f842e2b420b5c56b02d6452c26f87e7085e) (ReplayFast.packedGroup 6 0x1632040c08113e502a68b080a90b1a085c342839a815302a40a081650d6a41c40618639002a50040cf846d071a007c477419f8d6a0a5c838419787f60b020b2c0a9028218ec17a816505be0ac41078a4082cb1a242ae88190d6a41c400a9401042e221c085871107361e1438241418d6a41c400a855d05ea05dc0a085ef05be0ac4475823a82831ad4838856b123615740cb801501860504a00915312d221bc9de8c9a8283085c3c28475106102a635a856b123602a42ae9071033e23fc287870b107a08ea054c0dd0ad6246c2c684ef0a2a143c19488270b1a1a442704081842e020435c80dd17e62ffc838801501522a541bc800b0e16030a054cc0f01021ae410b80dd17fe41c427c8c15157e050452e820f161a05943a28b7b0f321f343ae80b30e0231e2040c18105ea041417d875d0f422fcc0eb8c1b030207f40408c07042e30545ff8859152a0de422480a9018635ac8de8b7283fb085c0408bff152a05a422b864e83af2fcc0c082f5020a0bec3ae87531836303c0748c1503ae157c37b900b14ba0e541b78b5b07a242f41fa85a50ed5075e07484bd0283402c5f940e988862fca073c93305ee06044f840c7830614e48aa8bb4815f063c3e54095812a0e6c001843719ad0256001843719ae10dc60889ef0306096c60c8449015e302c2378a5b012a2edc0fe8839011645e415c852f09960ef482a901d06e9025621b825b183227bc2378a5b015e302c08b8c1103061a8c224820b1612039c175809501d245649b8808303ae0dc417684cb0b0e031c1ff90550cb20f6a074c1830f2e1c0c0a040e784b630644f7846f14b602c421b8c11015e302c08b818316120bac07386db0f2e22c2073c46f14b627bc045808d01d224642718b7701ce1b1c3b1830c81d303a42718b7684b7096c23684371a82304221bc44317dd02be5f7844304b602bc608425b800627ba057c0af04b6350216dc4371b7d0b261f78f36852f00541fb42118936150a0b8c9e92169010e16e8043097205c4234805d04220b6c16480d9052e12644a744698a4611a20b8c1870b46017435c82cf02e1168e36082c902e112e60c3919888d319bc02182dd08d20854237895c88d311bc2534043852e12e429182dd030e0b3c25c821702621be400f806d00e211a444387dd046a01dc19e82e1065e11244a4833b042a04d48b08c9f0086241c12280152686337443944b9830e45842538265110e12e2291c51b196909be1378c3c852f061c291409181220a5c14f8b688b3730dc88d456d8a0e209222ec6b508b9155604e9401042e1e144b044e188da208225cc78106820cf2253c09d22c21ae419bd0710b1908ae8b08472839715549e78d330eaa13844cb41a9842e04c443641298a3621a2006cb6501e60a2c8718003020a003405089d2823703cc8714105995e08fc2b5891b042e2d94145800d17720414448811b22c22ed41da822b02ca467499c82df05ba129c5dd411ba2c2128c10b83b523c220f408accb92339041610b800d17722d9465792c70ad6246c14589030fe2041465181c1076a409c5d7837b25d6037a082c903121a2e4c10b89d301e60a2c57e82df012a2eec316869f023604145238539022a25ec3cd87e10b462ebc2218bb48237240c3f8912b042e03cc0d4857f0d7e08ec1da400d96ca0a2c2cd80030396046c8ed855d025200349e3810a8253000c8ed855d025208ec8af833709e61fc208dc59b0006072c5b28caf05160a7c404842f023604a68ce8cb91b11046e08d84b90215046e1158a9b0aba47841d881690fde04a416f92df04362afc08d8a2a845703cc48692f70456240c8af8802839715b414f81ca8b4711442fd817e8b37166c14f84431565166e2218bf08a7305ec0c08a468a47470c0844521936e26c422589ae8a272b545754505903e2ffa280c261048a29f2277c56b06e649c448d892e89d325d44e989f3107227aa25bc0030ba10c8606e8844863b478419041bb8376091c18e44b3830e216c48b44a791b6176c5234447872e4382153c64d07d60a9a21bce5b03ba3a3a1f2d10b1ec10e7e280850504250e1606a87fb20da213413a43398af615f415f40c98d7203248384293877629fc26f41b7836e3ce2141c24d04823b3a12dc4570fbd08866f08e2d1bfa36ea048cb8905262f3a00ac015020e135c11084eb0a46042c2758091013a1482110c015044108ee44383b08443000c08384d7043220cc3c2888707620884291852509d2458424084370b190886001809d0ba10866083810a8093000c4d54015820e042c024851b008a18343098513000604c400a81b98a720e52024c107021601c41b1806d110e0cec26b81b90a22458484f8049042a041c00185a509f208ec0c38221233a47346bf85cf07da0e6c5bc821901c1088610a823b030e135c0d58003020e221c2bd8209026215f447b859b0216135c09486f111da237419a84b3224208fc1ca8221111211cc277423b8af6000c098857d11ee041c13288870f021f7447c86f1011106e608388870006135c878931910c20b6416a9116820f041c45d414f99d20e7a083c25f020d04de2f8925b24ad041e10a80030262185c26b82b1020e165c12d827703720cd423f85ff26a9041e10a8617056203cc001813109ae235428881071956111a083c6670736053c10a8617056203cc09b810702f2)) (q (ReplayFast.packedGroup 6 0x117a061c33b00164554422833b00164554237839b108902b68aa88e900170b74056800b042a1b32056c12308b6002c16e882b059e048c0a18857015a02ac52082e10f0a11d44a0846f104632ac21840ad830e048c0a180510f0a215c10780ac8017048c0a181870186215c24b820f00161e22061c12322aa030c35c800b0aba41c41d890b909650e9623781228743427c25f8855076a1cfc4918504824b191c2404123830e051c0919369074a455409286b9066e41c41b98d690729049616e8215056204941078a410d9a11d49b483a0874b45540c381470ee64da409183a528020e6c2c6838d0e210e9604e90b8824b061c09281468707215425f85af0a090c761d283c106390e063c586fb0a1e13fa13fc30304fd0d161e283c108d909fe102827e83830704078432f92a21b4a18ec3c30a290286050865e856b2dbc18e423796c2227451e8c7d163904c62b38130845f148c2a44163a3c2137a08cc40d1541035e31b86128117083c3028215110e042c132885b06c635fc8e6868902ca022c5c3840c811709843ff401b8116006c1b6408b8036218c085401b80360d8c84f8863110d006e038821522c215e42ae801b120615fc8d9869d06ca32e404581870086402c08080f70e5216949a180bd051604d419d82dd065e038c2248c9f0436058c12b873d0e761e843ac82f9116608744b381830915022e1b28cb9064a240c2ae853f00e208542bc839d0676035c1178265110e1fc43888237174e0e041c181190102349c05e84c501be4bac02e808a846f221c38891b3042a45842bc856b068a11cc3d6801f224a22242948e81198a3faa117c0d7120646cc2ae853f00e2458400d8103045e05a4433422f8aba01c400d810302021ca407b80d706ca32e4463857f0a7e45842bc8857074e30041f880d5082a196a06bc36510da157400d8071100a03bc00f88c706ca32e448191b30a7e08542bc839d0676221413282b5045e017444684c5017a0e6c1f680d7011708dc159891100ca4d0c2b5859b02c61d8c3b287af0ef60f3404585330cc332fc0fac8751e21022e330938101163ce40fa8f10911b2a843ff422f84ca08bc975824e910b215c07b86350a3921b61d3839490cf04ac23988fc90cb3be40e88eb090c7005407b48618b9e12022b1c20501e1143e0c0850e826304c42b1408182623552001c0030101039e00180e690b3000c46f426f800609ba290c0030a4113a600184e88a0b000c282420d80060832076c13101d90a4e001829280b3000c02c403b826200ea22ac00308a90d6e098835a89a704c42694279826209e20b5c00302d51bfe00186fe90ab000c8ed432b82620caa3f4c0030fd11b3e09886ce875b04c41d6472982621ca2133c13104cd13fe00184fe90a3000c97e4635826218d2220c003088112fe00184be909f04c4427424f8262093a1dac00307690d4e0018352901b04c440647d980061f62197c131065d0266001809880b7000c02d45618262158223ac00308e90d860988360886b000c21a48418006358a41ec003108120de00188e48777000c1dd428182620a02419c131111920c60018d56904f000c4b848218006269a40fc00316fd0e9600183a4883f04c420f48098262345a402c1311189200e0018a54814b04c4052480180062ac239ac0030e691fe600188508fef04c45a6451f8006147a3f6c13111451f9600188088fc3000c587459d800616723efc00314111f760018ace8fb7000c65247cd800625523e5c00310011ede00189fc8bcf000c2f347a7826223fa3c2c0030f091e7e0018a0e81f704c407d479982621fda31fc1310c7d1e5e098889889bf000c26f447b826211ea373c1310dcd1e2e001878a8a17000c285412b826204aa216c13108590c160988304892f000c24b426d826209b23a8c0030ea11e4600193c68e7304c439c478980064cca39fc003140d149e00185268e5f000c505471d8006478a0b9c13102e504660988118815b000c05647178006268a385c003136d1c0e00189a48df3000c4d046f7800626b2371c003136100a609880288dbf000c4c846dd8006260a36dc00313191b1e001896e8d83000c4c446b3800626e2351c00313a11a7e00189ca81bf04c406f468f80062672342c003133d1a0e001898e8d03000c506467f8006280a338c003140919b60018a1c8cbf000c4e94659800627ca327c0031315192e00189bc8c77000c4f2462f8006284230bc0031435184e00189de8c1b000c4fa45ff800626fa2fdc00313f517c600189fe8bb7000c4d945d1800626522e6c0031385172600189f68b7b000c4e045bb800627c22dac003135116ce001899a8b47000c4e44587800628922afc003137514e600189728a2b000c4bf450f800625f2277c003138d132e0018a20898f000c4e244b98006288a24cc00313b111b600189dc88d3000c4f04437800625e21fdc00313990f6e0018a1e86eb000c4f1437180062802194c00314290c3600189ae85eb000c4c942ed8006284a175c003139d0b160018a168583000c4ed429b800627e214bc89b048e0b12098c0030261047e618811f17410a0e71d81cf1c71026e04d928a84b7097c655421796ae3c420d0c7ed002a06820dbc885050606da0fec6b91709075e8f68444833f30545da82b9181100fe01f84c682cb0054481414185320a6c10940c388de) (ReplayFast.packedGroup 6 0x85400580b101921e9c15682e2816300cc00d916124a6002c027855d2802041c8bb83b1174e0fdc1fa84730d1a102440c404792660be43528a748067011c01982ad0542083c16f82cd05ba08541459161070209c407082f70eb21d543ab87430e561d1c3d582710ad61f7c3f088590b3a24540d89309184218346138b9d26fa1144316917f0396089c32a4047a2c208540858043070203ec0238033099e0d4c05840fb8b1a1afc023890314321232023c03300f6042c28d833b09f208fc03191610fbe167410a82df2612070c3cf830705f100ce019804700f7013c085404780f6240c023803322c208541c080b127d6096a058d161042a1e7c10787e10fbe0cec26b83650d560bdc3ae877900720dbc2b5831519720e8c43985330c1a02c441781ff0a8501ee19d8047006613e428b851b0a221e5412d807b00c645843ef859d041e00e407087e10af600542be8481042a234c2e7827111720c3c3558933026e1d8c4128759033606d40d8871f10b207a407d8b570a5216a203dc0330215011e0198043021500ce1078047105603cc019908d030e04e4042881b071100ce10a8047105603cc03d828b028e0e1c1c493a9127612b425284b5003e021434b885702f206442c6816507d61c1c11884730cce20642e7827706d616743cf87df09f24cfc09b892b0ad60c24961806f0b6200cc45a8282846316341b5810707e5059610a8047105603cc0a38387095a129434b819112760e240428857003e01ec66787d10bde3624335835f18960ce42ba87de828f011c10a807b028e0b4422c863920d235240b280e2828f0854023882b01e601ec17188cb057a08c413b8339028e163435f8191066a2e120a3c28b06de45841c0859d0f3e1f8492b875d0ef2052c8d68146829712fc04041478fbe16741b5880f062a0e8c1e687e8808f0854023814702960b8c322834301ee2044441414b8c9a051e10a804705521ae41c3814b0712241425a801f12a6178c15382e2808f0b84846800b030e051c023861b10360e1c9d485d707e90cd6042813880f70854107895b0696057c03d827311960d6c25683350dea0b8c0a2936886b7083c4ad807b04e6232c10a855b0716003c00b808522de213c29f82e284b708548b08352838702741a9407b838a22040e1407581ee013e027807522c2223c2c6404f809e01ec03a888722c216343c287050e21013e03d866f009e01d44438265094e45840158529095a48943c0818f03fa2de4335840a83fb15ac03292511e72027e96c8ff080f745842c6855d094e169403d84eb28020d6a03dc07522c20854138866f070210bc253804f005615ac9a1890319722224485853310e6103c01a92510a8a2fc4296843a80eb19bc3c2847522c216342ae807b013e07f41d388570862041c29f825b071a10e403a44318862102c1fa870508120cd20fec78500f6027c21e87850cde45842c6807b013e157410a828b0a7e240c258891f239a0d0204fc09d03f901ee8b0858d0aba01ec04e837280f71a648b0858d0aba027c81393cb0d5211fc03d856717e101ee10a82710516448c3ab87ab1b1619bc0709161083a02a4205865b0b4a01ec3b58b6317d511fe8b0858d013e15749e59027085e0854138866f01c20e04080828b00c630ec5f68b110a0e1aac41281b117020a842f7903714820f4423f8c3d23ca15348a38c308d534584217821504e219bc1c0828b00c60e5c61d8bed1622141c355882503622e04235903712ae0d7a34cd1610dfd10f6a0081070e0901d621e83f0809f01d4027875122c2427c2c6466f8016010a32fccb90fe1196e5dd8c150d62000a0b6c16d00062eea02fc8f300bd190e8b0801b0fbd110625e80670881075e454848a825711cc07b812b03ad10b62df842c8c6f0874526410f821e397a019c0332145186e1f680f68baf220c6554579832219dc9e44567878617c21b0c3610c8623622a4c59f0471143e154906c84233ce401c821110a514160fc820b254607c2279d0511e2100e601c891289af458448193eb00361672189d05706261c9a259cbf116e22f9c55988150eaa1cac10789151605115662980f0862f0c5c27584f30c4509c625980cb08aa2efc2828bc70ba612cc8b08bc51166143c26b8b6716f225440758aff1302154413844d78966135c5e48bc10c56455469b8aa922c22f142828bc70a0611545df85d3032203cc87191830516125c3e989468a1f12cc8b0881e8a0b037425944ff90220dca26bcc910965115625984d7175e458422a44d7896622cc8b0853716fa2f12259c8b317861a6445984b3178512fe04288568967229c00d8830885b4f9c216861a892f122c5948703078e2c9c2218b228917458459387f909162c82249c66f0ee60484513448b8e060ef41e38b2500362ca2237c539149a0f0c1de83c7148e292c00d8a4e881b1aa442340c98aba0322063c181018d02be15780ae82cf1294206415f82be059a22fc21525a1116e0088e3688671124249441584b2175a206c4b50d9d099e26b8266879b356c610412385ba0f34091810705621034036807106c6213c07b867501e201148f080a308bd10361e6907905610f3609181870552146c21986f311c20f341eb8c530b310f36083900b01ee0112091c00b020e061c29282a908661284470812321020f5c077896282472a94022878518a6)))) (q (q (q (ReplayFast.packedGroup 6 0x1e4429f802b05c605b41cd8395046609d42248457074e36240cb884b0b4a067c03a84c902ae03149c84075a68615ac02d86cb00ea137418d879d0a1101d62b5882f1e2607447b3405ba6861d9418840438086228202cccbb19e21d32027c4e10065010e2bd8043092a041c1fa40438d72170c136809d0066042c30881b88007306c5dd86ab000500ce0218075009e45dc01986bf0e221632021c07500f60cdc021805904be01ec03a804f01ee016c6f980b90016038410a8271201a0a84156823f012e0a2c019856b282a15e42598189069206b465987150e26127c29787a90e460c64865813e80b7010c03a8059009e42e48bb82a100660ecc2c680890322083c02d407580ea01ec1b640758086016412f807480b3083c097804f003601b403880430206032410a803300b21ad42df81d312ae199c32e882b01c60fc4419846b0d2220f202cc043042a09c4145812f009e45840a3838105ee1d54395875d0e021d6439d80e1041e244400d806d00e203dc09480c90b4a01ec01982e3023e1f8431a88c706ca215c3ff812b088a016410d83f101f601dc12b825507a2044c3b08199025a1d8c0d9911e828f010c10a820f025e013c8b0801b04e203dc064807b02420b84167809310a24a840a382a9118e010c14588830a961f8442c81b11a661ff42fd4147803601ec021882b168a11ac92f412f841e01ec1b680f700f6057c15d812f0252051a0afc12900860854138809700f60a2c01981af0696057c895841306d218ec5818d330aae2f9ca0a83b305520d020a3c0b30c7504be80680f702520854019856b025e377c6f3852f0a8504be806807b268632f43b38723027e07443b686ed0ec61dd43d7827100f6010c1458033028e0b6c71291f511720bdc3aa872b1c0204bc3e14147806615ac41790551bf504fe03d80330ad638cc82a8e22825301ec04b80330ad60cec027834d08ee28dc1ab81291c4617b41ce85790b1904a61aa809681ef025c321834f156503268b080f70086085403d828b006649c40949027019104a603d836d0b19047e6ae85b481ef013c07b8042812f45840218097055204a45c0821504e2047c562807b00860a2c1b988690a962c440d88d328253010c04b821504e201ec1458d8b09fe0e5a08fc043012e0aa410a827105161b6c3ec85fb0bfe448c1cb8755003604a4395860d122a1a1204bc043042a0a2c0bc9161012e1f642248493008608541459161012e1f64224807b035220da04bc043051608541388179003645842ce811f012e03d40c092570eae1eac3ac87d500f6240c46390bd07a204fc13781470926112498082dd1681051e07091e50a9a23c4618413f80860a2c10a827102f2006c8b0859d023e025c03d818124ae1d5439586b522e209e40b0411f80860a2c10a827102f2006c8b0859d00f6362c2248903012e42f424981a906bd025e0bc91610036025c9478c2a812f010c10a827103020a2c92b817922c2006c09f935d0b4a063413786b5023e03840a382d110de025a0a3d161028d047e0bc9161003604fc021821504e20a2c019846105a6059404bc7550e8e1d740c082e5184230c45d0811f012e47c40ad8b4101d60a845c0418d8086085413881810516495c0bc916126be0634070849308920b74198418d8eaa1cac8b08043042a09c414592f316820a84107816082f30854138807b009e111c0ca94150922013c021828b00f60854138800b01c2111c0c688b90cf60bec3ac87d5032a19dc0bc86db0be21724283930282f3013c03d821504e2111c0ca941502f106562fd8ac518762fb428380671c55063603d86b520e232442c64179842a09c4027858d0cee05e41dc8ac10c1230720bcc3b9184904fe10a8271027e1ac4355867b192230ea09fd161041e010c10a827105ca0a2c2b5813f0016006c0b285fb158a30ec5888c21030221c42ab87550e5605840c6911f054206d45a082e104de16bc0ca85a70c0e130c0ce41659b1611242494161842a09c42fd8ac518762c445c085d527f20bcc610801b17d9051e021821504e201ec1458d8b25e6111c224801b129609ba09fc043042a09c4145838105f61d54395807b006615ac7778ef11dd2391426190550a5e3a7c75e87b50b2a074409f8775025f447c6f840fb85a2451c3c1407ba2c201ec2bd803301f61bfc2c6812f0e22058490540fb90c6010a03dc043020e01d2021c21501f6240c085916100860e04019847104e201ec00d833b0a4601c403683530b3a495c61b87590eba1e1c3a1875306ca0c5419e830b0ec61da43ba877f0f1a051c88087e9269a356c3f8853f184230ac42c8b8d187a025c07591bf004e0f742034147920609c400d833b07f242f40768b6308420f4403b8489028e0ef414d854d26160dc416883fa828f307c08b863081f701ec00d810b22c2070c138851b0b3a1aac021838124ae1d643ea84f924e61f7c03188250e3e07a426a833b197a1d8c3b787670e4603ec19e87e91ab630ac2e986030eda1c643de806481f7145c19d856b07f2022c20f90490c9214a42a08fdc8163322c1098d89083a2e2a019c033003601ec019855d01620dcc07d41398aba32e413983b1026f05a43ff40fb816200cc1458215041e006c02780c998b2006ca0a842f0aba14fc481804f17da0e5c5cc834112d22d8c1eb822b0ae902c6019855d0036) (ReplayFast.packedGroup 6 0x22e0018c6c810f000c638408580062e4203dc00311e901d60018bd480bb000c61f405b80062d0a02bc00317c901560018c56809f000c194404380062d52019c0031089007e00188008037000c3db400f82e614f406f400b8006092c36f83c715b1000e0199153042a00cc8b2800b0066000c1ca804312061cc44af836d00e201b41b2800f003e021c0a5801b0cbe015a00dc00300860cec2b58065067a30dc2cd87690ece1e34391801b00aa0fe4211805b0c79006e0218003006630dc032836500361cc41cd890306760fb485e864124be1fc42578b45059a08fc11e90ed223203047da400b8066000c1ca895f0016010c1b6807100da0d94007801f06fe013c02a405ba0a221fa02ac0430066000c00d8b1f24bd013e00190fd0e72010c26c400f8006010c481801b01da3172005c03300860e6c48183ed217a000c00d80330086002c1b6836507360fb4320839512be1cc410980550b4a1124481925f18ba2c5c2858b45001e007c4b285130dfa0b3402d8d590dde013a02dc003003610641de8acc80171694019800307360e5402189030016006c398895f07da0db41b280550c82016c92f8c5d168a021c042885712ca0cf4166829480b7010c48190bc80af000c00d8f890a3e0ef40484043808600540198003072a454c045851b041e068c55090f50afa15ec37888d10655010e43180028017402c0194003841e010c02d800b000600cc3028015075d010e02d80150086494c005800300ae11d497c405b80b6002c001823f0ad60854488805d19d23cdc79c8351105e3c4202ec04322c204146ac83c30a3d016e02e800b000608fc019833d00ea4b1c085847500b60d3c032845716ae30dc88c83eb1e61017603a805d00860854258810480eb03fc2f784130016045202ec00b22be01ea02bc10b001700cc1d2803312be002c001823f19d2000c12c891100ae234c11f856b19ce20bc787910d1d29002e00182df000600cc1cd839500ae0fd402e860b0016083c2588c590f0a1d441668d0510ae0e9c21a400b80865004001800b047e0b34323848102de053a02ec0030066015c1fa83950016010c1668ccd00ba500492988ed02490176019839518b212c442b83a72501015e12f8002809f2aac5808bdf17c22f645b58bcb261218ac2ea867c80170a84001c003008600cc005882b04f6013c240820f0755013e107800b042a458401983a50702000c021882b04e60a2c0d7912b118e013c34e86b505c604e43ff88cb076a1f9442a8169074212f4220856c809f231c0058215000644ac01983a5008620ac139828b22c21cdc838857f0522015c2ac804f05c61ffc465815d19a210cc1d0404f8086002c463882b000609ec027402b90521f5c7b0400b8006010c019810b08ea014c10781c717ee036425184af0356212a001c00b0216002c021916108ea000c03a925300ba00ac00a92b5069e467411c850080bb000c10a800b00864584019805d020a327425480b107360f0c22490e10d8101d60218215001601d402e807b92061fc203ac003001615ac19e82c907de0d54108405b873600ca001c003042a010c8b0802b03ae22a4641829d00e900ae005833c8007085423a800b008600cc02d80390056494c00a8395069e234c187807b0ec615741bc823b0efe12a42c9806503fa454c11c83f9093e000c12292e90f76125c2a68b3280f71554019405b842a002c021916103ae22a4641829d00ba2f7c8ce8417043d00ae299856b00721982005c215001600cc015805b0af620641cd405b8d6a002c01980431056500434491350f2d00ae021882b00b645840058123070203cca0084f9051600cc2b582e302da00ac44f839507360e742ae836f06f2112403d85cf0bde09dc3cb819702aa1304088816907623384806830f0eca1dec1e4809701ce1d643ae87d50ea6251c8ab8c0c812f23045d9840d177101ee021882b0016048c07982e3113e120202dc00b008620ac09180f3006602ec171889f00560e541cd836f06f211242ae80bb05c645841c0810709f2010c415828b0afa1204241892d0b9e17bc0aa811102d20ec4670805b136a122c40e933e80b70e0427c805b08de01d4984807b11862f845ec8031258a091c41f407b87864c741ba407597be0f0c234405b85ee1d643ae87d50ea6016c03a915718d20f0c162407598ea0f0c2c3405ba67e251c20e841b18c500ae021882b22c203cc005812305c6227c1c084f905160ed442a83830d560bec3ac87d510c2180a005c00b00f6016c10a802b051600cc1cd844922ee01d203dc05b008620ac019839b268603cc4818289042a00ac14591610ad6255c1f682e308220acc45b8df30576077c43e4075a2c2010c01984d900f61f9455380750aba0ec405492b506c20b8a03dd00d0ad637cc417887c80eb2ae46c58aa680b73164015c10108ea19bc3c28043105600cc481820f051201ec21a8395074e12c48b080330f0a083c021882b0cde11d40808903051201ec21a855d0a7e0e541d38d89042a0a2c45b80330f0a083c021882b0cde11d40808903051201ec21a8395074e0294015839d0ad601d404b805b0ee2027418f882f1f4d02762b5882f1ed5025e7ae8ff90a763e3203dc215020600cc20a827510ae165c171845d026501d608080431056240c144821522c219bc1c0810308ea0a2c019839d0aba)) (q (ReplayFast.packedGroup 6 0x1d2c404409fa1be17941428233015604f412780710a320db2034c01b0181008e01f810a8037006c0118395003d008e03489b500461af400d8049033a007c1bd82af0501008e00d801f2016006c04f83c7003e067402487e716a601a44da84d316ba008c24b409f80d226d404f8069136a02f400f804909a61f9c385830d017e1af424b900b0047008c0d440bf8092007c05e8069136a032c14580be81970cb44438281096a093a05fc069136a02f400f80490b221bdc269870b0fce0c3431586e30d5a0abc15484970df20b940c282fb0bba1d743aa900b0ea61c240d4856f084d02f603489b5033a027e6d285b480d301a400dc443003616d2034c01f033a012404f801b003e01243f3830d0dc601a4226900b035101a600f806907220dbc00d85f3108201243f3830d0dc602f43cd878f20721c5c16590e1092d02f61c982e1035101a600d801f00921f9c186870b0c56148437b85d30be6210437186a7201643840d484970aa60bbc105868e803701a400f80490fce01a4024819d003e006c04fc3231b2600de07c808106cd006e00d83c700d2007c80581a9072a2d4c1b7883922a62d7200dc069003e402c0348497078e2d3c5a981a902f6045c00d84e31636082c075803715e901a62218069212a125a034d155077e0f146488b47165a2cec070853711262cf43ae870100d2502c224845302a2009c59f4069878a2cb406e89b519222d1c8aa80e1077e2cec29b8b3d11261d643ea875d0ea6174c3aa818105ca01a421380cb167d01a62b9856f0c01012e62981d8807b141c113402b807e188402581ed007a08fc122802b00d215cc02e83f507c22a8483693ab025500f61b28315009607b4310803f067626d4130809f007a001475185730f6211e201ec09f0cf200f418887690f1a02f47aa8f610ae6108c12b805c817b00f418887650d961da43c687a9235216dc0ac85830b0a03942b985710aee43b4688870d017e0f3c211409f8cf23d447508f5f127e43b49c4815303ee02f42c083f9090e212c09740699d4209447af404b809600fe01f833b00d2019406d8015013d036e742806500c632f43b687190ec61ebc9c087bd16ae3e8c299845b047e06dc03c80db05660b1c12581ee81b7255c695827d209e138c171403f867601a465e876d0e32019401f87bd16ae036c7f78b151f4214c408c40db80d20cec0328cbd0eda1c643de87670e461da43c686ed09aa00f419e8045002a0e6c74384491f4a151c828904b246e1a842b783c713aa10842e98424807f0cec0348cbd0ece1c8c2b980fd00ca1d9436584d5067a39b410b8d43007e186406d849b0a5614b409d850921a217d42fe87a48233255c2cb806906762d5c11f8cbd0ec61ebc06886c901e2413c28240699e7201a4032803d0676133418887670e4600543a484f280d3019419d8f3b00d23c84117823f04f20d8c08c804484f30cec0328f3b00d23c8401e8f39099a0c443b4878d067a18842e28423084a0fe42438aa1025d08be79d8065007a0cec79c84cd06221d9436587690f520cf41178f370b8a432c24e85730a1108be19d80651e7601a47908f39099a446479885a1045e02f4036803d06221d8c3b78363008a3cbc42583f919422fea06dc03d0676133406d4277815603c2137c80d058509b61b2890716bd096e61b911b00c9095e1fc8aa0846f3bfc43c81f4839705ac0eb415984a247e42fc815882eb075c0ba83c5076e1a0a0dac0e9036a141c0e54205840a080c86d85e11a0103a611b80e91829092e0fc80f0846f19641e380948463140c2dd422f8676201c0324225910e093a0f5c20901e1002e00580dd02ae05540f58aeb0b7e10b433285ad0c3e14642ef8305049e059c0a387ee83d7055c0eb83c7044a16ca005c22f03ae03740ab800b15560f1c360400b8702075c0aa8591001608c489f875d046e07ac11ed14301e107ae2e881d7227e1d743a987010ebe0b9435081eb15c2054415c917907fa4dc420283ca846f075c1e387e70aa60bd2118c1d7145e0f1c363422b878a0f043364227873e075a001c003046d087e0018454842b000c2b140a1800602820e0c0030381058e00181628423000c19741a18006068204ac0030129083e0018320841b000c25b41ff800608320fec0030525077e0018286808b000c02241d9800607620ebc0030495004e00180128397000c1e941c7800617aa06bc00301ad070e00184668373000c99d41b58006210a0d9c0031069029e00180a68363000c368406b800601aa0d6c003077506ae00188308353000c413419d800620820cdc0030639065e0018802832b000c39a418d800623a20c4c0030dc905e600187dc82eb000c3ed417380061f320b7c003094105b600187ca8093000c02441658006179a0b0c00302e9057e001866882af000c3dc41558006137a0a7c0030ce9052e00193f4828f000c9cb413f800621aa09cc003261d04ce00186d2825f000c293412d80061cba095c0030e3904a6001852481e3000c078412580061b1208fc003147904560018c4c8227000c6244111800618ba082c0030c2d03fe001861281f7000c2ed40f780061452076c003149d037e0018b508193000c5b640c580062f8a060c00316b102ee0018bdc8173000c5cb40b180062f6a054c0030995029600184c6813b000c25c409780062d82048c00314dd) (ReplayFast.packedGroup 6 0x21c36e403982160054024804506c617645504033809604ca00ec21101e1002619d800902523162004c03301ea002400e833b212a03c401c843f05421f8c01e4039801200cc84a80f100c600748aa8c91087e006c0e1821311520be43ac871f05c60cec66782b107a200e4139803d98a604b201cc21306761f4446581af03ce0e7c0da815f0a9a022a019c33b003a00cc078833300d1007600e8033a12a002200ec00922aa0cec09480f10066013400e8039078a1b1a01cc01d067604a400480f10066013400d915519220a7c02387590e3e013c1db81af18a60f1421b401d803605f419d8129001203c4019804d0d560bf43ac871f007206bc02783c500360074145811b0a3d007664885b302fa00f40c986df003a12ac17a404f853e1ada01cc01b02fa1aac17e803d076e324462983c50d021a0c14f81930071013600d86ab007a455464881d703fe0a7c17d88250eb21d743ab81af0e3e1d4c3d581e9009e0ee4629809100aa01340c984ab022501366298115022e20b49b8844f0f8e0132027c29f22aa07fc648833b013a03dc629805b0326044408684ab07a21534027405b901e19dc20d81108067006c01e800922aa018c01981d703fe019c14f867703260442019c009078a00ca01cc01d0cfe12ac33840338036110c03191550cee0d7436d80e10b9205f42e983d88013002402d833b007203c400d8093053e020c20e8d8b07860f040cd8133006611348a1804e8107016c01c801b01260a7c09c80f100120e0401e833b026602ac2b48083020a019c41281af0411020e19d8033026600e4078902706de450c004819b00b60e04049801b053e495c3ae8753078a0bb48ac83db05a21a8c51f90388073024c19d80970106016c01e82ff007204a479b8fed05aa0b1c0018fa1013e3fbc2d78170813f000c09484750db22c5204bc083067604a417f820b1bb644ac201409386760632041c05b0676063414e805785aa000a004c2d700b600f419d812900ae04d40618fed059e3a0c0328f37253e00247f1823f0ff62c5203dc45b1ba2094c6f3407598a6034a02bc01b028202fa00dc07b0356032c05080b900f6020c00d83c70161006e065801b018a01ec0418183027e06b41e380bb0b22015c03a862b012e2a841fa90df07a203249b882e90bba03ac3c98753013e1c343c380930a96493c203409f80ea045c55083f521be0f44064937101d6163a04bc0cb035a006c2e085b904ee093a041c0cb012e020c1604097813e025c29c409f80f606ac065801b00f6031409f8375014203fc0d685910932033c34f862b0896154c3f591d70ca615bc2d280d70abe1d14154809f0346188206bc2e90bba1c32067c62b089603fc17385530e9e1fac83a91d7043615bc86f870d0bba157a062c01b00f6032c05084d30355025e04b807a817706ac805846e8173032c041c07b035a08f40d5407b8196028406581ad0196006c03d8be1262a10b203dc01b0196020c03d813504e20df405c808101de02ec31a80c5064a087c86d91750552027a062c16706ca1b9c31f84c507d2167c1a340bb80f6020c91440b98fce2f64324859117a6000c05c8b9502160a2c15487b316d502e62c8836d0c7e099c85c888c8107006c3df8ce5055a221c28c81470ac101ee0658636803f0b34001401b819606b404180bb018a06ac06780ed003e032c05d87e70162113400d915300ad007e04180cf01da032c06280bb035606b406b8003019602ec03d82df06fa015c00f8075083231f416680b8819f032c04180bb012f402c0d5408381060f1c23480970356032c0d687e720160b0429c844d0036454c1ba40978006033c04b8083078e11a428181ab0d5a032c0d680d701be157c2ea82dd05be14e41be8375003e126420c83770ac9037e00180830356032c0d680d7054200b2067c083078e11a40d580cb035a035c04b828b053a147c001802da58e4eac11285cb154200b2041c0cb035a035c04b8bdf01060a2c6ac829d275603cc001822d01e2032c04b8271035a478481387f7053a000c14585cb075d020e06581ad01e2314c06581ad056a11b413880f101ae450c5ec80cf0166018c10e83810c6e2f7c09c836d002a042c61782a117c2230c04140cf8196025c5ef850301ae008c06f80f1020601c41388139035a450c9f280ab027a2f645e98857019e174c31a8b9505ce18cc48083f10b4a199c27b8be10ade0bc206fc0d706da035c01180cb04e206b410c80f127ca47842b480ab064e2a84961800305421fd410440d781960286050834501ad032e221827081831a1c29940979552072c04b40bf85ba000a054c2df0005025e0eb8aa7078a1b02043c3c703ad01ae17f8022807b17cc01e4069a3c204b202dc22b010e0f0c054403b894612b427684f109ea00ec27e404984c20914001404380660de40994037a68e202a00dc62b054a4342001c01b00060644866805a8007006c0014027a18600549e2401f864600da001c00322a6007a001c0030092007c03480fb0306025c013806b0eba1f9c805811f0aa6010a035c1c7092d009e04b8003092e01240ce801f01f601a42c8913901be1d743d087012016047c171845102fe054401391490085000e024819d003e01a416382d905ae000c03589b5017b1af415780ca80d701240ce80690be601ac07a8d9f19d60c8c8a083e30752))) (q (q (ReplayFast.packedGroup 6 0x1d203ec07d1c763ac41898ea680fb094c7358f91056e3db203ac07d00ce0bfc12c800300f64e040ee81cf00ea016600080590d263aba03dc0f103f201ea03ec06704b2000c029807c80f7000403d8d2921761d8c3d790571b8a094c701407d800233fc96c807d06b20d5c777407d800233fc96c8dcd06aa12ea03ac69b07e9014e12c80530251019e000810a80cb094c4a24053855233e2005c06b0015014617f821f02e9013e16c82c7008e002426d404d8012193c0eb810102060bfc07880ad077e2ad410f80ab0ad2014c43d81d31a02110c092400180020fba011c0ab1a9a215c08e87988027011400983630106110c0b14013825203740c640018446024c00d80030532004c0118129008a0e6c0b781df002a13e4078800100c6012400e820d0d921d140558145035e021a011c223004500d662981328047000c000802300ca091c04980f103f200d40db8f93255e39ca01ac001002611d40118063000601941298247012600d40d7833d00361f3c827808706aa02542b980da806b21cc299858b10be019c69c92a08047024c009801b0532000c3df804c8027024c000801b0676008c14c8b5680030004008c2ad00125042000c0130126000400882b1020600d4066827526a100d607880110a1a314c1588071109a035464c83f5002a255c5a2925e802303c4154906d265e09a442b820711060fd2000c013006a004c049850d0022087c000401180120254049801b037204a4009850d002211d43878003034e03c4488828b0b4a4a8416782bd05a201e442b8759040e1f5415f8311024a1da4243878d10ee07dc21085030ba6180a008c01308ea024c07881f9002214c401a80090a1a314c00092a105661ddc0f84001801204a423a870f01e213642cf83f712ae000415f812508c6124201ac47505521522008c4750026000c081806300220aa49a38239265e116c257816f00a2094c0e488648023024c23a80130006069c07881030516006c0cc80090a1a04a407381b9012a314c432875704a61eac00892a112ae0b3c15e8b4501d2065c047809b0ca2112401a85350c521cb41ea8e8e8027000c049810102060a2c03f8d0b00ea169400a809d00260a240dd85cf0102006c00480e70eb21f54078809118a602540dc81f900fa0efc2d58bfc8027040c03f8d0b0012027404a800300ea16940d3809312220a2c00d8063035e014c0e980e701d21d6438f81e7009e13ec2dd80c7002615cc0cc87c9062214d431490ac802716ec04a891101423af40098ec08143091c7ca83c703ed0246528809103a207ea04ec00300fe01d400a809301e2040403b821f0fa247fc92f408190ca02d47e8407da0ae1c9c37587c080ef01b40e9820310ae048431a82e280eb040c6858009034e024c07881f912220404145801b00de0c4418487630a621ebc38d905703e601dc03e809d00da020403a8203120101d613181f9021e01d40de8d30813b018c0d881b9012a34b405b823080ff000c0d3809301e207e4488828b0036018c15885f3013a01bc40b83090a6201fc050809506221abc94587630ed21d643d7878d0e86415c0f881f3084601f499680b70c9502861a7881680ff14c42f982e500c60cec18886e10ec61da43d7878d20ae07c40f98425084601dc03f807d030a1ac48918081016e1d643ae87430ea6056c99683ff07ee0fd422483e7085216f204ec093013a027e15880a700e216fc30a80f10202040c17182050c6a087c26888cb0f8a215c34580a310920e3c1f6810327ae0e640b6409d81260ac42df861501e20404081809d0a9e1fcc101820510ae050c09383f0813b024c04bc21f0419024e17f809308ea015c11f809709f207440ed806504a6091c023809d08023e0204ec057047e011c0498475013a4a9c86d409d8416036204bc09300ae08fc04b806504a6091c04e8fb9002a00c204ec475013a05bc86e409d9fde1ba47f692a10566412c7d04097812611d402b823f039a09041268829002a0c0c7578ecd0a9e09fc273409380ae08fc17f802303b609041268829002a034476640919ec607447cb408783ce4ebc03cc2f7251607fa02dc56904190136004800c808700e4642403b841600f2003c03b05aa010c043806700f20c0400190950d7a02bc9a1805b000e3372021c6bd00a61a1a01dc2d50d7a082c6ed861d0daa00ec0e24007858e0b6409a86bd0602013441d8133015e0e540218887000e0eb2026c20b007a0b6435e803f009a1b543108623051e029435985a50b9e17342d185510d5a11444ea408d82d6055a026c20b007e0cec036806b05aa000c0238091051e486c35e804d0182195c86188730c4a497c0468067017a20bc1e38b808123000c042c047053a0a3c5c783c70109022e4b0816c810f0bfc439408381e201ae84a81cb02ad01a66428002809b0bfc01c403d81e20bfc07882d501e2011c001804d002a00f40858069010600fc0944069815e00e4467859304760832026c04d00aa00f400180690106002407882d900d6021c1638af7161a052457d4087807e0db2035c00901e201ac5854083853a0a3c57c406981e2063c01e86bd015e430c49388730a66016c45587630f5e415c033c1f5046e076c0e68f6a80b71e8c19d833f06aa0c5c7c18fdb039a3d0202ac2d501e10136078804781e6063c084403d81e200f484a8a76807b) (ReplayFast.packedGroup 6 0x3e0838161001604941fa83f700ba092c0a788ed001e020400c8017011500660408598801f08543fa817700320082005d177032219dc4808a7a8003002c02a800f06da00ac01f809700d6011c04780771216090c02d81d50001025e02b800a80ab00ec005400383f20154001404f847e013a01bc23f006d00f60b1803c8127084401e4091807a04c4001408f847e0342046c42b0005021e199803c810708fc3ff408198a600f203fc23f195d01f608e803c80f74be4001407783f2486a03ac1f9117901c623d800280df460c001406da7ca00f2033c23f0a1901968f0803c80bf082401e405d8542000a000c0011e51016e0008f0080a7000479b4051847e08d2026c0011ca1012e00081e88087000479c403380023c42017c00103c500b600081e48047000412a400b86da001401f8023000600b400d8299001500b6011800306da001401f81410035008e002836d01e2010c015803f004600b462981fc805b0d9400d8b6f029a00b40ab829f025d008e443806d087e06448c1826c800b003c002800100120aa44648b6f055e025a002c00505ae003c04a801b0d5e0a2c17c8001001e001401180ad00c60a2c3ac871f03c206bc8aa8032800b0bfc002804b005e16fc026402f8002008c002823f05620a2c00d800f012a012c648838127061d6438f80f100c6014c32e8663005e014410f81e90a0604b2029c04b000a24444ab80108097008c007800500960aa411f80f10202040c0268615040a025a026c91100630aa4018404b8002008c002823f0562003c04a801b0d5e0a2c17c87590e3e03a4078810100c624440298011009606bc0f0804d1565014e000809500361abc14582f90eb21cec11f821b0a1a095410f85af0259008e17f8022806b0f1c04c4023801e008c8aa80350552007201ac005047e1b340114033806a03c2018c23f07ea41b4008402380020a2c00d80790eae1eac3ac873b01e2003c002823f2172217404a80230b4a095410d80310b7e222c44180e905c6189c32290bf0892014c25e40318b4a02548bb90b90516006c03c87570f5603c44eb82b101e601ec8c085c7042a03a417187ff024a35b431384bd217d008e000885d201a003c002823f00220fd42878032801f0bfc1b68005047e008c10f800f22aa402c0b6400f80020db4002823f0046087c038810100360a2c03c87590e7600942d282550436003c154809e801f0004145801b00f21d6439d85a504aa086c078823f0562038c8ff918100961a442f480a3109a171c007884907ce454c1c4402580e2040c078833b047e24441fa83850021008e08186f301e2153c101887b00ee215c090863508ca0b8a008c001047e00940378309002222ac324876305c61ebc93a401180de4d4c1844005800600141558011055a075c15581030012006c150828b25161d643a1802300a22a2c0d787f323f62ada011c1d7011a0aac011821f088605e2011c2ab01e20a845b781cb00da01c401181788023000400180f103f2001415682130012096412f836d1026016c059864e800b00040018011055a0024031828b04b2097c16e82d50cf2006c03c87590e3e07840f481af043e0014673800104b2017474f877d1e4d0016018910d0009017612f82ad0bee01741f0812a80bb0ab42b9805c8023000c12c825f00aa07e4008805b800236cc6f482211bce37946ec8dc30e4a375a008c01100be016c86280011e323c7c74a910b1e1d017e0008f5d218a3c6a02dc0011ea63cac1f28ea28023000471c8e5d1c9e39648858e568003019c000801100050166156800280970b8c8c0889f026d0006000810700c9000603a805f0b4a016c025800122ee42e403e85bf21be0164053820e80b30bfc078801b047e0a2c025800105c61ffc46586270d1608245b7805906d203a42c4848e80fb000403a805f22ee01042d282ff01e2006c0d2823f0516016c02582b10d9a275c0799181042a09ec0df851d12d609bc4658cb10c4e1eb42478ef508fa15142818c4280f70bfc0799181042a070413d87ed0a3901d603a810700ca000c15680090dad019617f80f103f2019203ac05b000231641b68ab280b7019c02d833b2822000c0ec81f900ea041c032c04b00ca0c24037800504920c4c71e407580b600041b6405f8096000469681dd1b8d016e03382ff00b6041c094805f05460f8400e405f80b6017c09485f3020e07640fc800300960194184806f000a0c4c2728e3c80bf052c083804b0002239c001405b8022076402d833300be0bfc00d828b00ea025494587570f561d743a9804b07360e54224836f20161ccc07480950d5e0b8c46584e9078e01ec8fe822902ba169444a87fe80f729648ac8c0880bf01d40ec805b06660bfc02582b100be1f442f7856900021b3404a800307360e54361844910320dbc27480c7078e110c0748c130b5e067a03ac00118b1016e0ec844323c204ca02cc04b00020a5a029cc9104d61232025c05300ce041c000836d00ce0bfc029825d0002012c019c50d13ae00ca025c06705fe03c4029825d009609a402d88828097019c02982ff04e6012c307861501e2041c4ab825d111624b415f87fb05c6062c339858c80a7019c12c800305fe014c19d805901e207e403d9381039e080403e405980a60cec03382ff04b2000c0008369211e01ec9c081dd039e0162029c06700a6)) (q (ReplayFast.packedGroup 4 0x14001800d00fe0042006c005000642cc0009077009e00ec0c780751bb5000e0068015000205bc09484f9001e015c05f83810036000c00288870216009c048806308ea004c02f807b035e1214016869d0e421d6a006c057000a00040348009001a0254008c0530ae6010a007c00103be015c1258005087e0004043819100ae221c085806f00fa12c40058b650c42430c35d862500e1002e12d804300661a5402640058016001400081290552117c00e400b8002077c00240018002002c01c8011001e015c84a803f008e01ac14e828f010a13ba008c001002a002c007803f000200e41b1824b00ca01141f081fc801f042c005c2ff0002041c0058123001e009402c400f8002002c091804508860e041b18063051613e400d824b031200f43ac871f0095002e00081230002003c806800b0676041c018400f801624f4079874107020004083833b04964034008806704360a2c00d81890eb21cec011808112ae0652005c0590516006c03c87550e8e1d743a987590e3e02a40e180010082007c85c91770496058408384f907ee0fd422483d100160e04007806d18ce0f7c00b8061005202241b7815502ca05cc0258b5b0032023463d90c522fd00660d982ea802f000412581070516006c03c816100161d6438f805d09f206bc5b7802f0079) (ReplayFast.packedGroup 3 0x1000a042a000c009000600140008475000e077c64886bb22aa238c84a8c89004e00dc146824b00be05a40414007800211d40048003000a002c163818d008e001c02880150091002e1258009000600140008887001a002c2df85ad119e06840f5400d8002061c68580928017006c03982b3031a0a640078042801300040068c910012000c002800b058e011c8a5894c80170004004812900060014005400f809a412c019400d8002002404a800d0252000c0028265110e002c16c84e3058e013c01d818f00ee22943d187810069002e03f824b001500360068001025100360048001012a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29118 : (runProg 6 (evenMask 217) (s29118,get4 s29118 0) p29118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h40 h74 h76 h84 h86 h88 h94 h98 h104 h106 h108 h118
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s29118 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3978,(R Z7811 u108 108),(R u1 Z4 1)⟩,⟨(R Z1154 u24 24),(R Z4875 u38 38),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2198,Z5774,Z2198,Z2198⟩,⟨Z3092,(R (R Z6791 u85 85) u118 118),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z213 1),Z4354,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1388,(R Z5229 u84 84),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5963 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),(R Z6978 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4552,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5460,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2664,(R Z6211 u82 82),Z2664,Z2664⟩,⟨Z3456,(R Z7175 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z766 15),Z4767,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1911,(R Z5621 u38 38),Z1911,Z1911⟩,⟨Z2912,Z6600,Z2912,Z2912⟩,⟨Z3703,Z7342,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4034,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1241,Z4901,Z1241,Z1241⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z5792 u38 38),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R Z3121 u108 108),(R Z6858 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z335 79),Z4418,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u76 Z1423 76),(R Z5254 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6052 u70 70),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3266 63),(R (R Z7050 u74 74) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4584,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1789 u33 33),Z5532,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R Z2696 u84 84),Z6243,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3512,(R Z7215 u82 82),Z3512,Z3512⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4813,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1983 40),(R Z5676 u38 38),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2958 113),Z6692,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3762,(R Z7431 u85 85),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R (R (R Z87 u70 70) u74 74) u82 82) u98 98),Z4170,(R (R (R (R Z87 u70 70) u74 74) u82 82) u98 98),(R (R (R (R Z87 u70 70) u74 74) u82 82) u98 98)⟩,⟨Z1290,Z5116,Z1290,Z1290⟩,⟨Z2343,(R Z5815 u38 38),Z2343,Z2343⟩,⟨(R u127 Z3164 127),(R (R Z6892 u70 70) u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4462,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1483 94),(R (R Z5277 u38 38) u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2541,(R (R Z6110 u74 74) u85 85),Z2541,Z2541⟩,⟨(R u127 Z3299 127),(R (R (R Z7080 u74 74) u85 85) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4634,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u34 Z1821 34),(R Z5555 u38 38),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R Z2774 u38 38),Z6292,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3574,(R Z7262 u82 82),Z3574,Z3574⟩⟩,⟨⟨Z961,Z4833,Z961,Z961⟩,⟨(R u40 Z2047 40),(R Z5720 u38 38),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u106 Z3005 106),(R Z6730 u70 70),(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3829,Z7602,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z139,(R Z4234 u84 84),Z139,Z139⟩,⟨(R (R Z1338 u74 74) u82 82),(R Z5159 u38 38),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2384,Z5857,Z2384,Z2384⟩,⟨Z3215,(R Z6920 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R Z484 u42 42),(R Z4518 u38 38),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5303 u84 84),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2609 49),(R (R Z6163 u74 74) u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3359,(R Z7142 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z744 79),Z4708,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1838,Z5585,Z1838,Z1838⟩,⟨(R u127 Z2846 127),Z6440,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3620,(R (R Z7292 u82 82) u118 118),Z3620,Z3620⟩⟩,⟨⟨(R Z991 u24 24),Z4857,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u106 Z2112 106),Z5749,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3049 127),(R (R Z6759 u82 82) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3873,(R Z7662 u108 108),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3998,(R Z7852 u118 118),(R u1 Z12 1)⟩,⟨(R Z1181 u85 85),Z4880,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2229,Z5779,Z2229,Z2229⟩,⟨Z3096,Z6812,Z3096,Z3096⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4370,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1393,(R Z5236 u84 84),Z1393,Z1393⟩,⟨(R u40 Z2465 40),(R Z6011 u108 108),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3253 127),(R (R Z7007 u70 70) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4560,(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5470,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2668,(R (R Z6216 u82 82) u108 108),Z2668,Z2668⟩,⟨Z3464,(R Z7185 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z786 79),(R Z4773 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1919,Z5630,Z1919,Z1919⟩,⟨(R u49 Z2921 49),(R Z6656 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3722,Z7392,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4122 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1259,(R Z5062 u84 84),Z1259,Z1259⟩,⟨Z2317,(R Z5802 u38 38),Z2317,Z2317⟩,⟨(R u63 Z3125 63),Z6873,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4428,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u76 Z1430 76),(R (R Z5259 u38 38) u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2528 113),(R Z6080 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3270 63),(R Z7055 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4598 u38 38),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1799,Z5539,Z1799,Z1799⟩,⟨Z2700,Z6260,Z2700,Z2700⟩,⟨Z3525,(R Z7224 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R Z887 u22 22),(R Z4817 u38 38),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2019,Z5684,Z2019,Z2019⟩,⟨Z2969,Z6706,Z2969,Z2969⟩,⟨Z3774,(R (R Z7463 u85 85) u108 108),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4186,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1297,(R Z5139 u38 38),Z1297,Z1297⟩,⟨Z2348,Z5825,Z2348,Z2348⟩,⟨Z3177,(R (R (R Z6899 u70 70) u74 74) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z426 1),Z4472,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1529 94),(R (R Z5283 u38 38) u84 84),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2545 49),(R Z6120 u74 74),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3318,(R Z7101 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z726 15),Z4642,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1826,Z5562,Z1826,Z1826⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6330 u85 85) u108 108),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3591,(R (R Z7267 u82 82) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R Z967 u84 84),Z4837,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 (R Z2051 u38 38) 40),(R Z5724 u38 38),(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨(R u106 Z3010 106),(R Z6736 u74 74),(R u106 Z3010 106),(R u106 Z3010 106)⟩,⟨Z3847,(R Z7624 u108 108),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4250 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1361,(R Z5163 u38 38),Z1361,Z1361⟩,⟨Z2388,Z5864,Z2388,Z2388⟩,⟨(R Z3224 u118 118),(R (R Z6930 u70 70) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z529 15),Z4530,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5308 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),(R Z6170 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3376,(R (R Z7147 u74 74) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z748 79),Z4720,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5600,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u127 Z2852 127),Z6472,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3637,(R (R Z7302 u85 85) u108 108),Z3637,Z3637⟩⟩,⟨⟨(R Z996 u24 24),Z4862,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u106 Z2119 106),(R Z5755 u38 38),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3057 127),(R Z6763 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3877,(R Z7681 u108 108),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4010,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1217 88),Z4891,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2238 u108 108),Z5783,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3106,Z6817,Z3106,Z3106⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4388 u38 38),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1398,(R Z5243 u84 84),Z1398,Z1398⟩,⟨(R Z2503 u108 108),(R Z6023 u118 118),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3257 127),(R (R Z7036 u70 70) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,Z4570,Z618,Z618⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u42 42),(R Z5477 u38 38),(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R u34 (R Z1736 u33 33) 34) u42 42)⟩,⟨Z2679,(R (R Z6225 u82 82) u118 118),Z2679,Z2679⟩,⟨Z3489,(R (R Z7190 u82 82) u85 85),Z3489,Z3489⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4778 u84 84),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),Z5650,(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R u113 Z2940 113),(R Z6679 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3735,(R Z7397 u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4140,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1273,(R Z5070 u84 84),Z1273,Z1273⟩,⟨Z2326,(R Z5807 u38 38),Z2326,Z2326⟩,⟨(R u63 Z3138 63),Z6878,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4436 u38 38),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R Z1442 u84 84),(R Z5267 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2532 113),(R (R Z6095 u70 70) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3274 63),(R (R Z7066 u74 74) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4606 u38 38),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1812,Z5545,Z1812,Z1812⟩,⟨(R u49 Z2707 49),(R Z6276 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3540,(R Z7232 u82 82),Z3540,Z3540⟩⟩,⟨⟨Z922,Z4822,Z922,Z922⟩,⟨(R Z2028 u104 104),Z5709,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2980,(R (R Z6713 u70 70) u74 74),Z2980,Z2980⟩,⟨Z3799,(R (R Z7488 u85 85) u118 118),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4202 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1304,Z5146,Z1304,Z1304⟩,⟨Z2364,Z5833,Z2364,Z2364⟩,⟨(R Z3199 u30 30),(R (R Z6905 u70 70) u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z449 65),Z4492,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5289 u84 84),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z6147 u74 74),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3323,(R Z7106 u74 74),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z732 15),Z4678,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 (R u34 Z1830 34) 40),Z5574,(R u40 (R u34 Z1830 34) 40),(R u40 (R u34 Z1830 34) 40)⟩,⟨(R u63 Z2815 63),(R Z6346 u85 85),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3596,(R (R Z7284 u82 82) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z974,Z4845,Z974,Z974⟩,⟨Z2083,Z5738,Z2083,Z2083⟩,⟨(R u63 Z3019 63),(R (R Z6746 u74 74) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3858,(R Z7630 u118 118),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4326,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1366,Z5187,Z1366,Z1366⟩,⟨(R u106 Z2393 106),Z5869,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3237 63),(R (R Z6945 u70 70) u85 85),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4538,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5312 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),(R (R Z6175 u82 82) u85 85),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3408,(R (R (R Z7165 u74 74) u108 108) u118 118),Z3408,Z3408⟩⟩,⟨⟨(R u79 Z753 79),Z4754,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1886,(R Z5608 u38 38),Z1886,Z1886⟩,⟨(R u40 Z2865 40),(R Z6486 u118 118),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3644,(R Z7327 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R Z1045 u22 22),Z4866,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108),(R Z5759 u38 38),(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108),(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108)⟩,⟨Z3068,Z6775,Z3068,Z3068⟩,⟨Z3881,(R Z7687 u118 118),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4018,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4897,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2248,Z5787,Z2248,Z2248⟩,⟨Z3115,(R Z6827 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z315 15),Z4404,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1405,(R Z5247 u84 84),Z1405,Z1405⟩,⟨(R u49 Z2510 49),(R (R Z6035 u70 70) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),(R (R Z7041 u74 74) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4577,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1785,Z5511,Z1785,Z1785⟩,⟨Z2687,(R Z6232 u82 82),Z2687,Z2687⟩,⟨Z3496,(R (R (R Z7197 u82 82) u85 85) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4782 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),(R Z5663 u38 38),(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118)⟩,⟨(R u113 Z2952 113),(R (R Z6684 u108 108) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3756,(R Z7422 u85 85),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4150,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1285,(R Z5106 u38 38),Z1285,Z1285⟩,⟨Z2330,(R Z5811 u38 38),Z2330,Z2330⟩,⟨(R u127 Z3153 127),(R (R (R Z6884 u70 70) u74 74) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4452,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1470 u30 30),(R Z5273 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2537 113),(R (R Z6103 u74 74) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3295 127),(R (R Z7073 u74 74) u85 85),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z682,(R Z4614 u38 38),Z682,Z682⟩,⟨Z1817,Z5549,Z1817,Z1817⟩,⟨(R u113 Z2738 113),Z6284,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3563,(R (R Z7236 u82 82) u118 118),Z3563,Z3563⟩⟩,⟨⟨Z926,Z4826,Z926,Z926⟩,⟨(R u40 Z2037 40),Z5715,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u106 Z2994 106),(R Z6719 u70 70),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3816,Z7575,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4216 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 Z1315 94),Z5153,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u106 Z2380 106),Z5853,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3203 u30 30),(R (R Z6914 u70 70) u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z465,Z4510,Z465,Z465⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5299 u84 84),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R Z6152 u74 74) u108 108),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,⟨Z3327,(R Z7115 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z739 15),Z4690,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u34 Z1834 34),Z5581,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u127 Z2834 127),(R Z6430 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3616,(R (R Z7288 u82 82) u118 118),Z3616,Z3616⟩⟩,⟨⟨Z984,Z4853,Z984,Z984⟩,⟨(R (R Z2105 u33 33) u42 42),Z5743,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R u63 Z3031 63),(R Z6751 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3863,(R Z7655 u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4336 u38 38),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1375,(R Z5222 u84 84),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5890,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3242 63),(R Z6970 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4544,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5441,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2647,(R Z6184 u82 82),Z2647,Z2647⟩,⟨Z3418,(R (R Z7170 u74 74) u118 118),Z3418,Z3418⟩⟩,⟨⟨Z758,Z4760,Z758,Z758⟩,⟨Z1899,Z5615,Z1899,Z1899⟩,⟨(R Z2881 u24 24),Z6588,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3686,Z7331,Z3686,Z3686⟩⟩,⟨⟨Z1129,(R Z4871 u38 38),Z1129,Z1129⟩,⟨Z2189,Z5764,Z2189,Z2189⟩,⟨Z3086,(R Z6781 u85 85),Z3086,Z3086⟩,⟨Z3885,(R Z7794 u118 118),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3982 u84 84),(R Z7842 u118 118),(R u1 Z5 1)⟩,⟨(R u88 Z1161 88),Z4877,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2199,Z5775,Z2199,Z2199⟩,⟨Z3093,(R Z6792 u85 85),Z3093,Z3093⟩⟩,⟨⟨Z218,Z4358,Z218,Z218⟩,⟨Z1389,(R Z5231 u84 84),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5964 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6979 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4554 u38 38),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5464 u38 38),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2665,(R Z6212 u82 82),Z2665,Z2665⟩,⟨Z3458,(R Z7176 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z767 15),(R Z4769 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1912,(R Z5622 u38 38),Z1912,Z1912⟩,⟨(R u49 Z2914 49),(R Z6612 u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3704,Z7367,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4038,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1242,Z4902,Z1242,Z1242⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z5793 u38 38),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R Z3122 u108 108),Z6860,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z340 79),Z4420,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1424,(R Z5255 u84 84),Z1424,Z1424⟩,⟨(R u113 Z2525 113),(R Z6054 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),(R (R (R Z7051 u74 74) u82 82) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4586,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1796,(R Z5533 u38 38),Z1796,Z1796⟩,⟨(R Z2697 u84 84),Z6244,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3517,(R Z7218 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4814,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2003,(R Z5678 u38 38),Z2003,Z2003⟩,⟨Z2961,(R Z6696 u118 118),Z2961,Z2961⟩,⟨Z3763,(R (R Z7432 u85 85) u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,Z4172,Z88,Z88⟩,⟨Z1291,(R Z5118 u38 38),Z1291,Z1291⟩,⟨Z2344,(R Z5816 u38 38),Z2344,Z2344⟩,⟨(R u127 Z3165 127),(R (R Z6895 u70 70) u74 74),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4466,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1499 u85 85),(R (R Z5280 u38 38) u84 84),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2542 49),(R (R Z6111 u74 74) u85 85),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3300 127),(R (R Z7081 u74 74) u85 85),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4636,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u34 Z1822 34),(R Z5556 u38 38),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6301 u85 85),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3575,(R (R Z7263 u82 82) u118 118),Z3575,Z3575⟩⟩,⟨⟨(R Z964 u84 84),Z4834,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z2048 40),(R Z5721 u38 38),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z3006,(R (R Z6731 u74 74) u82 82),Z3006,Z3006⟩,⟨Z3830,(R Z7603 u118 118),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z141,(R Z4238 u84 84),Z141,Z141⟩,⟨Z1341,(R Z5160 u38 38),Z1341,Z1341⟩,⟨(R u106 Z2385 106),Z5859,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u94 Z3216 94),(R (R Z6927 u70 70) u108 108),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z4520 u38 38),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R u94 Z1549 94),(R Z5304 u84 84),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u49 Z2610 49),(R (R Z6164 u74 74) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3365,(R (R Z7143 u74 74) u118 118),Z3365,Z3365⟩⟩,⟨⟨(R u79 Z745 79),Z4710,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1854,Z5586,Z1854,Z1854⟩,⟨(R u127 Z2847 127),(R Z6444 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3632,(R Z7294 u85 85),Z3632,Z3632⟩⟩,⟨⟨(R Z992 u24 24),Z4858,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u106 Z2113 106),Z5750,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3050 127),(R Z6760 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3874,Z7675,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4002,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4881,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2230,Z5780,Z2230,Z2230⟩,⟨Z3097,(R Z6813 u108 108),Z3097,Z3097⟩⟩,⟨⟨Z249,Z4378,Z249,Z249⟩,⟨Z1394,(R Z5237 u84 84),Z1394,Z1394⟩,⟨Z2477,(R Z6012 u108 108),Z2477,Z2477⟩,⟨(R u127 Z3254 127),(R (R Z7028 u70 70) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4565,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u42 42),Z5471,(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u42 42)⟩,⟨Z2670,(R Z6220 u82 82),Z2670,Z2670⟩,⟨Z3465,(R (R Z7186 u82 82) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z788 79),(R Z4774 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1920,Z5638,Z1920,Z1920⟩,⟨(R u49 Z2926 49),Z6664,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3726,(R Z7393 u118 118),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z35,Z4130,Z35,Z35⟩,⟨Z1262,(R Z5063 u84 84),Z1262,Z1262⟩,⟨Z2318,(R Z5803 u38 38),Z2318,Z2318⟩,⟨(R u63 Z3127 63),(R Z6875 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4430,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u76 Z1432 76),(R Z5264 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2529 113),(R (R Z6082 u70 70) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3271 63),(R Z7056 u74 74),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4600 u38 38),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1800,Z5540,Z1800,Z1800⟩,⟨(R u49 Z2701 49),Z6270,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3536,(R (R Z7225 u82 82) u118 118),Z3536,Z3536⟩⟩,⟨⟨Z888,Z4818,Z888,Z888⟩,⟨(R Z2024 u104 104),Z5698,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2972,Z6708,Z2972,Z2972⟩,⟨Z3787,(R (R Z7480 u85 85) u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4188,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1298,Z5140,Z1298,Z1298⟩,⟨Z2351,Z5828,Z2351,Z2351⟩,⟨Z3182,(R (R Z6900 u70 70) u74 74),Z3182,Z3182⟩⟩,⟨⟨Z429,Z4476,Z429,Z429⟩,⟨(R u94 Z1530 94),(R (R Z5284 u38 38) u84 84),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2546 49),(R Z6121 u74 74),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,(R (R Z7102 u74 74) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z727 15),Z4646,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1827,Z5563,Z1827,Z1827⟩,⟨Z2806,(R (R Z6332 u85 85) u108 108),Z2806,Z2806⟩,⟨Z3593,(R (R Z7278 u82 82) u108 108),Z3593,Z3593⟩⟩,⟨⟨Z969,Z4838,Z969,Z969⟩,⟨(R u40 (R Z2052 u38 38) 40),Z5728,(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨(R u106 Z3011 106),(R Z6739 u74 74),(R u106 Z3011 106),(R u106 Z3011 106)⟩,⟨Z3848,(R Z7626 u108 108),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4314,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1362,(R Z5164 u38 38),Z1362,Z1362⟩,⟨Z2389,Z5865,Z2389,Z2389⟩,⟨(R u63 Z3232 63),(R Z6931 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4532,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5309 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),(R Z6171 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3378,(R (R Z7158 u74 74) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z749 79),Z4722,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5604,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2859,(R Z6475 u108 108),Z2859,Z2859⟩,⟨Z3639,(R Z7304 u85 85),Z3639,Z3639⟩⟩,⟨⟨Z1037,Z4863,Z1037,Z1037⟩,⟨Z2135,(R Z5756 u38 38),Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R Z6764 u85 85),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3878,(R Z7683 u118 118),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4012,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4894,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2240 u108 108),Z5784,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3108,Z6820,Z3108,Z3108⟩⟩,⟨⟨Z300,Z4390,Z300,Z300⟩,⟨Z1399,(R Z5244 u84 84),Z1399,Z1399⟩,⟨(R Z2504 u104 104),(R (R Z6030 u70 70) u74 74),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3258 127),(R (R Z7037 u74 74) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4572,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R Z5478 u38 38),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42)⟩,⟨Z2681,(R (R Z6226 u82 82) u118 118),Z2681,Z2681⟩,⟨Z3491,(R (R Z7193 u82 82) u85 85),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z793 79),(R Z4779 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),Z5653,(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨(R u113 Z2943 113),(R Z6680 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3737,(R Z7411 u85 85),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4142,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1274,(R Z5071 u84 84),Z1274,Z1274⟩,⟨Z2327,(R Z5808 u38 38),Z2327,Z2327⟩,⟨(R u63 Z3140 63),(R Z6881 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u40 Z366 40),Z4438,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1447,(R (R Z5268 u38 38) u84 84),Z1447,Z1447⟩,⟨(R u113 Z2533 113),(R Z6098 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3291 127),(R Z7067 u74 74),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z669,(R Z4608 u38 38),Z669,Z669⟩,⟨Z1813,Z5546,Z1813,Z1813⟩,⟨(R u49 Z2713 49),Z6280,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3542,(R (R Z7233 u82 82) u108 108),Z3542,Z3542⟩⟩,⟨⟨Z923,Z4823,Z923,Z923⟩,⟨Z2029,Z5711,Z2029,Z2029⟩,⟨Z2983,(R (R Z6714 u70 70) u82 82),Z2983,Z2983⟩,⟨Z3800,Z7569,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4206 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1308,(R Z5148 u38 38),Z1308,Z1308⟩,⟨(R u106 Z2375 106),Z5834,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3200 u30 30),(R (R Z6908 u70 70) u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z450 65),Z4494,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1536 94),(R Z5290 u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2550 49),(R Z6148 u74 74),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,(R Z7109 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z734 15),Z4680,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u40 (R u34 Z1831 34) 40),Z5577,(R u40 (R u34 Z1831 34) 40),(R u40 (R u34 Z1831 34) 40)⟩,⟨(R u63 Z2821 63),(R Z6348 u85 85),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3613,(R (R (R Z7285 u82 82) u108 108) u118 118),Z3613,Z3613⟩⟩,⟨⟨Z978,Z4849,Z978,Z978⟩,⟨Z2095,Z5739,Z2095,Z2095⟩,⟨(R u63 Z3024 63),(R Z6747 u74 74),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3859,Z7631,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4328,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1369,Z5190,Z1369,Z1369⟩,⟨Z2398,Z5870,Z2398,Z2398⟩,⟨(R u63 Z3238 63),(R Z6959 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4540,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5418,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),(R (R Z6176 u82 82) u85 85),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3412,(R (R Z7166 u74 74) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z754 79),Z4757,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1892 u33 33) u38 38),Z5611,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u40 Z2871 40),Z6580,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3647,Z7328,Z3647,Z3647⟩⟩,⟨⟨(R Z1046 u22 22),Z4867,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R Z5760 u38 38),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨Z3071,Z6776,Z3071,Z3071⟩,⟨Z3882,Z7773,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4020,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1235,Z4898,Z1235,Z1235⟩,⟨Z2250,Z5788,Z2250,Z2250⟩,⟨(R Z3118 u108 108),(R Z6851 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z317 15),Z4406,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1407,(R Z5248 u84 84),Z1407,Z1407⟩,⟨(R u49 Z2514 49),(R Z6038 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),(R (R Z7044 u74 74) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4578,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1786 u33 33),Z5517,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2690,(R Z6234 u85 85),Z2690,Z2690⟩,⟨Z3498,(R (R Z7199 u82 82) u85 85),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4783 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),Z5668,(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R u113 Z2953 113),(R Z6686 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3758,(R Z7425 u85 85),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4153 u38 38),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1286,Z5111,Z1286,Z1286⟩,⟨Z2338,(R Z5812 u38 38),Z2338,Z2338⟩,⟨(R u127 Z3154 127),(R (R Z6885 u70 70) u74 74),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4454,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R Z1471 u30 30),(R Z5274 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2538 113),(R (R Z6104 u74 74) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3296 127),(R (R Z7076 u74 74) u85 85),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z689,(R Z4616 u38 38),Z689,Z689⟩,⟨Z1818,(R Z5551 u38 38),Z1818,Z1818⟩,⟨(R u113 Z2743 113),(R Z6286 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3566,(R Z7237 u82 82),Z3566,Z3566⟩⟩,⟨⟨Z936,Z4827,Z936,Z936⟩,⟨(R u40 Z2038 40),Z5716,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2995,(R (R Z6726 u70 70) u108 108),Z2995,Z2995⟩,⟨Z3817,(R Z7576 u118 118),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4218 u38 38) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1318,Z5154,Z1318,Z1318⟩,⟨(R u106 Z2381 106),Z5854,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3209,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3209,Z3209⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4513,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R u94 Z1542 94),(R Z5300 u84 84),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2594,(R Z6158 u74 74),Z2594,Z2594⟩,⟨Z3347,(R (R Z7116 u74 74) u118 118),Z3347,Z3347⟩⟩,⟨⟨(R u15 Z741 15),Z4692,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u40 Z1835 40),Z5582,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u127 Z2837 127),(R Z6432 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3617,(R Z7289 u82 82),Z3617,Z3617⟩⟩,⟨⟨Z985,Z4854,Z985,Z985⟩,⟨(R (R Z2107 u33 33) u42 42),Z5744,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R u63 Z3036 63),(R Z6752 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3864,Z7657,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4338,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1376,(R Z5224 u84 84),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5902,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3244 63),(R Z6973 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4546,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1629 u30 30),Z5444,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2654,(R Z6187 u82 82),Z2654,Z2654⟩,⟨Z3420,(R Z7171 u74 74),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z760 15),Z4763,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1900,Z5616,Z1900,Z1900⟩,⟨(R u88 Z2892 88),Z6591,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3690,(R Z7338 u108 108),Z3690,Z3690⟩⟩,⟨⟨Z1141,(R Z4872 u38 38),Z1141,Z1141⟩,⟨Z2191,Z5765,Z2191,Z2191⟩,⟨Z3087,(R Z6785 u85 85),Z3087,Z3087⟩,⟨Z3886,Z7795,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3990,(R (R Z7846 u108 108) u118 118),(R u1 Z8 1)⟩,⟨(R u88 Z1162 88),Z4878,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2205,Z5776,Z2205,Z2205⟩,⟨Z3094,Z6806,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z233 65),Z4362,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1390,(R Z5232 u84 84),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5968,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),(R (R Z6980 u70 70) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R Z4556 u38 38),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5467,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2666,(R (R Z6214 u82 82) u108 108),Z2666,Z2666⟩,⟨Z3460,(R (R Z7183 u82 82) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z768 15),(R Z4770 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1917,(R Z5623 u38 38),Z1917,Z1917⟩,⟨(R u49 Z2917 49),Z6620,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3706,(R Z7389 u108 108),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1247,Z4903,Z1247,Z1247⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z5794 u38 38),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R Z3123 u108 108),(R Z6861 u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z341 79),Z4422,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u76 Z1426 76),(R Z5256 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2526 113),(R Z6068 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),(R (R Z7052 u74 74) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4590 u38 38),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1797,Z5534,Z1797,Z1797⟩,⟨(R Z2698 u84 84),Z6246,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3522,(R Z7221 u82 82),Z3522,Z3522⟩⟩,⟨⟨Z878,Z4815,Z878,Z878⟩,⟨Z2015,(R Z5679 u38 38),Z2015,Z2015⟩,⟨Z2965,(R Z6703 u118 118),Z2965,Z2965⟩,⟨Z3765,(R Z7433 u85 85),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4174,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1292,Z5125,Z1292,Z1292⟩,⟨Z2345,Z5823,Z2345,Z2345⟩,⟨(R u127 Z3166 127),(R (R (R Z6896 u70 70) u74 74) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4468,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u94 Z1527 94),(R (R Z5281 u38 38) u84 84),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u49 Z2543 49),(R (R Z6112 u74 74) u85 85),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3316,(R Z7095 u74 74),Z3316,Z3316⟩⟩,⟨⟨(R u94 Z713 94),Z4638,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u40 Z1823 40),(R Z5557 u38 38),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6302 u85 85),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3579,(R Z7264 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R Z965 u84 84),Z4835,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z2049 40),(R Z5722 u38 38),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u106 Z3007 106),(R (R Z6733 u74 74) u85 85),(R u106 Z3007 106),(R u106 Z3007 106)⟩,⟨Z3832,Z7604,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z147,(R Z4241 u84 84),Z147,Z147⟩,⟨Z1343,(R Z5161 u38 38),Z1343,Z1343⟩,⟨(R u106 Z2386 106),Z5860,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u94 Z3219 94),(R Z6928 u70 70),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z512,Z4522,Z512,Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5305 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2619,(R Z6167 u74 74),Z2619,Z2619⟩,⟨Z3372,(R Z7144 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z746 79),Z4714,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5598,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u127 Z2849 127),Z6448,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3633,(R Z7295 u85 85),Z3633,Z3633⟩⟩,⟨⟨(R Z993 u24 24),(R Z4859 u38 38),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R u106 Z2115 106),Z5751,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3051 127),(R Z6761 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3875,(R Z7679 u108 108),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4006,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4882,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2236 u108 108),Z5781,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3099,Z6815,Z3099,Z3099⟩⟩,⟨⟨Z258,Z4382,Z258,Z258⟩,⟨Z1395,(R (R Z5238 u38 38) u84 84),Z1395,Z1395⟩,⟨(R (R Z2501 u104 104) u108 108),Z6016,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3255 127),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4566,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u38 38) u42 42),Z5472,(R (R (R u34 (R Z1734 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1734 u33 33) 34) u38 38) u42 42)⟩,⟨Z2671,(R Z6222 u82 82),Z2671,Z2671⟩,⟨Z3467,(R Z7187 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z4775 u38 38) u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1922,Z5639,Z1922,Z1922⟩,⟨(R u49 Z2932 49),(R Z6668 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3729,(R Z7395 u118 118),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4134,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1265,(R (R Z5064 u38 38) u84 84),Z1265,Z1265⟩,⟨Z2319,(R Z5804 u38 38),Z2319,Z2319⟩,⟨(R u63 Z3128 63),(R (R Z6876 u108 108) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z349,Z4432,Z349,Z349⟩,⟨(R u76 Z1436 76),(R Z5265 u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2530 113),(R Z6088 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),(R (R Z7063 u74 74) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4602 u38 38),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1808,(R Z5542 u38 38),Z1808,Z1808⟩,⟨(R u49 Z2705 49),Z6272,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3538,(R Z7226 u82 82),Z3538,Z3538⟩⟩,⟨⟨(R Z889 u22 22),Z4820,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2025 u104 104),Z5702,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2976,(R Z6710 u118 118),Z2976,Z2976⟩,⟨Z3791,(R (R (R Z7481 u85 85) u108 108) u118 118),Z3791,Z3791⟩⟩⟩,⟨⟨⟨Z113,(R Z4194 u84 84),Z113,Z113⟩,⟨Z1302,Z5144,Z1302,Z1302⟩,⟨Z2352,Z5829,Z2352,Z2352⟩,⟨Z3183,(R (R Z6901 u70 70) u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z446 65),(R Z4480 u38 38),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z5286 u84 84),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6124 u74 74),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3321,(R Z7104 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z730 15),Z4674,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1828,Z5564,Z1828,Z1828⟩,⟨(R u63 Z2811 63),(R Z6336 u85 85),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3594,(R (R Z7281 u82 82) u118 118),Z3594,Z3594⟩⟩,⟨⟨Z972,(R Z4840 u38 38),Z972,Z972⟩,⟨(R u40 (R Z2053 u38 38) 40),Z5729,(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨Z3013,(R (R Z6743 u74 74) u108 108),Z3013,Z3013⟩,⟨Z3849,Z7627,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4318,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1363,Z5168,Z1363,Z1363⟩,⟨(R u106 Z2391 106),Z5866,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3233 63),(R (R Z6934 u70 70) u85 85),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z536 u12 12),Z4534,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5310 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),(R Z6172 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3380,(R (R Z7163 u74 74) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z751 79),Z4730,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5605,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2860,(R Z6476 u108 108),Z2860,Z2860⟩,⟨Z3641,(R Z7306 u85 85),Z3641,Z3641⟩⟩,⟨⟨Z1038,Z4864,Z1038,Z1038⟩,⟨(R u106 Z2168 106),(R Z5757 u38 38),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3062 127),Z6767,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3879,(R Z7685 u118 118),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4014 u38 38),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4895,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2241,Z5785,Z2241,Z2241⟩,⟨Z3110,(R Z6824 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z308 15),Z4400,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1401,(R Z5245 u84 84),Z1401,Z1401⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6031 u70 70) u74 74),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3259 127),(R (R (R Z7038 u74 74) u82 82) u85 85),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4574,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1765,Z5509,Z1765,Z1765⟩,⟨Z2684,(R (R Z6227 u82 82) u118 118),Z2684,Z2684⟩,⟨Z3493,(R (R Z7194 u82 82) u85 85),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z794 79),(R Z4780 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),Z5659,(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R u113 Z2946 113),(R (R Z6682 u108 108) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3739,(R (R Z7418 u85 85) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4146,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1282,(R Z5093 u38 38),Z1282,Z1282⟩,⟨Z2328,(R Z5809 u38 38),Z2328,Z2328⟩,⟨(R u127 Z3151 127),Z6882,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u40 Z368 40),Z4448,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1464,(R Z5269 u84 84),Z1464,Z1464⟩,⟨(R u113 Z2534 113),(R Z6100 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),(R (R Z7069 u74 74) u85 85),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z671,(R Z4610 u38 38),Z671,Z671⟩,⟨Z1814,Z5547,Z1814,Z1814⟩,⟨(R u49 Z2718 49),Z6282,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3543,(R Z7234 u82 82),Z3543,Z3543⟩⟩,⟨⟨Z924,Z4824,Z924,Z924⟩,⟨(R u40 Z2035 40),Z5713,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R Z2986 u42 42),(R Z6715 u70 70),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3810,Z7572,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4210 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1310 u30 30),Z5149,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2376,Z5835,Z2376,Z2376⟩,⟨(R Z3201 u30 30),(R (R Z6911 u70 70) u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z452 65),Z4498,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R Z5291 u84 84),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R (R Z6150 u74 74) u108 108),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3325,(R Z7110 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z735 15),Z4686,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u34 Z1832 34),Z5578,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u63 Z2824 63),Z6416,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3614,(R (R Z7286 u82 82) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z979,(R Z4850 u38 38),Z979,Z979⟩,⟨Z2096,Z5740,Z2096,Z2096⟩,⟨(R u63 Z3025 63),(R Z6748 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3860,(R Z7632 u118 118),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4330,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1370,Z5192,Z1370,Z1370⟩,⟨Z2401,Z5871,Z2401,Z2401⟩,⟨(R u63 Z3239 63),(R Z6968 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4541,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1606,Z5427,Z1606,Z1606⟩,⟨(R u113 Z2635 113),(R Z6182 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3415,(R Z7167 u74 74),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z755 79),Z4758,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1894 u33 33) u38 38),Z5613,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u40 Z2873 40),(R Z6583 u108 108),(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3661,Z7329,Z3661,Z3661⟩⟩,⟨⟨(R Z1048 u22 22),(R Z4868 u38 38),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R u106 (R (R Z2186 u74 74) u98 98) 106) u108 108),Z5762,(R (R u106 (R (R Z2186 u74 74) u98 98) 106) u108 108),(R (R u106 (R (R Z2186 u74 74) u98 98) 106) u108 108)⟩,⟨Z3079,(R Z6777 u118 118),Z3079,Z3079⟩,⟨Z3883,(R Z7788 u108 108),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4026,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1236,Z4899,Z1236,Z1236⟩,⟨Z2259,(R Z5790 u38 38),Z2259,Z2259⟩,⟨Z3119,Z6853,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z318 15),Z4409,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1409,(R (R Z5249 u38 38) u84 84),Z1409,Z1409⟩,⟨(R u49 Z2515 49),(R Z6040 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,(R (R Z7047 u74 74) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z632 15),Z4580,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1787 u33 33),Z5529,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2694,(R Z6236 u85 85),Z2694,Z2694⟩,⟨Z3508,(R (R (R Z7200 u82 82) u85 85) u118 118),Z3508,Z3508⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4799,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,(R Z5672 u38 38),Z1977,Z1977⟩,⟨(R u113 Z2955 113),(R Z6687 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3759,(R Z7428 u85 85),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z4156 u38 38),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1287,Z5112,Z1287,Z1287⟩,⟨Z2339,(R Z5813 u38 38),Z2339,Z2339⟩,⟨(R u127 Z3162 127),(R (R Z6888 u70 70) u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z406,Z4456,Z406,Z406⟩,⟨(R u94 Z1479 94),(R Z5275 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2539 113),(R Z6106 u74 74),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3297 127),(R (R (R Z7077 u74 74) u85 85) u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4618 u38 38),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u40 (R u34 Z1819 34) 40),(R Z5553 u38 38),(R u40 (R u34 Z1819 34) 40),(R u40 (R u34 Z1819 34) 40)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6288 u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3569,(R Z7257 u82 82),Z3569,Z3569⟩⟩,⟨⟨Z943,Z4828,Z943,Z943⟩,⟨(R u40 Z2039 40),(R Z5717 u38 38),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u106 Z2997 106),(R Z6728 u70 70),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3823,Z7577,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4222 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 Z1321 94),Z5156,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2382,Z5855,Z2382,Z2382⟩,⟨(R u94 Z3210 94),(R (R Z6916 u70 70) u82 82),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4514,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5301 u84 84),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u49 Z2597 49),(R Z6160 u74 74),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3352,(R Z7117 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z742 79),Z4694,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1836 40),Z5583,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u127 Z2840 127),Z6436,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3618,(R (R Z7290 u82 82) u118 118),Z3618,Z3618⟩⟩,⟨⟨Z986,Z4855,Z986,Z986⟩,⟨(R (R Z2108 u33 33) u42 42),Z5747,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u63 Z3037 63),(R Z6755 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3866,(R Z7658 u118 118),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4346,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1381,(R Z5225 u84 84),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5959 u74 74),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),(R Z6976 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4548,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5454,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2656,(R Z6200 u82 82),Z2656,Z2656⟩,⟨Z3427,(R (R Z7172 u74 74) u118 118),Z3427,Z3427⟩⟩,⟨⟨(R u15 Z761 15),Z4764,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1901,(R Z5617 u38 38),Z1901,Z1901⟩,⟨(R u88 Z2903 88),Z6592,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3691,Z7340,Z3691,Z3691⟩⟩,⟨⟨Z1145,(R Z4873 u38 38),Z1145,Z1145⟩,⟨Z2192,Z5766,Z2192,Z2192⟩,⟨Z3088,(R (R Z6788 u85 85) u108 108),Z3088,Z3088⟩,⟨Z3918,(R Z7796 u118 118),Z3918,Z3918⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3994,(R (R Z7848 u108 108) u118 118),(R u1 Z9 1)⟩,⟨(R u88 Z1165 88),Z4879,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2215,Z5778,Z2215,Z2215⟩,⟨Z3095,Z6809,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z238 65),Z4366,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1392,(R Z5235 u84 84),Z1392,Z1392⟩,⟨Z2454,Z5996,Z2454,Z2454⟩,⟨(R u127 Z3252 127),(R Z6981 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4558,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5469,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2667,(R (R Z6215 u82 82) u108 108),Z2667,Z2667⟩,⟨Z3462,(R Z7184 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4771 u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1918,(R Z5624 u38 38),Z1918,Z1918⟩,⟨(R u49 Z2920 49),(R Z6654 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3719,(R (R Z7390 u108 108) u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4046,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1248,(R Z5060 u84 84),Z1248,Z1248⟩,⟨Z2300,(R Z5795 u38 38),Z2300,Z2300⟩,⟨Z3124,(R Z6869 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z343 79),Z4426,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1427,(R Z5258 u84 84),Z1427,Z1427⟩,⟨(R u113 Z2527 113),(R Z6078 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),(R (R Z7053 u74 74) u85 85),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4592 u38 38),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1798,Z5538,Z1798,Z1798⟩,⟨(R Z2699 u84 84),Z6248,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3524,(R (R Z7222 u82 82) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z879,Z4816,Z879,Z879⟩,⟨Z2016,Z5683,Z2016,Z2016⟩,⟨Z2966,(R Z6704 u118 118),Z2966,Z2966⟩,⟨Z3773,(R Z7458 u85 85),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4182,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1296,Z5138,Z1296,Z1296⟩,⟨Z2347,Z5824,Z2347,Z2347⟩,⟨Z3175,(R (R Z6898 u70 70) u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z421 1),Z4470,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z5282 u38 38) u84 84),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6119 u74 74),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3317,(R Z7098 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4640,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u40 Z1824 40),(R Z5558 u38 38),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6316 u85 85),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3589,(R Z7266 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R Z966 u84 84),Z4836,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z2050 40),(R Z5723 u38 38),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u106 Z3008 106),(R Z6735 u74 74),(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3835,(R Z7623 u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z160,(R Z4242 u84 84),Z160,Z160⟩,⟨Z1357,(R Z5162 u38 38),Z1357,Z1357⟩,⟨(R u106 Z2387 106),Z5863,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u94 Z3222 94),(R Z6929 u70 70),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z524 15),Z4524,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5307 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),(R Z6168 u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3375,(R Z7146 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z747 79),Z4718,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5599 u38 38),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u127 Z2850 127),Z6460,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3635,(R Z7298 u85 85),Z3635,Z3635⟩⟩,⟨⟨(R Z995 u24 24),Z4860,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2116 106),(R Z5753 u38 38),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3056 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3876,(R (R Z7680 u108 108) u118 118),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4008,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4890,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2237 u108 108),Z5782,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3101,(R Z6816 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4384,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1396,(R Z5241 u84 84),Z1396,Z1396⟩,⟨(R (R Z2502 u104 104) u108 108),Z6020,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3256 127),(R (R Z7034 u70 70) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z4568,(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),(R Z5473 u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨Z2678,(R Z6224 u82 82),Z2678,Z2678⟩,⟨Z3488,(R (R Z7189 u82 82) u85 85),Z3488,Z3488⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4776 u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1923,Z5648,Z1923,Z1923⟩,⟨Z2935,Z6672,Z2935,Z2935⟩,⟨Z3733,Z7396,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4138,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1271,(R Z5069 u84 84),Z1271,Z1271⟩,⟨Z2321,(R Z5806 u38 38),Z2321,Z2321⟩,⟨(R u63 Z3136 63),(R Z6877 u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z353,(R Z4434 u38 38),Z353,Z353⟩,⟨(R u76 Z1439 76),(R Z5266 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2531 113),(R Z6092 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3273 63),(R Z7065 u74 74),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4604 u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1810,Z5543,Z1810,Z1810⟩,⟨(R u49 Z2706 49),(R Z6274 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3539,(R Z7229 u82 82),Z3539,Z3539⟩⟩,⟨⟨Z917,Z4821,Z917,Z917⟩,⟨(R Z2027 u104 104),(R Z5708 u38 38),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2978,(R Z6712 u118 118),Z2978,Z2978⟩,⟨Z3794,(R (R Z7482 u85 85) u108 108),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4198 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1303,Z5145,Z1303,Z1303⟩,⟨Z2358,Z5832,Z2358,Z2358⟩,⟨Z3194,(R (R Z6904 u70 70) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z447 65),Z4482,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5288 u84 84),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2548 49),(R Z6136 u74 74),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3322,(R (R Z7105 u74 74) u118 118),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z731 15),Z4676,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 (R u34 Z1829 34) 40),Z5573,(R u40 (R u34 Z1829 34) 40),(R u40 (R u34 Z1829 34) 40)⟩,⟨(R u63 Z2814 63),(R Z6340 u85 85),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3595,(R (R Z7283 u82 82) u108 108),Z3595,Z3595⟩⟩,⟨⟨Z973,Z4844,Z973,Z973⟩,⟨(R u40 (R Z2056 u38 38) 40),Z5730,(R u40 (R Z2056 u38 38) 40),(R u40 (R Z2056 u38 38) 40)⟩,⟨Z3018,(R Z6745 u74 74),Z3018,Z3018⟩,⟨Z3854,(R Z7628 u118 118),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4322,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1364,Z5169,Z1364,Z1364⟩,⟨(R u106 Z2392 106),Z5867,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3235 63),(R (R (R Z6941 u70 70) u85 85) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4536,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5311 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),(R (R Z6174 u82 82) u85 85),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3397,(R (R Z7164 u74 74) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z752 79),(R Z4751 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1871,Z5606,Z1871,Z1871⟩,⟨(R u40 Z2862 40),Z6483,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3642,Z7320,Z3642,Z3642⟩⟩,⟨⟨(R Z1044 u22 22),Z4865,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z5758 u38 38),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u127 Z3063 127),(R Z6774 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3880,Z7686,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4016 u38 38),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4896,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2247,Z5786,Z2247,Z2247⟩,⟨Z3112,Z6826,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z309 15),Z4402,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1403,(R Z5246 u84 84),Z1403,Z1403⟩,⟨(R u49 Z2509 49),(R (R Z6034 u70 70) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),(R (R Z7040 u74 74) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4576,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1783,Z5510,Z1783,Z1783⟩,⟨Z2685,(R (R Z6228 u82 82) u118 118),Z2685,Z2685⟩,⟨Z3495,(R (R Z7196 u82 82) u85 85),Z3495,Z3495⟩⟩,⟨⟨Z811,(R Z4781 u84 84),Z811,Z811⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5660,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2947 113),(R (R Z6683 u108 108) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3741,(R Z7420 u85 85),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4148,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1283,Z5105,Z1283,Z1283⟩,⟨Z2329,(R Z5810 u38 38),Z2329,Z2329⟩,⟨(R u127 Z3152 127),(R Z6883 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4450,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1469 u30 30),(R Z5271 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2536 113),(R (R Z6102 u74 74) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3293 127),(R (R Z7070 u74 74) u85 85),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z676,(R Z4612 u38 38),Z676,Z676⟩,⟨Z1815,Z5548,Z1815,Z1815⟩,⟨(R u49 Z2719 49),Z6283,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3553,(R Z7235 u82 82),Z3553,Z3553⟩⟩,⟨⟨Z925,Z4825,Z925,Z925⟩,⟨(R u40 Z2036 40),Z5714,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R Z2989 u42 42),(R Z6718 u70 70),(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3813,(R Z7573 u108 108),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4214 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1311 u30 30),Z5152,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u106 Z2379 106),Z5836,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3202 u30 30),(R (R (R Z6912 u70 70) u82 82) u108 108),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R Z455 u74 74),Z4506,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5298 u84 84),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2569 113),(R (R Z6151 u74 74) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3326,(R (R Z7113 u74 74) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z737 15),Z4688,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u34 Z1833 34),Z5579,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u63 Z2826 63),Z6428,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3615,(R Z7287 u82 82),Z3615,Z3615⟩⟩,⟨⟨Z980,Z4851,Z980,Z980⟩,⟨(R (R Z2104 u33 33) u42 42),Z5741,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R u63 Z3030 63),(R (R Z6749 u82 82) u85 85),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3861,Z7652,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z194,(R Z4334 u38 38),Z194,Z194⟩,⟨Z1371,(R Z5218 u84 84),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5872,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),(R (R Z6969 u70 70) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4542,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5433,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2636 113),(R Z6183 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3417,(R (R Z7168 u74 74) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z757 79),(R Z4759 u38 38),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1896 u33 33) u38 38),Z5614,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u40 Z2876 40),(R Z6584 u108 108),(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3668,(R Z7330 u118 118),Z3668,Z3668⟩⟩,⟨⟨Z1049,(R Z4870 u38 38),Z1049,Z1049⟩,⟨(R (R u106 (R (R Z2188 u74 74) u98 98) 106) u108 108),Z5763,(R (R u106 (R (R Z2188 u74 74) u98 98) 106) u108 108),(R (R u106 (R (R Z2188 u74 74) u98 98) 106) u108 108)⟩,⟨Z3085,Z6778,Z3085,Z3085⟩,⟨Z3884,(R Z7792 u118 118),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4030,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1239,Z4900,Z1239,Z1239⟩,⟨(R Z2263 u42 42),(R Z5791 u38 38),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z3120 u108 108),Z6855,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z320 15),Z4412,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1412,(R Z5252 u84 84),Z1412,Z1412⟩,⟨(R u49 Z2518 49),(R Z6050 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),(R (R (R Z7048 u74 74) u82 82) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4582,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1788 u33 33),Z5530,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R Z2695 u84 84),Z6242,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3510,(R (R Z7201 u82 82) u85 85),Z3510,Z3510⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4804 u38 38),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1978 40),(R Z5675 u38 38),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2956 113),Z6691,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3760,(R (R Z7429 u85 85) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4168,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1288,Z5113,Z1288,Z1288⟩,⟨Z2342,(R Z5814 u38 38),Z2342,Z2342⟩,⟨(R u127 Z3163 127),(R (R Z6889 u70 70) u74 74),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4458,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 Z1480 94),(R Z5276 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2540 113),(R Z6108 u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3298 127),(R (R Z7079 u74 74) u85 85),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4620 u38 38),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u34 Z1820 34),(R Z5554 u38 38),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2755,Z6290,Z2755,Z2755⟩,⟨Z3572,(R (R Z7260 u82 82) u108 108),Z3572,Z3572⟩⟩,⟨⟨Z960,(R Z4829 u38 38),Z960,Z960⟩,⟨(R u40 Z2040 40),(R Z5719 u38 38),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u106 Z3003 106),(R (R Z6729 u70 70) u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3828,Z7599,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4230 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1327 94),(R Z5157 u38 38),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2383,Z5856,Z2383,Z2383⟩,⟨(R u94 Z3213 94),(R Z6919 u70 70),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4516,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z5302 u84 84),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u49 Z2598 49),(R (R Z6162 u74 74) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,(R Z7137 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z743 79),Z4696,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1837 40),Z5584,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u127 Z2841 127),Z6438,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3619,(R Z7291 u82 82),Z3619,Z3619⟩⟩,⟨⟨Z990,Z4856,Z990,Z990⟩,⟨(R u106 Z2110 106),Z5748,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3045 127),(R Z6756 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3868,Z7661,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4350,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1382,(R (R Z5226 u38 38) u84 84),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5960 u74 74),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),(R (R Z6977 u70 70) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4550,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5455 u38 38),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2662,(R Z6210 u82 82),Z2662,Z2662⟩,⟨Z3452,(R (R Z7173 u82 82) u85 85),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z762 15),Z4765,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1907,(R Z5620 u38 38),Z1907,Z1907⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6596 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3697,(R Z7341 u118 118),Z3697,Z3697⟩⟩,⟨⟨(R Z1153 u24 24),(R Z4874 u38 38),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2193,Z5767,Z2193,Z2193⟩,⟨Z3091,(R Z6790 u85 85),Z3091,Z3091⟩,⟨Z3934,(R (R Z7810 u108 108) u118 118),Z3934,Z3934⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29118 ok29118)
