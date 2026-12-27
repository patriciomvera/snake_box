import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s26973 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89619861700624) (lf 8707746006181656166450) (lf 57349)) (node (lf 24741897609229) (lf 981870486713761816) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583932489) (lf 1135026961187029068) (lf 7583932489) (lf 7583932489)) (node (lf 16443662547) (lf 6936741460621285212172) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476885643) (lf 119857706909740) (lf 909830485801779260) (lf 11476885643)) (node (lf 7852040213) (lf 85767007600668) (lf 7852040213) (lf 7852040213)) (node (lf 48934106603593) (lf 1004413777510744084) (lf 48934106603593) (lf 48934106603593)) (node (lf 16846119099) (lf 1062930883167944724) (lf 16846119099) (lf 16846119099))) (node (node (lf 10000416900) (lf 136352529055820) (lf 1099008059235991656) (lf 10000416900)) (node (lf 1135012671898730652) (lf 109956800512044) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 139103053766813) (lf 1004406082405629994) (lf 139103053766813) (lf 139103053766813)) (node (lf 3187075) (lf 9002983966861419020308) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615890572) (lf 7084333429808762830864) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5973286981) (lf 9150666024534118629430) (lf 5973286981) (lf 5973286981)) (node (lf 13282160193960349040712) (lf 972888583004946506) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3227975) (lf 1098997064119549988) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597575) (lf 981874338628845584) (lf 909830483788398648) (lf 1597575)) (node (lf 11142328850567594819598) (lf 1116988373152940056) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605361344659) (lf 1117024657037197396) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982863588) (lf 882782497342423052) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 702640716170477700) (lf 900819991971561526) (lf 891820485338775620) (lf 702640716170477700)) (node (lf 8120639543) (lf 900805692481929244) (lf 8120639543) (lf 8120639543)) (node (lf 66526426767385) (lf 122607492284452) (lf 66526426767385) (lf 66526426767385)) (node (lf 141304224653533) (lf 7453286327881157722132) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10330573028832560988180) (lf 136352529055828) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953559201) (lf 1135020364117164076) (lf 12953559201) (lf 12953559201)) (node (lf 876645) (lf 1004421476105519154) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 882798990016725028) (lf 3424537) (lf 3424537))) (node (node (lf 1237135) (lf 9297978747454954586128) (lf 1237135) (lf 1237135)) (node (lf 120410416439435) (lf 105558754033728) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250155) (lf 1004423677678944344) (lf 16846250155) (lf 16846250155)) (node (lf 3440987) (lf 882808885621522470) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1613957) (lf 13086916632) (lf 108858631045176) (lf 1613957)) (node (lf 1466419) (lf 1116998268757737496) (lf 1466419) (lf 1466419)) (node (lf 51133264076869) (lf 105012756152332) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577781943) (lf 7453367388276404027404) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 1080971125435793466) (lf 9002983993249698086980) (lf 13892706439)) (node (lf 9224227824150620029098) (lf 1080949679992766492) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733439179) (lf 12818645028) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 1098959680723943444) (lf 2105595) (lf 2105595))) (node (node (lf 14698373275) (lf 864770297587499024) (lf 14698373275) (lf 14698373275)) (node (lf 97926681079912863791333380) (lf 900815588623450158) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 118760074313784) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 103358120001572) (lf 3162407) (lf 3162407))) (node (node (lf 532513) (lf 8043681215233716191248) (lf 532513) (lf 532513)) (node (lf 59928551710733) (lf 927851479636213832) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399416036) (lf 666609713215078412) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3211625) (lf 972870983906426922) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1646725) (lf 927848736091652124) (lf 1062970465587003448) (lf 1646725)) (node (lf 7852204083) (lf 981897974504865816) (lf 7852204083) (lf 7852204083)) (node (lf 12618104419557713788950) (lf 1099000914021089292) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 140754200477912) (lf 8707836057283482812428) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 12013707411) (lf 109964249694280) (lf 9002983996548232970314) (lf 12013707411)) (node (lf 4362575901) (lf 864793387331960876) (lf 4362575901) (lf 4362575901)) (node (lf 68725718605909) (lf 111063492804646) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067577) (lf 9002893894868871446548) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730843) (lf 702640712344371216) (lf 121508719730843) (lf 121508719730843)) (node (lf 113812943986823) (lf 8855301946572114755638) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852564517) (lf 1099000917242314812) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 891820483057057828) (lf 3350935) (lf 3350935))) (node (node (lf 10847144912192639614982) (lf 981863889644453904) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113813078204559) (lf 9150666034429723279432) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 891789696731217932) (lf 16040911023) (lf 16040911023)) (node (lf 3506553) (lf 8707854088174666743850) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 90119) (lf 837759150552727568) (lf 8117513246216660074546) (lf 90119)) (node (lf 59926403964941) (lf 105557411594264) (lf 59926403964941) (lf 59926403964941)) (node (lf 925769) (lf 981897974504915022) (lf 925769) (lf 925769)) (node (lf 16846315731) (lf 7969759128750899150860) (lf 16846315731) (lf 16846315731))) (node (node (lf 1155085) (lf 138549404860460) (lf 8117540273311982485564) (lf 1155085)) (node (lf 31339772796967) (lf 8855220867485170778140) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901719) (lf 1004421474092253204) (lf 8120901719) (lf 8120901719)) (node (lf 68727329235005) (lf 846758097832951828) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3691192343) (lf 963883583041880142) (lf 3691192343) (lf 3691192343)) (node (lf 516151) (lf 1117002666804314156) (lf 516151) (lf 516151)) (node (lf 138553297944732) (lf 105014769811498) (lf 138553297944732) (lf 138553297944732)) (node (lf 3293443) (lf 9003074038853966594068) (lf 3293443) (lf 3293443))) (node (node (lf 221199) (lf 8043564121643404345360) (lf 221199) (lf 221199)) (node (lf 119310502125765) (lf 8043645209526441345082) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925227) (lf 122609103339594) (lf 1925227) (lf 1925227)) (node (lf 3195211) (lf 1099008059235991588) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335443) (lf 1116999919636250640) (lf 103361072824376) (lf 1335443)) (node (lf 131403384971407) (lf 100060658843672) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089990970752647314) (lf 9298276037806919712880) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 138554908754148) (lf 972854491232010252) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 85771370446980) (lf 1080963977066709046) (lf 7969903274725300846660) (lf 85771370446980)) (node (lf 4362543129) (lf 9150485866255372320796) (lf 4362543129) (lf 4362543129)) (node (lf 16644776150) (lf 122608163455012) (lf 16644776150) (lf 16644776150)) (node (lf 139104664527037) (lf 801722104512135188) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3959660571) (lf 1135024766928781398) (lf 3959660571) (lf 3959660571)) (node (lf 565315) (lf 136347495596076) (lf 565315) (lf 565315)) (node (lf 876579) (lf 122607492726834) (lf 876579) (lf 876579)) (node (lf 3490077) (lf 990885382684229668) (lf 3490077) (lf 3490077))) (node (node (lf 1826959) (lf 7379562399781945344016) (lf 1826959) (lf 1826959)) (node (lf 1053955576127045770) (lf 1135012667535753280) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930637) (lf 1098997069152944216) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375457) (lf 1062957271447273510) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1105927) (lf 131954482479128) (lf 990902974870536248) (lf 1105927)) (node (lf 7718002739) (lf 963880277192015896) (lf 7718002739) (lf 7718002739)) (node (lf 48933972254741) (lf 1004410478438940684) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926621122665) (lf 8707745985290935238668) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1224996691971784716) (lf 105564055633984) (lf 1098986069003403332) (lf 1224996691971784716)) (node (lf 1548349) (lf 9298140883638609985564) (lf 1548349) (lf 1548349)) (node (lf 138003407855771) (lf 134153237332004) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105535) (lf 7748479269057321205780) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569877) (lf 79170474541072) (lf 51131384569877) (lf 51131384569877)) (node (lf 109964384813188) (lf 1080959575597350958) (lf 109964384813188) (lf 109964384813188)) (node (lf 1990851) (lf 129755190755384) (lf 1990851) (lf 1990851)) (node (lf 3309867) (lf 115454224302116) (lf 3309867) (lf 3309867))) (node (node (lf 105563922071696) (lf 927820693310636048) (lf 105563922071696) (lf 105563922071696)) (node (lf 7315628109) (lf 1117002666804346952) (lf 7315628109) (lf 7315628109)) (node (lf 138554573168868) (lf 6936642381429482881036) (lf 138554573168868) (lf 138554573168868)) (node (lf 3178861) (lf 7231970447087142141994) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1812045835) (lf 981874339434151964) (lf 7305793462074738245692) (lf 1812045835)) (node (lf 3422855189) (lf 119852807913496) (lf 3422855189) (lf 3422855189)) (node (lf 135804250415303) (lf 122605478920212) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615707) (lf 1062926485121990668) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013756563) (lf 1080973874818842696) (lf 1062960569982451786) (lf 12013756563)) (node (lf 68723839311901) (lf 1080966172666970156) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718605853) (lf 120959097602086) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056889) (lf 7748542319452104507412) (lf 1056889) (lf 1056889))) (node (node (lf 103914654638221) (lf 783705503087034384) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486466157489772093634) (lf 8855337975369133785142) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16443547845) (lf 1004423676336767044) (lf 16443547845) (lf 16443547845)) (node (lf 3473729) (lf 107759119400996) (lf 3473729) (lf 3473729))) (node (node (lf 90068884478223274941366282) (lf 9150548910053085855760) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978770998050958) (lf 981897974504865868) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584211049) (lf 990868890009763852) (lf 7584211049) (lf 7584211049)) (node (lf 3391869) (lf 972875381952938034) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1106053) (lf 900827137522073616) (lf 8707836078174203740210) (lf 1106053)) (node (lf 59927477723149) (lf 5637505048) (lf 59927477723149) (lf 59927477723149)) (node (lf 1728595) (lf 9298122896727891165262) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 9002776796880513089548) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 42334217805837) (lf 95668450983982) (lf 990895279094595644) (lf 42334217805837)) (node (lf 93696104730989123407757334) (lf 7084387479601361141788) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 1062972117538930708) (lf 5973385289) (lf 5973385289)) (node (lf 139105067245805) (lf 6567806583544469602324) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429642899) (lf 1117005970372755534) (lf 14429642899) (lf 14429642899)) (node (lf 1564855) (lf 117653516156972) (lf 1564855) (lf 1564855)) (node (lf 1827031) (lf 1099000916034355242) (lf 1827031) (lf 1827031)) (node (lf 3178765) (lf 108856349081636) (lf 3178765) (lf 3178765))) (node (node (lf 1319063) (lf 7084369458605781860368) (lf 1319063) (lf 1319063)) (node (lf 118760746303684) (lf 1135009369000869946) (lf 118760746303684) (lf 118760746303684)) (node (lf 7181262891) (lf 972892981051457618) (lf 7181262891) (lf 7181262891)) (node (lf 3227987) (lf 882803388063301670) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1409392645) (lf 100066497314840) (lf 909834881834975288) (lf 1409392645)) (node (lf 1974447) (lf 1116992771199516696) (lf 1974447) (lf 1974447)) (node (lf 64327403610195) (lf 860268902083624972) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147447) (lf 1098955282677432332) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301739535) (lf 864793393975787578) (lf 9002920942854914785348) (lf 5301739535)) (node (lf 1531963) (lf 963856087936237596) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 111063492804644) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131196) (lf 882786895388934164) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10537361555) (lf 1117024662070427760) (lf 10537361555) (lf 10537361555)) (node (lf 1614019) (lf 1117024657037197356) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 1099000916571226162) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 97860293378084) (lf 3440927) (lf 3440927))) (node (node (lf 2214830097) (lf 7896071233846752313360) (lf 2214830097) (lf 2214830097)) (node (lf 6241755211) (lf 9298086860234290741312) (lf 6241755211) (lf 6241755211)) (node (lf 110016824881924623630630988) (lf 1099000919389798492) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3490145) (lf 6936777505910978658346) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1171591) (lf 138551552344088) (lf 972892974139195448) (lf 1171591)) (node (lf 837769598262853778) (lf 5637767192) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327672045589) (lf 972882532268441612) (lf 64327672045589) (lf 64327672045589)) (node (lf 66527500640313) (lf 7748542315054057996300) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805715085) (lf 981890282822516800) (lf 972886378143219782) (lf 10805715085)) (node (lf 68723839311931) (lf 963865983540641836) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956933029609626) (lf 105015306240038) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056383) (lf 8707709960891962720276) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280076) (lf 1116971880478343184) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630687948871) (lf 9298122879135705120814) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315726437) (lf 1004410481660166204) (lf 7315726437) (lf 7315726437)) (node (lf 3440943) (lf 129749620293668) (lf 3440943) (lf 3440943))) (node (node (lf 417827) (lf 1080943082922934288) (lf 417827) (lf 417827)) (node (lf 51132458639373) (lf 8043708267617806041160) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 8707529812508821061644) (lf 7449731119) (lf 7449731119)) (node (lf 3342701) (lf 8707709972986590625834) (lf 3342701) (lf 3342701)))) (node (node (node (lf 5033385995) (lf 100066497314860) (lf 8117450201319434911804) (lf 5033385995)) (node (lf 4094107669) (lf 1080981565829988376) (lf 4094107669) (lf 4094107669)) (node (lf 135804116066455) (lf 1004400583371014164) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599027) (lf 801722100888141844) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220629) (lf 5637767203) (lf 8707836095766389784658) (lf 1220629)) (node (lf 68723570745373) (lf 927847081589604396) (lf 68723570745373) (lf 68723570745373)) (node (lf 8389369933) (lf 129757338239014) (lf 8389369933) (lf 8389369933)) (node (lf 1056833) (lf 9002920916466635718676) (lf 1056833) (lf 1056833))) (node (node (lf 121506572181645) (lf 79169937834000) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489704943750) (lf 100061195894838) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274535) (lf 1098986074036666436) (lf 7047274535) (lf 7047274535)) (node (lf 3178821) (lf 108858631045156) (lf 3178821) (lf 3178821))) (node (node (lf 129204361715851) (lf 9150666003643397701648) (lf 129204361715851) (lf 129204361715851)) (node (lf 7583948877) (lf 117653516222540) (lf 7583948877) (lf 7583948877)) (node (lf 140753663541484) (lf 765688905285812236) (lf 140753663541484) (lf 140753663541484)) (node (lf 3359103) (lf 7231970451485188653106) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597573) (lf 927848735286345744) (lf 1098976173398753330) (lf 1597573)) (node (lf 1433647) (lf 136347495268376) (lf 1433647) (lf 1433647)) (node (lf 50033618214931) (lf 1117010363385823316) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389566549) (lf 7969795157547918180364) (lf 8389566549) (lf 8389566549))) (node (node (lf 81000834017453136196747268) (lf 1080971124630487086) (lf 1098981670956892220) (lf 81000834017453136196747268)) (node (lf 1107989974220161174) (lf 864776895462899740) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526426865689) (lf 14965588004) (lf 66526426865689) (lf 66526426865689)) (node (lf 139105067180221) (lf 9002776801278559600660) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 963870385950048390) (lf 119857706909780) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11806492703664705601592) (lf 138546787221548) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 761889) (lf 882810542271004722) (lf 761889) (lf 761889)) (node (lf 3408145) (lf 6979633188) (lf 3408145) (lf 3408145))) (node (node (lf 1269911) (lf 7896026197850478526480) (lf 1269911) (lf 1269911)) (node (lf 50033081278475) (lf 8855337980866691924032) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726059) (lf 1062972121699680338) (lf 15906726059) (lf 15906726059)) (node (lf 3408215) (lf 107756703383590) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630683653) (lf 10939367448) (lf 107759119401016) (lf 4630683653)) (node (lf 1974465) (lf 927847081589604376) (lf 1974465) (lf 1974465)) (node (lf 51132995624981) (lf 105012756004876) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130743) (lf 846753702739410956) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892722831) (lf 927848738104918074) (lf 9002956971651933814852) (lf 13892722831)) (node (lf 103916399648923) (lf 1134992876326453276) (lf 103916399648923) (lf 103916399648923)) (node (lf 67626072694859) (lf 118760074313764) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872510601273245884) (lf 972858889278521364) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12550627475) (lf 1135043458626453624) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 9297978763947629002798) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 122608700391480) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 990889780730806308) (lf 3195173) (lf 3195173))) (node (node (lf 4362346521) (lf 9298023783451228373008) (lf 4362346521) (lf 4362346521)) (node (lf 59928551710789) (lf 1135012667535818816) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623227781164) (lf 134155384815720) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3195235) (lf 846770192461004842) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13355901063) (lf 837759151358033948) (lf 990910671452045368) (lf 13355901063)) (node (lf 8929061901273685835922) (lf 136347495530520) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 122604942589964) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284696) (lf 8707773006888699510796) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5570207763) (lf 1135012670153392192) (lf 9002956974950468698186) (lf 5570207763)) (node (lf 33539064438813) (lf 100060658843692) (lf 33539064438813) (lf 33539064438813)) (node (lf 6241869901) (lf 122608163455014) (lf 6241869901) (lf 6241869901)) (node (lf 1958111) (lf 7969876226739257507860) (lf 1958111) (lf 1958111))) (node (node (lf 103914386186389) (lf 6715317483540607893520) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217785703672605851654) (lf 7896044233139708969014) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852630117) (lf 105015977771068) (lf 7852630117) (lf 7852630117)) (node (lf 3424565) (lf 990895278289027108) (lf 3424565) (lf 3424565))) (node (node (lf 10773348923200854310916) (lf 7896134284241535614992) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5302214727) (lf 1080973869248577608) (lf 5302214727) (lf 5302214727)) (node (lf 16175194287) (lf 801717702841630732) (lf 16175194287) (lf 16175194287)) (node (lf 3252619) (lf 891806191687614506) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11476770955) (lf 10939367468) (lf 7969885255928744820796) (lf 11476770955)) (node (lf 7852204053) (lf 1117024657037197336) (lf 7852204053) (lf 7852204053)) (node (lf 9076798002144061472918) (lf 1004406080929234964) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315739) (lf 945837291111481364) (lf 16846315739) (lf 16846315739))) (node (node (lf 5704491029) (lf 119857706909772) (lf 9003002018643323879512) (lf 5704491029)) (node (lf 139101174472861) (lf 1116998268757737516) (lf 139101174472861) (lf 139101174472861)) (node (lf 51132995575837) (lf 1004400584847409194) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249018097) (lf 9002956945263654748180) (lf 17249018097) (lf 17249018097))) (node (node (lf 8117288054694580748428) (lf 1080943082922672144) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729259987013) (lf 1135007169977614390) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 1004421477447696454) (lf 16577781959) (lf 16577781959)) (node (lf 3293509) (lf 1098993765584617508) (lf 3293509) (lf 3293509))) (node (node (lf 1053937981793255562) (lf 900805692213133336) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 925775) (lf 138546787287116) (lf 925775) (lf 925775)) (node (lf 8255332435) (lf 891789696731234316) (lf 8255332435) (lf 8255332435)) (node (lf 89619861536784) (lf 9002857882564526833714) (lf 89619861536784) (lf 89619861536784)))))) (node (node (node (node (node (lf 90117) (lf 107212047745040) (lf 9002893911361545863218) (lf 90117)) (node (lf 59926403964965) (lf 1080949679992307736) (lf 59926403964965) (lf 59926403964965)) (node (lf 925773) (lf 1117024657037197388) (lf 925773) (lf 925773)) (node (lf 16443662515) (lf 7231889365801174908940) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624369291) (lf 119859854393388) (lf 7969939299124273365052) (lf 13624369291)) (node (lf 11363716799950966112276) (lf 85767544471580) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 66526426882133) (lf 945860935041040404) (lf 66526426882133) (lf 66526426882133)) (node (lf 9298289549712696230074) (lf 1098959680723779604) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85771907383428) (lf 138551552344140) (lf 85771907383428) (lf 85771907383428)) (node (lf 138551351550108) (lf 963880277192015916) (lf 138551351550108) (lf 138551351550108)) (node (lf 16913244378) (lf 1004418177033715754) (lf 16913244378) (lf 16913244378)) (node (lf 3219847) (lf 9003001981259928535060) (lf 3219847) (lf 3219847))) (node (node (lf 270363) (lf 783705505100316688) (lf 270363) (lf 270363)) (node (lf 7047028805) (lf 9298239977124063477814) (lf 7047028805) (lf 7047028805)) (node (lf 13282196222757368004680) (lf 1004421477716131914) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3293511) (lf 1062970465587003428) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204363) (lf 981891930814890000) (lf 945859281344233528) (lf 1204363)) (node (lf 11745452175) (lf 837769590141796376) (lf 11745452175) (lf 11745452175)) (node (lf 1089990970954113218) (lf 1135043453861691476) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982863588) (lf 891789696731381772) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 702640716170477700) (lf 107214598144054) (lf 8707755023276515573828) (lf 702640716170477700)) (node (lf 35737953558553) (lf 900805693018800156) (lf 35737953558553) (lf 35737953558553)) (node (lf 136903762043081) (lf 12818251812) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304224653501) (lf 7748434233061047418900) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10330573028833030774806) (lf 138549404860500) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 17248559293) (lf 117653516222508) (lf 17248559293) (lf 17248559293)) (node (lf 876647) (lf 990896933328093234) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 891806189405683748) (lf 3490073) (lf 3490073))) (node (node (lf 1564823) (lf 7084387473004291375120) (lf 1564823) (lf 1564823)) (node (lf 129206509461643) (lf 981890277923455040) (lf 129206509461643) (lf 129206509461643)) (node (lf 15772246187) (lf 122610042863704) (lf 15772246187) (lf 15772246187)) (node (lf 3539291) (lf 990895278289027110) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10000375941) (lf 117658683621400) (lf 1062958370958917688) (lf 10000375941)) (node (lf 3959873587) (lf 1135012667535654936) (lf 3959873587) (lf 3959873587)) (node (lf 64327672078421) (lf 122604942196748) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577650871) (lf 7969876222341210996748) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892968591) (lf 1135009371618508858) (lf 8707854102468317904964) (lf 13892968591)) (node (lf 9224227824150620029082) (lf 1116978477548601372) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003542139091) (lf 14966128676) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105591) (lf 7231970434992514236436) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 900799095143333904) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 8855337970971087274030) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 122610042732600) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 107756703383588) (lf 3309863) (lf 3309863))) (node (node (lf 10805813393) (lf 8855337954478412857360) (lf 10805813393) (lf 10805813393)) (node (lf 6241755205) (lf 109956800544840) (lf 6241755205) (lf 6241755205)) (node (lf 131957302051044) (lf 6272559594774731063308) (lf 131957302051044) (lf 131957302051044)) (node (lf 3228009) (lf 93465468141610) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1646737) (lf 89620667334684) (lf 1098999263142838328) (lf 1646737)) (node (lf 4094058533) (lf 1080977167783411736) (lf 4094058533) (lf 4094058533)) (node (lf 119311441748167) (lf 105013292859412) (lf 119311441748167) (lf 119311441748167)) (node (lf 140754200461528) (lf 9002983962463372509196) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 14161191059) (lf 963880282359513160) (lf 990902975675990090) (lf 14161191059)) (node (lf 8389140541) (lf 102259682132012) (lf 8389140541) (lf 8389140541)) (node (lf 51133398294557) (lf 122609103093798) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056893) (lf 7969885233938512265236) (lf 1056893) (lf 1056893))) (node (node (lf 88521223348365) (lf 8043483056850111528976) (lf 88521223348365) (lf 88521223348365)) (node (lf 127008023060679) (lf 9150449851752004452406) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 1004413780731969604) (lf 6778560549) (lf 6778560549)) (node (lf 3375425) (lf 909834881834975268) (lf 3375425) (lf 3375425))) (node (node (lf 32438747504683) (lf 1080943082922999824) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532717199) (lf 9298239987019668127816) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040714415) (lf 909804095509135372) (lf 16040714415) (lf 16040714415)) (node (lf 3539321) (lf 9003001993354556440618) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 155655) (lf 878304191582781456) (lf 9002956961756329164850) (lf 155655)) (node (lf 33538124849165) (lf 109955994976280) (lf 33538124849165) (lf 33538124849165)) (node (lf 598033) (lf 1080977167783460942) (lf 598033) (lf 598033)) (node (lf 16846315699) (lf 8117333081340843999244) (lf 16846315699) (lf 16846315699))) (node (node (lf 24740957921293) (lf 138551552344108) (lf 972880880585080892) (lf 24740957921293)) (node (lf 30239992635415) (lf 7379517370382741323804) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401625) (lf 1004423673115541524) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658288700) (lf 882786895388786708) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838675991) (lf 981897981551394894) (lf 5838675991) (lf 5838675991)) (node (lf 516143) (lf 1135017065582231596) (lf 516143) (lf 516143)) (node (lf 138553297944732) (lf 122606955855914) (lf 138553297944732) (lf 138553297944732)) (node (lf 3318163) (lf 93461307244580) (lf 3318163) (lf 3318163))) (node (node (lf 188431) (lf 8855220860888101011472) (lf 188431) (lf 188431)) (node (lf 13490512069) (lf 8855301948771138011194) (lf 13490512069) (lf 13490512069)) (node (lf 7315742795) (lf 1062972121162809418) (lf 7315742795) (lf 7315742795)) (node (lf 3244363) (lf 846770192460890150) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597587) (lf 1134996725959720976) (lf 1062952873400696888) (lf 1597587)) (node (lf 1071961176664260750) (lf 100061195714584) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206034056095482002) (lf 122609103093823) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 138555110105316) (lf 990868890009927692) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 85771571798148) (lf 1080971125167358006) (lf 8117477227315245695044) (lf 85771571798148)) (node (lf 8120705081) (lf 9298059818845317169180) (lf 8120705081) (lf 8120705081)) (node (lf 136354006221000) (lf 107764957872164) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104664395965) (lf 8707664924895688933396) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6107144219) (lf 1080983770423492698) (lf 6107144219) (lf 6107144219)) (node (lf 581699) (lf 138546787287084) (lf 581699) (lf 581699)) (node (lf 942147) (lf 1062954527366152242) (lf 942147) (lf 942147)) (node (lf 3522845) (lf 93465468026916) (lf 3522845) (lf 3522845))) (node (node (lf 8191210140627507527822) (lf 864770298393133072) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173196812426) (lf 927847081992372288) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727060930605) (lf 1099000919121363032) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408225) (lf 1062958370958917670) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4764852231) (lf 136350381572120) (lf 111057654333496) (lf 4764852231)) (node (lf 92487031319406406267060242) (lf 1080973869248479256) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 64327403610133) (lf 1004411577950584844) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528306077785) (lf 9002893890470824935436) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9731956877) (lf 927847087293972544) (lf 9003074065242245660740) (lf 9731956877)) (node (lf 4362575931) (lf 9150666010240467468316) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956933029675210) (lf 134155384815652) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056439) (lf 7969840197942238478356) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569869) (lf 963849490866044944) (lf 51131384569869) (lf 51131384569869)) (node (lf 1026930679425286276) (lf 981880382318870574) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990819) (lf 129757338239032) (lf 1990819) (lf 1990819)) (node (lf 3391789) (lf 118753161838628) (lf 3391789) (lf 3391789))) (node (node (lf 303139) (lf 79170474967056) (lf 303139) (lf 303139)) (node (lf 6241755149) (lf 1135017065582264392) (lf 6241755149) (lf 6241755149)) (node (lf 1957999) (lf 7231790286609372577804) (lf 1957999) (lf 1957999)) (node (lf 3195245) (lf 7969840210036866383914) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2885787659) (lf 981891931620196380) (lf 7453367414664683094076) (lf 2885787659)) (node (lf 7852154917) (lf 131948912214040) (lf 7852154917) (lf 7852154917)) (node (lf 119311441649815) (lf 860280997248581652) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615675) (lf 1098955282677825548) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161240211) (lf 1135017068199903304) (lf 1098989367538286666) (lf 14161240211)) (node (lf 4094009373) (lf 1135009369000722476) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 122610311200806) (lf 6241820749) (lf 6241820749)) (node (lf 8658034753) (lf 7969903248337021779988) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506840682637) (lf 819734300642869264) (lf 121506840682637) (lf 121506840682637)) (node (lf 7896134315035445444742) (lf 9150485880549023481910) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134156258156740) (lf 107764958167108) (lf 134156258156740) (lf 134156258156740)) (node (lf 3506497) (lf 1062957271447273508) (lf 3506497) (lf 3506497))) (node (node (lf 90068884532266470469812234) (lf 9298122862643030704144) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1071978770998018190) (lf 1080977167783411788) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584194665) (lf 76972793561100) (lf 7584194665) (lf 7584194665)) (node (lf 3416479) (lf 97863514652722) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 89619861962768) (lf 9002983983354093436978) (lf 1138821)) (node (lf 11068316684945203691532) (lf 117653515894808) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 50033618231379) (lf 9150666037728258162766) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389599349) (lf 801717703244398604) (lf 8389599349) (lf 8389599349))) (node (node (lf 81000833945388945089052676) (lf 107214061273134) (lf 8707854098070271393852) (lf 81000833945388945089052676)) (node (lf 135801968418967) (lf 837755298235498524) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120901717) (lf 1098983322371915796) (lf 8120901717) (lf 8120901717)) (node (lf 139105067245789) (lf 765693304271880212) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12282159239) (lf 1135020368882270286) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 119852807847980) (lf 1564847) (lf 1564847)) (node (lf 1827023) (lf 122607492333618) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 115454224154660) (lf 3244301) (lf 3244301))) (node (node (lf 1319055) (lf 7379517363785671557136) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 981886979388637242) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1004421478253002834) (lf 16040960235) (lf 16040960235)) (node (lf 3277139) (lf 1062947375842476070) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2483134469) (lf 105564055535640) (lf 945863679390810168) (lf 2483134469)) (node (lf 12953444497) (lf 1135007169977434136) (lf 12953444497) (lf 12953444497)) (node (lf 48933972369429) (lf 1004384090159480844) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130803) (lf 7231970430594467725324) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301723147) (lf 900822190994817082) (lf 7969939303522319876164) (lf 5301723147)) (node (lf 67623924949035) (lf 981870486714155036) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398278219) (lf 122609103093796) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345000124) (lf 891794094777892884) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10537361547) (lf 1135039058432458864) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 1135039055815114796) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 105015977410616) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 846774590507466788) (lf 3490079) (lf 3490079))) (node (node (lf 4362346525) (lf 8043645186436697161744) (lf 4362346525) (lf 4362346525)) (node (lf 7315497035) (lf 963875879145603136) (lf 7315497035) (lf 7315497035)) (node (lf 110016382146554406048989228) (lf 129755190755432) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3514795) (lf 8117369126630537445418) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 89620667007004) (lf 990907372917112888) (lf 1237127)) (node (lf 1089973376620322978) (lf 117653516156952) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135043605) (lf 1004421473555382284) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950812216) (lf 7969903243938975268876) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319057) (lf 1080969474624847936) (lf 9003002008747719229510) (lf 1319057)) (node (lf 4094124077) (lf 981880382318559276) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956382669815962) (lf 122607492284454) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 9002857866071852417044) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663780156267462668) (lf 1134986279256260624) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 47834057990151) (lf 9150666020136072118318) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852597349) (lf 1004418178241675324) (lf 7852597349) (lf 7852597349)) (node (lf 3506479) (lf 134148203675684) (lf 3506479) (lf 3506479))) (node (node (lf 1400995) (lf 1116971880478769168) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 8855365006862502707272) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194347) (lf 9002677717688710758412) (lf 16175194347) (lf 16175194347)) (node (lf 3285391) (lf 7305793452179133595690) (lf 3285391) (lf 3285391)))) (node (node (node (lf 5033517067) (lf 102265520603180) (lf 882808888037507132) (lf 5033517067)) (node (lf 7852236857) (lf 1117010363385823256) (lf 7852236857) (lf 7852236857)) (node (lf 9076798002144061571270) (lf 105013293023252) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599019) (lf 81367618846740) (lf 16980599019) (lf 16980599019))) (node (node (lf 1946361877) (lf 10939433036) (lf 9002984000946279481426) (lf 1946361877)) (node (lf 106115557187741) (lf 105558753935404) (lf 106115557187741) (lf 106115557187741)) (node (lf 6241755165) (lf 134153237332006) (lf 6241755165) (lf 6241755165)) (node (lf 17249050873) (lf 7969939277134040809492) (lf 17249050873) (lf 17249050873))) (node (node (lf 121508719730837) (lf 927820693310373904) (lf 121508719730837) (lf 121508719730837)) (node (lf 1646665) (lf 963870381587398710) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 1099000917779185732) (lf 7449927751) (lf 7449927751)) (node (lf 3195205) (lf 1062958370958917668) (lf 3195205) (lf 3195205))) (node (node (lf 129205167022219) (lf 9298275985030361579536) (lf 129205167022219) (lf 129205167022219)) (node (lf 5302231057) (lf 119852807913548) (lf 5302231057) (lf 5302231057)) (node (lf 1990771) (lf 76969572352012) (lf 1990771) (lf 1990771)) (node (lf 3383707) (lf 7748479285549995622450) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 89619862028304) (lf 9003074055346641010738) (lf 1138823)) (node (lf 25841409253391) (lf 138546786959384) (lf 25841409253391) (lf 25841409253391)) (node (lf 102157552558725185994768402) (lf 1135024762163740756) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676557187077582389332) (lf 801717706465624076) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 81000834017453136398098436) (lf 1135014320159031342) (lf 7748524331441874059332) (lf 81000834017453136398098436)) (node (lf 135252682399894) (lf 864776895999770652) (lf 135252682399894) (lf 135252682399894)) (node (lf 8120901705) (lf 105014769303588) (lf 8120901705) (lf 8120901705)) (node (lf 139105067049149) (lf 801722101290909716) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 48932092846101) (lf 119859854393428) (lf 48932092846101) (lf 48932092846101)) (node (lf 96718788228421268288241696) (lf 113255335444524) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 729121) (lf 1004410480989077554) (lf 729121) (lf 729121)) (node (lf 3457297) (lf 129749620146212) (lf 3457297) (lf 3457297))) (node (node (lf 1269903) (lf 8043600150440423374864) (lf 1269903) (lf 1269903)) (node (lf 99739700883462732043010058) (lf 9150485886046581620800) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943819) (lf 1098993770618060882) (lf 16040943819) (lf 16040943819)) (node (lf 3424599) (lf 118753161838630) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630814725) (lf 13086851096) (lf 1062957271447273528) (lf 4630814725)) (node (lf 1974417) (lf 105558753935384) (lf 1974417) (lf 1974417)) (node (lf 64327135158341) (lf 122604942049292) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880279) (lf 8707709956493916209164) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 107214866645050) (lf 8117540277710028996676) (lf 11745222795)) (node (lf 103916399583387) (lf 8855364982673246896156) (lf 103916399583387) (lf 103916399583387)) (node (lf 50033349713947) (lf 122610042732580) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056891) (lf 990873288056438804) (lf 1056891) (lf 1056891))) (node (node (lf 14698111123) (lf 702640708586242064) (lf 14698111123) (lf 14698111123)) (node (lf 55531042086981) (lf 837765193840148526) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925351) (lf 122608834625592) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 97863514603556) (lf 3227941) (lf 3227941))) (node (node (lf 270361) (lf 900799095412162576) (lf 270361) (lf 270361)) (node (lf 42336231399437) (lf 9150666030031676768320) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091627) (lf 1099008064269221996) (lf 139104396091627) (lf 139104396091627)) (node (lf 3228003) (lf 882798990016839722) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1187975) (lf 864780749122306076) (lf 118754235842616) (lf 1187975)) (node (lf 4094107699) (lf 138546787221528) (lf 4094107699) (lf 4094107699)) (node (lf 48934106587207) (lf 1062954524816015372) (lf 48934106587207) (lf 48934106587207)) (node (lf 140754200477940) (lf 9002920912068589207564) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5570453523) (lf 109962102145096) (lf 8117540281008563880010) (lf 5570453523)) (node (lf 68723570860077) (lf 100061195714604) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389369947) (lf 107764957872166) (lf 8389369947) (lf 8389369947)) (node (lf 1958079) (lf 8117450179329202356244) (lf 1958079) (lf 1958079))) (node (node (lf 121506572230805) (lf 7084252365015470014480) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821732469624815622) (lf 7379562420672666271798) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 122608163815484) (lf 7315693637) (lf 7315693637)) (node (lf 3424567) (lf 103361072824356) (lf 3424567) (lf 3424567))) (node (node (lf 56628003266567) (lf 8043708236831480463376) (lf 56628003266567) (lf 56628003266567)) (node (lf 5302214671) (lf 1117002666804412488) (lf 5302214671) (lf 5302214671)) (node (lf 16040943823) (lf 76969572335628) (lf 16040943823) (lf 16040943823)) (node (lf 3375481) (lf 8707755008982864412714) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13624254603) (lf 13086851116) (lf 891816087292264508) (lf 13624254603)) (node (lf 4093943829) (lf 1135043453861691416) (lf 4093943829) (lf 4093943829)) (node (lf 9076798001593970114710) (lf 882810540257738772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 972858889278357524) (lf 16846315707) (lf 16846315707))) (node (node (lf 85771907383428) (lf 119859854393420) (lf 1062968266563846232) (lf 85771907383428)) (node (lf 105565801365660) (lf 1135012667535654956) (lf 105565801365660) (lf 105565801365660)) (node (lf 68725718556701) (lf 105014769418282) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249018049) (lf 8117540251321749930004) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117414157133615939732) (lf 1116971880478507024) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5973286983) (lf 981884780365381686) (lf 5973286983) (lf 5973286983)) (node (lf 135255904018630) (lf 1004423676470984774) (lf 135255904018630) (lf 135255904018630)) (node (lf 3342661) (lf 990910671452045348) (lf 3342661) (lf 3342661))) (node (node (lf 1053944578863022218) (lf 85767007469592) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 647185) (lf 1080981565829988428) (lf 647185) (lf 647185)) (node (lf 7718199347) (lf 909804095509151756) (lf 7718199347) (lf 7718199347)) (node (lf 107212047581200) (lf 7969876243231931924530) (lf 107212047581200) (lf 107212047581200)))))) (node (node (node (node (node (lf 286725) (lf 783715955024183312) (lf 9002902918560800620594) (lf 286725)) (node (lf 33538124898317) (lf 1116978477548142616) (lf 33538124898317) (lf 33538124898317)) (node (lf 630801) (lf 1135043453861691468) (lf 630801) (lf 630801)) (node (lf 16577880275) (lf 7305676342096147333132) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624500363) (lf 131952334995500) (lf 8707809062073997606972) (lf 13624500363)) (node (lf 11363716799950563344404) (lf 1080949679992438812) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 48934106603545) (lf 1004418175557320724) (lf 48934106603545) (lf 48934106603545)) (node (lf 2072701) (lf 801722100888158228) (lf 2072701) (lf 2072701))) (node (node (lf 10470203524) (lf 113255335444515) (lf 10470203524) (lf 10470203524)) (node (lf 532543) (lf 981894675969933356) (lf 532543) (lf 532543)) (node (lf 14832844956) (lf 972882534281707562) (lf 14832844956) (lf 14832844956)) (node (lf 3252619) (lf 1062930883168501780) (lf 3252619) (lf 3252619))) (node (node (lf 270359) (lf 7600842263873569800208) (lf 270359) (lf 270359)) (node (lf 57730333745221) (lf 864793388137316410) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282196226605860044872) (lf 1004423676739420234) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3342663) (lf 129749620686884) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335435) (lf 1080953530431176720) (lf 972880879511109688) (lf 1335435)) (node (lf 16040452267) (lf 864791188308672536) (lf 16040452267) (lf 16040452267)) (node (lf 981902380672499858) (lf 9150666042126304673878) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 138555110105330) (lf 909804095509299212) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 79174300680324) (lf 927848737836482614) (lf 9002902928456405270596) (lf 79174300680324)) (node (lf 66524816023607) (lf 8043681221830785957916) (lf 66524816023607) (lf 66524816023607)) (node (lf 136354006221000) (lf 14965735460) (lf 136354006221000) (lf 136354006221000)) (node (lf 141304224522429) (lf 7969795161945964691476) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10330573028833030774804) (lf 138551552344148) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1153027620231151776) (lf 119852807913516) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 942183) (lf 1004423675128807474) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 945849385739436068) (lf 3375389) (lf 3375389))) (node (node (lf 1826967) (lf 8043618164838932889616) (lf 1826967) (lf 1826967)) (node (lf 1053962173398212802) (lf 1080969471202000960) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9224444023324234301610) (lf 1062968272133914712) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244381) (lf 103361072824358) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13221601413) (lf 117660831105048) (lf 1098987168514752568) (lf 13221601413)) (node (lf 7717969971) (lf 109956263641112) (lf 7717969971) (lf 7717969971)) (node (lf 51133264076821) (lf 860290892316508172) (lf 51133264076821) (lf 51133264076821)) (node (lf 9150697582724241866934) (lf 8117450174931155845132) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7600842263877932630150) (lf 1135014320964337722) (lf 9003002007648207601732) (lf 7600842263877932630150)) (node (lf 9224227824150619963546) (lf 1134992876326518812) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003542139083) (lf 129755190755364) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105583) (lf 7305757411287486660628) (lf 2105583) (lf 2105583))) (node (node (lf 33537050976269) (lf 79169937670160) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926681115943859833552900) (lf 927837185985052718) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 12818645048) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 108856349229092) (lf 3326247) (lf 3326247))) (node (node (lf 12953329821) (lf 9150485859658302554128) (lf 12953329821) (lf 12953329821)) (node (lf 7315497029) (lf 981894675969966152) (lf 7315497029) (lf 7315497029)) (node (lf 138554573168874) (lf 6567707499954620760076) (lf 138554573168874) (lf 138554573168874)) (node (lf 3309929) (lf 1062942977796014122) (lf 3309929) (lf 3309929)))) (node (node (node (lf 109960827551876) (lf 107212853379100) (lf 129749620686904) (lf 109960827551876)) (node (lf 4094058517) (lf 1135020364117164056) (lf 4094058517) (lf 4094058517)) (node (lf 135804250415315) (lf 122605478903828) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056315) (lf 990868890815528972) (lf 2056315) (lf 2056315))) (node (node (lf 12013723795) (lf 963880284506996808) (lf 8707854105766852788298) (lf 12013723795)) (node (lf 35738221912093) (lf 102260219002924) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725718605901) (lf 122609640030246) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067521) (lf 891794097059708948) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914654638229) (lf 8855139796094808195088) (lf 103914654638229) (lf 103914654638229)) (node (lf 127008023109831) (lf 9298023804341949300790) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443613413) (lf 1004418178778546244) (lf 16443613413) (lf 16443613413)) (node (lf 3408193) (lf 972885277557686308) (lf 3408193) (lf 3408193))) (node (node (lf 58827026571307) (lf 8043744265628499492880) (lf 58827026571307) (lf 58827026571307)) (node (lf 1071978770998051014) (lf 113255335444556) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8855513644349823500462) (lf 945832893064970252) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3187075) (lf 1062942977796407338) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 864780748316999696) (lf 8117540267814424346674) (lf 155659)) (node (lf 59927477723173) (lf 5100634136) (lf 59927477723173) (lf 59927477723173)) (node (lf 7583899665) (lf 1117005965339295822) (lf 7583899665) (lf 7583899665)) (node (lf 16309182643) (lf 765688909446594572) (lf 16309182643) (lf 16309182643))) (node (node (lf 42333143965709) (lf 878301994572759086) (lf 8707836083671761879100) (lf 42333143965709)) (node (lf 65424633258023) (lf 819740899189112860) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106505241) (lf 105013293416468) (lf 48934106505241) (lf 48934106505241)) (node (lf 114852675792889672121417788) (lf 1062930883167961108) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838921751) (lf 1080977171206242382) (lf 5838921751) (lf 5838921751)) (node (lf 1581247) (lf 113254932774956) (lf 1581247) (lf 1581247)) (node (lf 16913244316) (lf 1062972119015325738) (lf 16913244316) (lf 16913244316)) (node (lf 3326211) (lf 3758407716) (lf 3326211) (lf 3326211))) (node (node (lf 10551816850932691550222) (lf 9150368766067990708240) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 14564270279) (lf 9298023806540972556346) (lf 14564270279) (lf 14564270279)) (node (lf 7315742763) (lf 1098989372571549770) (lf 7315742763) (lf 7315742763)) (node (lf 3293515) (lf 1062942977795899430) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7158066364012550996100) (lf 1135014318145765392) (lf 1098981670956531768) (lf 7158066364012550996100)) (node (lf 1581231) (lf 963870381587218456) (lf 1581231) (lf 1581231)) (node (lf 51133264076883) (lf 122609640030271) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023543) (lf 76972793724940) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 1135007172595253302) (lf 909834883848290372) (lf 1171471)) (node (lf 8120639513) (lf 927827290380402716) (lf 8120639513) (lf 8120639513)) (node (lf 136354006221000) (lf 122608700391460) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104127525053) (lf 9002812830075578630164) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6107127819) (lf 1135026963804553306) (lf 6107127819) (lf 6107127819)) (node (lf 614467) (lf 1080981565829988396) (lf 614467) (lf 614467)) (node (lf 942115) (lf 1062972119552196658) (lf 942115) (lf 942115)) (node (lf 3359007) (lf 1062942977795899428) (lf 3359007) (lf 3359007))) (node (node (lf 1318945) (lf 7600923328666862616592) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 7896134310629814681664) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722466349) (lf 122610311299164) (lf 62129722466349) (lf 62129722466349)) (node (lf 3440993) (lf 1098999263142838310) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4764917767) (lf 136352529055768) (lf 1062960569982206008) (lf 4764917767)) (node (lf 102816619585683) (lf 1117002666804314136) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045637) (lf 1004413776973873164) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306077753) (lf 891789699013197836) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1187983) (lf 927848738507571264) (lf 7748542346939895201862) (lf 1187983)) (node (lf 35738222026797) (lf 9298239962830412316700) (lf 35738222026797) (lf 35738222026797)) (node (lf 8191345281055680184474) (lf 105014769303590) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056431) (lf 8117414150532183326740) (lf 2056431) (lf 2056431))) (node (node (lf 85835946946058649289785356) (lf 981863889643962384) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 125357547602052) (lf 1080959575597416494) (lf 125357547602052) (lf 125357547602052)) (node (lf 8929278100447367282850) (lf 134153237332024) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457325) (lf 120952453529636) (lf 3457325) (lf 3457325))) (node (node (lf 319523) (lf 963849490866470928) (lf 319523) (lf 319523)) (node (lf 7315496973) (lf 927851480038883400) (lf 7315496973) (lf 7315496973)) (node (lf 7584210991) (lf 7969660049559096819724) (lf 7584210991) (lf 7584210991)) (node (lf 3244397) (lf 8117414162626811232298) (lf 3244397) (lf 3244397)))) (node (node (node (lf 5033271307) (lf 1134996726765027356) (lf 7748515319844572790844) (lf 5033271307)) (node (lf 7852154901) (lf 136347495596056) (lf 7852154901) (lf 7852154901)) (node (lf 135804116164807) (lf 1004396185324437524) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255266907) (lf 9003074034455920082956) (lf 8255266907) (lf 8255266907))) (node (node (lf 14161436819) (lf 113260637044812) (lf 9003074068540780544074) (lf 14161436819)) (node (lf 8389107757) (lf 900825483422728236) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 12818645030) (lf 8389369941) (lf 8389369941)) (node (lf 1056881) (lf 8117477200926966628372) (lf 1056881) (lf 1056881))) (node (node (lf 121508719763613) (lf 864770297587662864) (lf 121508719763613) (lf 121508719763613)) (node (lf 8486430125394151096454) (lf 9298059833138968330294) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 122608700686404) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 1098986069003108388) (lf 3522881) (lf 3522881))) (node (node (lf 102816082649227) (lf 8855419019271705673744) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 1117005965339246668) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194349) (lf 1062926485121433612) (lf 16175194349) (lf 16175194349)) (node (lf 3506557) (lf 1062947375842525234) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204357) (lf 107212048007184) (lf 9003001997752602951730) (lf 1204357)) (node (lf 11068532865973856059428) (lf 119852807585816) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 63228026200147) (lf 981902372551442516) (lf 63228026200147) (lf 63228026200147)) (node (lf 66528306045013) (lf 6936777489418304241676) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 81000834017446539126980612) (lf 107214061338670) (lf 9003002003250161090620) (lf 81000834017446539126980612)) (node (lf 104465887019158) (lf 9297996768450533867548) (lf 104465887019158) (lf 104465887019158)) (node (lf 5973385241) (lf 1099000914557960212) (lf 5973385241) (lf 5973385241)) (node (lf 139105067245757) (lf 6936741465019331723284) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429642887) (lf 117660831105108) (lf 14429642887) (lf 14429642887)) (node (lf 1581121) (lf 131948912148524) (lf 1581121) (lf 1581121)) (node (lf 761945) (lf 860290894866645042) (lf 761945) (lf 761945)) (node (lf 3293453) (lf 118753161691172) (lf 3293453) (lf 3293453))) (node (node (lf 1564833) (lf 819734302119346192) (lf 1564833) (lf 1564833)) (node (lf 50033081294923) (lf 900825483691229248) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846266603) (lf 1004423677276291154) (lf 16846266603) (lf 16846266603)) (node (lf 3391829) (lf 1098976173398310950) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630618117) (lf 109962102112280) (lf 972885277557686328) (lf 4630618117)) (node (lf 16174669969) (lf 900825483422728216) (lf 16174669969) (lf 16174669969)) (node (lf 51132995625029) (lf 105012755988492) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130791) (lf 7969840193544191967244) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301723143) (lf 102265520750650) (lf 8117513256112264724548) (lf 5301723143)) (node (lf 94905178124558541550600218) (lf 1080949679992700956) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398278171) (lf 115461539381284) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872513899808129212) (lf 909808493555810324) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12550643867) (lf 1135039060579942512) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 819750795330633774) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 122608163455032) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 882803388063301668) (lf 3522847) (lf 3522847))) (node (node (lf 270365) (lf 8855301925681393827856) (lf 270365) (lf 270365)) (node (lf 5167996941) (lf 981890277923520576) (lf 5167996941) (lf 5167996941)) (node (lf 110016824881924623630434348) (lf 129757338239080) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3539297) (lf 8707664936990316838954) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1630343) (lf 819744752848519196) (lf 1062964968028782648) (lf 1630343)) (node (lf 1089971177395601554) (lf 119852807847960) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632852) (lf 1004423672578670604) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775554777) (lf 8117477196528920117260) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1204243) (lf 1080971125838446656) (lf 7969939306820854759498) (lf 1204243)) (node (lf 4094124061) (lf 864791188308672556) (lf 4094124061) (lf 4094124061)) (node (lf 1810525) (lf 14965735462) (lf 1810525) (lf 1810525)) (node (lf 2023647) (lf 7305793440084505690132) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736230924) (lf 702640709660016656) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 56630687883271) (lf 9298239972726016966702) (lf 56630687883271) (lf 56630687883271)) (node (lf 7047258181) (lf 972882535489667132) (lf 7047258181) (lf 7047258181)) (node (lf 3162419) (lf 882808885621522468) (lf 3162419) (lf 3162419))) (node (node (lf 1466531) (lf 1134986279256686608) (lf 1466531) (lf 1466531)) (node (lf 59929625468941) (lf 963880277192114248) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194343) (lf 76968364376076) (lf 16175194343) (lf 16175194343)) (node (lf 3482023) (lf 882798992432857130) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597722763) (lf 105564055535660) (lf 8707746011679214305340) (lf 9597722763)) (node (lf 3825508373) (lf 1135024762163740696) (lf 3825508373) (lf 3825508373)) (node (lf 8191327264458147414166) (lf 122605479067668) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599003) (lf 846758097832935444) (lf 16980599003) (lf 16980599003))) (node (node (lf 46731190542357) (lf 13086916684) (lf 9003002015344788996178) (lf 46731190542357)) (node (lf 139101174472891) (lf 981890277923356716) (lf 139101174472891) (lf 139101174472891)) (node (lf 8389369885) (lf 134155384815654) (lf 8389369885) (lf 8389369885)) (node (lf 17249050865) (lf 8117513229723985657876) (lf 17249050865) (lf 17249050865))) (node (node (lf 121508719730829) (lf 79170474704912) (lf 121508719730829) (lf 121508719730829)) (node (lf 4899528773) (lf 1080963973643862070) (lf 4899528773) (lf 4899528773)) (node (lf 6912794663) (lf 1004413780866187334) (lf 6912794663) (lf 6912794663)) (node (lf 3227973) (lf 972888576092618788) (lf 3227973) (lf 3227973))) (node (node (lf 837765199679471754) (lf 85764859985944) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 647241) (lf 131948912214092) (lf 647241) (lf 647241)) (node (lf 7852679251) (lf 846753699786440716) (lf 7852679251) (lf 7852679251)) (node (lf 3506559) (lf 7969840214434912895026) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204359) (lf 107212048072720) (lf 882808885621522488) (lf 1204359)) (node (lf 61026049810471) (lf 864786790262095896) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438002440724053245970) (lf 1080983764853276756) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028083) (lf 9002812825677532119052) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86321394720907) (lf 837769597188259894) (lf 7969885260326791331908) (lf 86321394720907)) (node (lf 4362543159) (lf 9150449837458353291292) (lf 4362543159) (lf 4362543159)) (node (lf 5973286937) (lf 122606955348004) (lf 5973286937) (lf 5973286937)) (node (lf 141304224719085) (lf 7231925398996240449556) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330573015638421454868) (lf 131954482479188) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11806492703664705601568) (lf 1080977167783411756) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1585337443753328672) (lf 1004418177570586674) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3490065) (lf 93462246801444) (lf 3490065) (lf 3490065))) (node (node (lf 1564827) (lf 8855256889685120040976) (lf 1564827) (lf 1564827)) (node (lf 99740291179273090748661770) (lf 9298059838636526469184) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943787) (lf 1099000918718709842) (lf 16040943787) (lf 16040943787)) (node (lf 3359067) (lf 6979780646) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1155205) (lf 113262784528408) (lf 1098986069003108408) (lf 1155205)) (node (lf 16174817425) (lf 963875879145439256) (lf 16174817425) (lf 16174817425)) (node (lf 46734814781461) (lf 860285394758287372) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880247) (lf 9002857861673805905932) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706443) (lf 981891933633462330) (lf 972885278631592004) (lf 13892706443)) (node (lf 138001394393259) (lf 963856087936303132) (lf 138001394393259) (lf 138001394393259)) (node (lf 12765696388745191374874) (lf 120959097602084) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1007735) (lf 81370840236052) (lf 1007735) (lf 1007735))) (node (node (lf 12550627467) (lf 79167790186512) (lf 12550627467) (lf 12550627467)) (node (lf 46734412128261) (lf 8855274920576303972398) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990887) (lf 122609103093816) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 1062947375842476068) (lf 3309861) (lf 3309861))) (node (node (lf 4362346513) (lf 7600959357463881646096) (lf 4362346513) (lf 4362346513)) (node (lf 59929625469003) (lf 9298239982621621616704) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104396091621) (lf 1099008066416705644) (lf 139104396091621) (lf 139104396091621)) (node (lf 3309923) (lf 891806189405798442) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1646727) (lf 89620667269148) (lf 1062968266563715128) (lf 1646727)) (node (lf 3825623077) (lf 113255335444504) (lf 3825623077) (lf 3825623077)) (node (lf 65426781003847) (lf 1062972117002059788) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410315284696) (lf 8117540246923703418892) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10134659219) (lf 927851487487967304) (lf 972888577166475338) (lf 10134659219)) (node (lf 68723570860061) (lf 1080963973643681836) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241869853) (lf 122608700391462) (lf 6241869853) (lf 6241869853)) (node (lf 1827007) (lf 882786897804951572) (lf 1827007) (lf 1827007))) (node (node (lf 103914386186381) (lf 702640711807500304) (lf 103914386186381) (lf 103914386186381)) (node (lf 118211393167559) (lf 864791189114060854) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315693605) (lf 1062954528037240892) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 1062952873400696868) (lf 3359035) (lf 3359035))) (node (node (lf 10847144912193109418018) (lf 8855364976076177129488) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7449731143) (lf 9150548940839411433544) (lf 7449731143) (lf 7449731143)) (node (lf 16040943791) (lf 846753699786424332) (lf 16040943791) (lf 16040943791)) (node (lf 3424633) (lf 8117540263416377835562) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11476787339) (lf 13086916652) (lf 7969903270327254335548) (lf 11476787339)) (node (lf 7852236837) (lf 837755296490553372) (lf 7852236837) (lf 7852236837)) (node (lf 1777753) (lf 1004410478975811604) (lf 1777753) (lf 1777753)) (node (lf 16846250203) (lf 990873288056274964) (lf 16846250203) (lf 16846250203))) (node (node (lf 85771907383428) (lf 131952334995532) (lf 9003074076237361938520) (lf 85771907383428)) (node (lf 138551351550138) (lf 109956263641132) (lf 138551351550138) (lf 138551351550138)) (node (lf 68725718491165) (lf 122606955462698) (lf 68725718491165) (lf 68725718491165)) (node (lf 17248952513) (lf 972858890352525332) (lf 17248952513) (lf 17248952513))) (node (node (lf 8117414157133615939724) (lf 1134986279256424464) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7047028807) (lf 1116992771199762486) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205487820872) (lf 122608834904134) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162439) (lf 118754235842596) (lf 3162439) (lf 3162439))) (node (node (lf 8633913991695749628042) (lf 927827290380009496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583948817) (lf 1117010363385823308) (lf 7583948817) (lf 7583948817)) (node (lf 16577896691) (lf 1062926485121449996) (lf 16577896691) (lf 16577896691)) (node (lf 734172510832263184) (lf 8117450195821876772914) (lf 734172510832263184) (lf 734172510832263184)))))) (node (node (node (node (node (lf 548869) (lf 878301992559493136) (lf 9002920932959310135346) (lf 548869)) (node (lf 59927477723179) (lf 100059182366744) (lf 59927477723179) (lf 59927477723179)) (node (lf 7583932433) (lf 963883575726997582) (lf 7583932433) (lf 7583932433)) (node (lf 16577880243) (lf 7748398199865981878284) (lf 16577880243) (lf 16577880243))) (node (node (lf 7453250302387237781643) (lf 136350381572140) (lf 9002956967253887303740) (lf 7453250302387237781643)) (node (lf 1499191) (lf 1134992876326191132) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 972882532805312532) (lf 5973401673) (lf 5973401673)) (node (lf 68727329366109) (lf 81367618863124) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237015) (lf 113262784577614) (lf 1237015) (lf 1237015)) (node (lf 516155) (lf 1080973869248479276) (lf 516155) (lf 516155)) (node (lf 138553297944732) (lf 1004423674591936554) (lf 138553297944732) (lf 138553297944732)) (node (lf 3285391) (lf 1098959680724336660) (lf 3285391) (lf 3285391))) (node (node (lf 221207) (lf 783705505637187600) (lf 221207) (lf 221207)) (node (lf 7047159881) (lf 864793388674187322) (lf 7047159881) (lf 7047159881)) (node (lf 13282196226605860028488) (lf 111063493050442) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3162443) (lf 134148204068900) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597579) (lf 1080971122617221136) (lf 990895278289027128) (lf 1597579)) (node (lf 16040452239) (lf 900819985864507416) (lf 16040452239) (lf 16040452239)) (node (lf 1089988771729391762) (lf 9298239996915272777818) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136355885498596) (lf 945832893065134092) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 85771571798154) (lf 107214598209590) (lf 7748542345840383574084) (lf 85771571798154)) (node (lf 66524279136281) (lf 8855337961075482624028) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564376776) (lf 105015977410596) (lf 14564376776) (lf 14564376776)) (node (lf 139104664527069) (lf 8117369114535909539860) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269787) (lf 1080981571400237142) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 131948912214060) (lf 1597507) (lf 1597507)) (node (lf 942187) (lf 105015306682418) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 972870983906312228) (lf 3391773) (lf 3391773))) (node (node (lf 1564815) (lf 9297996761853464100880) (lf 1564815) (lf 1564815)) (node (lf 981897982089117834) (lf 1116998268757835840) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941613) (lf 1062972122102333528) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 1062952873400696870) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 131952334995480) (lf 972888576092618808) (lf 13221666949)) (node (lf 3959840787) (lf 109956800512024) (lf 3959840787) (lf 3959840787)) (node (lf 64327403610181) (lf 1004406080392364044) (lf 64327403610181) (lf 64327403610181)) (node (lf 2039929) (lf 882782499758440460) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 900825489529700416) (lf 1062957271447568452) (lf 1187857)) (node (lf 9224227823600260169882) (lf 8855419025868775440412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003407855819) (lf 129757338239012) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105567) (lf 7453331363877431509012) (lf 2105567) (lf 2105567))) (node (node (lf 51129237020685) (lf 927820693310210064) (lf 51129237020685) (lf 51129237020685)) (node (lf 125357748953282) (lf 95663149383726) (lf 125357748953282) (lf 125357748953282)) (node (lf 1925283) (lf 14966128696) (lf 1925283) (lf 1925283)) (node (lf 3162411) (lf 111055640920100) (lf 3162411) (lf 3162411))) (node (node (lf 12953329809) (lf 9298059812248247402512) (lf 12953329809) (lf 12953329809)) (node (lf 5167947789) (lf 1080973869248512072) (lf 5167947789) (lf 5167947789)) (node (lf 138554371817700) (lf 666609714423037964) (lf 138554371817700) (lf 138554371817700)) (node (lf 3342697) (lf 1098971775351849002) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1138699) (lf 963877533110681628) (lf 1099008059235991608) (lf 1138699)) (node (lf 7852236851) (lf 117653516222488) (lf 7852236851) (lf 7852236851)) (node (lf 119311441748119) (lf 105013292875796) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389615731) (lf 8707854071681992327180) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161207443) (lf 1080973872671359048) (lf 9003002010946742485066) (lf 14161207443)) (node (lf 68723839311917) (lf 981886979388424236) (lf 68723839311917) (lf 68723839311917)) (node (lf 51133398229021) (lf 122610042732582) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658034801) (lf 9002902902068126203924) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506840682645) (lf 9150287701274697891856) (lf 121506840682645) (lf 121506840682645)) (node (lf 127007486173319) (lf 900819986133090358) (lf 127007486173319) (lf 127007486173319)) (node (lf 15906676933) (lf 1004421477313478724) (lf 15906676933) (lf 15906676933)) (node (lf 3440961) (lf 990899676335603748) (lf 3440961) (lf 3440961))) (node (node (lf 58827831877675) (lf 8855401004873196158992) (lf 58827831877675) (lf 58827831877675)) (node (lf 999912930287337614) (lf 963883575726948428) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1974385) (lf 972854491231846412) (lf 1974385) (lf 1974385)) (node (lf 3375485) (lf 846774590507515954) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 878307490117713936) (lf 972875383026942002) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 113254932512792) (lf 59926403915789) (lf 59926403915789)) (node (lf 925713) (lf 1135020364117213262) (lf 925713) (lf 925713)) (node (lf 2007157) (lf 8707628891700623392780) (lf 2007157) (lf 2007157))) (node (node (lf 42334217707533) (lf 900815593925050414) (lf 9002983988851651575868) (lf 42334217707533)) (node (lf 93696104730989123407855638) (lf 8855256896282189807644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882073) (lf 122605479460884) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852675792886373586534460) (lf 1098959680723795988) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12282159251) (lf 1080977173353726030) (lf 12282159251) (lf 12282159251)) (node (lf 1564859) (lf 5637767212) (lf 1564859) (lf 1564859)) (node (lf 1827035) (lf 1098983323848310826) (lf 1827035) (lf 1827035)) (node (lf 3350935) (lf 107756703236132) (lf 3350935) (lf 3350935))) (node (node (lf 1319067) (lf 9297942718657935556624) (lf 1319067) (lf 1319067)) (node (lf 14564270277) (lf 8855337977568157040698) (lf 14564270277) (lf 14564270277)) (node (lf 7449960491) (lf 1099000918181838922) (lf 7449960491) (lf 7449960491)) (node (lf 3162451) (lf 846774590507466790) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1089541) (lf 10939105304) (lf 891820483057057848) (lf 1089541)) (node (lf 1433745) (lf 1080963973643681816) (lf 1433745) (lf 1433745)) (node (lf 48933972369477) (lf 14966128703) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147479) (lf 1062926485121597452) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154255887) (lf 1135014320695902262) (lf 8707773037675025088580) (lf 3154255887)) (node (lf 66524816023577) (lf 85767544733724) (lf 66524816023577) (lf 66524816023577)) (node (lf 16644776136) (lf 122608834625572) (lf 16644776136) (lf 16644776136)) (node (lf 9445872513900345131228) (lf 846758097833099284) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107389979) (lf 1135026965952036954) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 1117010363385823276) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 1098983324385181746) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 1098971775351734308) (lf 3408159) (lf 3408159))) (node (node (lf 2214830105) (lf 864770298930003984) (lf 2214830105) (lf 2214830105)) (node (lf 5167996997) (lf 8855365002464456196160) (lf 5167996997) (lf 5167996997)) (node (lf 68726792233005) (lf 1062972122370768988) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473761) (lf 801734195918815274) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4765048839) (lf 138549404860440) (lf 1098989367538040888) (lf 4765048839)) (node (lf 133603213598867) (lf 113254932774936) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995510293) (lf 1004418175020449804) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528305946681) (lf 8707754992490189996044) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1187981) (lf 105564055699520) (lf 9002956972751445442630) (lf 1187981)) (node (lf 35738222026781) (lf 9298275991627431346204) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956933029675162) (lf 122606955348006) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056415) (lf 846758100785922068) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736280084) (lf 1080943082922508304) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 8855401021365870575662) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 134155384815672) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 6979780644) (lf 3359023) (lf 3359023))) (node (node (lf 352291) (lf 981863889644388368) (lf 352291) (lf 352291)) (node (lf 59929625468997) (lf 7896134315027861192776) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449960527) (lf 666609717644263436) (lf 7449960527) (lf 7449960527)) (node (lf 3309933) (lf 846770195413827626) (lf 3309933) (lf 3309933)))) (node (node (node (lf 5033287691) (lf 1135014318951071772) (lf 7969876248729490063420) (lf 5033287691)) (node (lf 4094107685) (lf 981902372551442456) (lf 4094107685) (lf 4094107685)) (node (lf 118211661586583) (lf 860285395295158292) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 765693303332306964) (lf 8255135803) (lf 8255135803))) (node (node (lf 7748434236364146507923) (lf 113262784528460) (lf 8117540285406610391122) (lf 7748434236364146507923)) (node (lf 8389107741) (lf 105558217064492) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 129755190755366) (lf 6241820701) (lf 6241820701)) (node (lf 8657969217) (lf 909808495569223700) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914386137229) (lf 900799095143497744) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486466154191170060422) (lf 927841584031563830) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 1062972120760156228) (lf 7047274567) (lf 7047274567)) (node (lf 3547567) (lf 972886377069330468) (lf 3547567) (lf 3547567))) (node (node (lf 129205167055019) (lf 9150566924451595370512) (lf 129205167055019) (lf 129205167055019)) (node (lf 647245) (lf 1135020364117164108) (lf 647245) (lf 647245)) (node (lf 17248952557) (lf 1098955282677268492) (lf 17248952557) (lf 17248952557)) (node (lf 3539325) (lf 1098976173398360114) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335429) (lf 927831143100301328) (lf 1062947375842918450) (lf 1335429)) (node (lf 11068532865973856010252) (lf 131948911886360) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 63228026216531) (lf 1080981565829988436) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121131093) (lf 7231925394598193938444) (lf 8121131093) (lf 8121131093))) (node (node (lf 81000834017453136398098442) (lf 1080959579020197934) (lf 1062952873401057340) (lf 81000834017453136398098442)) (node (lf 135252682399922) (lf 7379562406379015110684) (lf 135252682399922) (lf 135252682399922)) (node (lf 48933972287513) (lf 12818104356) (lf 48933972287513) (lf 48933972287513)) (node (lf 139105067180253) (lf 8707628896098669903892) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429905047) (lf 119852807913507) (lf 14429905047) (lf 14429905047)) (node (lf 11806208975238779568160) (lf 136347495530540) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1056861) (lf 1004406082942500914) (lf 1056861) (lf 1056861)) (node (lf 3326221) (lf 120952453382180) (lf 3326221) (lf 3326221))) (node (node (lf 1826977) (lf 7600878292670588829712) (lf 1826977) (lf 1826977)) (node (lf 58829979639883) (lf 900825484228100160) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726091) (lf 122609640210514) (lf 15906726091) (lf 15906726091)) (node (lf 3424597) (lf 103358120001574) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483200005) (lf 109964249595928) (lf 990899676335603768) (lf 2483200005)) (node (lf 1581201) (lf 105558217064472) (lf 1581201) (lf 1581201)) (node (lf 64327672045651) (lf 122604942032908) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130775) (lf 8117414146134136815628) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 107214866579514) (lf 8707809066472044118084) (lf 5301985295)) (node (lf 103916399648939) (lf 1116978477548535836) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398212635) (lf 122609640030244) (lf 51133398212635) (lf 51133398212635)) (node (lf 9335178535360133824700) (lf 945837291111645204) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14698127515) (lf 1135043456478969976) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 8855256906177794457646) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 107764957872184) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 972875381952888868) (lf 3178789) (lf 3178789))) (node (node (lf 2214797329) (lf 9150449830861283524624) (lf 2214797329) (lf 2214797329)) (node (lf 51132458688581) (lf 1116998268757901376) (lf 51132458688581) (lf 51132458688581)) (node (lf 110016824868412175078228012) (lf 134153237332072) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3162467) (lf 9002812842170206535722) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355835527) (lf 878301993364799516) (lf 1098993765584617528) (lf 13355835527)) (node (lf 1089973376418857106) (lf 131948912148504) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762974726248130400518164) (lf 105012756545548) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303956283609) (lf 909804097522712588) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3422724115) (lf 1116998271643877440) (lf 8117513259410799607882) (lf 3422724115)) (node (lf 8389107771) (lf 900819985864507436) (lf 8389107771) (lf 8389107771)) (node (lf 6241869909) (lf 105015977410598) (lf 6241869909) (lf 6241869909)) (node (lf 2023615) (lf 7748515297854340235284) (lf 2023615) (lf 2023615))) (node (node (lf 86322065875085) (lf 6420169578360718196752) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768226848834) (lf 837769591886659638) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047258149) (lf 1004423675799896124) (lf 7047258149) (lf 7047258149)) (node (lf 3391797) (lf 972880879511109668) (lf 3391797) (lf 3391797))) (node (node (lf 3020201989) (lf 927820693713305616) (lf 3020201989) (lf 3020201989)) (node (lf 1695823) (lf 981894675970031688) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 765688905285795852) (lf 16175194319) (lf 16175194319)) (node (lf 3277173) (lf 8707746001783609655338) (lf 3277173) (lf 3277173)))) (node (node (node (lf 10403029131) (lf 109962102112300) (lf 9002893916859104002108) (lf 10403029131)) (node (lf 7852204069) (lf 1135026961187029016) (lf 7852204069) (lf 7852204069)) (node (lf 9076798002144061571222) (lf 860290892853379092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980598971) (lf 882786895388770324) (lf 16980598971) (lf 16980598971))) (node (node (lf 5704458261) (lf 117660831105100) (lf 8707854113463434182744) (lf 5704458261)) (node (lf 139100906021021) (lf 1080969471201902636) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725718556749) (lf 860285396771553322) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249050817) (lf 8707809040083765051412) (lf 17249050817) (lf 17249050817))) (node (node (lf 6936696433977169445004) (lf 981863889644126224) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 48933166964805) (lf 1116992771199696950) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 1004418178912763974) (lf 16040911047) (lf 16040911047)) (node (lf 3260741) (lf 972892974139195428) (lf 3260741) (lf 3260741))) (node (node (lf 1053944579064422562) (lf 864776894657298456) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7583948873) (lf 136347495596108) (lf 7583948873) (lf 7583948873)) (node (lf 7852679219) (lf 882782497342275596) (lf 7852679219) (lf 7852679219)) (node (lf 3539327) (lf 846774593460338738) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335431) (lf 963877532305375248) (lf 891816085010481208) (lf 1335431)) (node (lf 11142328850567594852366) (lf 1080959575597105176) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020455122562727954) (lf 1117012562409111636) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 846753699786588172) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86321394720901) (lf 864791194952532022) (lf 8117459212916736180292) (lf 86321394720901)) (node (lf 3825655833) (lf 9298023790048298139676) (lf 3825655833) (lf 3825655833)) (node (lf 8120901657) (lf 105015306240036) (lf 8120901657) (lf 8120901657)) (node (lf 141304224719037) (lf 7305712375291212873748) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 84628054252200188107210772) (lf 136350381572180) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11806492703664705568800) (lf 1117005965339246636) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 843877) (lf 972882534818578482) (lf 843877) (lf 843877)) (node (lf 3375385) (lf 846770192460890148) (lf 3375385) (lf 3375385))) (node (node (lf 1826971) (lf 9150404794865009737744) (lf 1826971) (lf 1826971)) (node (lf 99740291233316286277107722) (lf 927847081589702720) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250187) (lf 990910678095855704) (lf 16846250187) (lf 16846250187)) (node (lf 3391835) (lf 129749620293670) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1220741) (lf 10939432984) (lf 972886377069330488) (lf 1220741)) (node (lf 131954281660560) (lf 1080969471201902616) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327135158293) (lf 1004400582834143244) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781975) (lf 7305793435686459179020) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222791) (lf 1080966176089964602) (lf 8707836088069808390212) (lf 11745222791)) (node (lf 7010609527555859234970) (lf 981870486714220572) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12765696388745191309338) (lf 122610311200804) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 14093889000144529899582) (lf 1062930883168108564) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 14698111115) (lf 819734300642705424) (lf 14698111115) (lf 14698111115)) (node (lf 97926681115943860034904130) (lf 9150449847353957941294) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892547) (lf 122609640030264) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 1098976173398310948) (lf 3326245) (lf 3326245))) (node (node (lf 270353) (lf 900799095949033488) (lf 270353) (lf 270353)) (node (lf 51132458688525) (lf 9298276011418640646208) (lf 51132458688525) (lf 51132458688525)) (node (lf 1135039063399416036) (lf 666609713080860684) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3178857) (lf 909820588183715882) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1187973) (lf 107212853313564) (lf 1098997064119550008) (lf 1187973)) (node (lf 3825623061) (lf 963883575726948376) (lf 3825623061) (lf 3825623061)) (node (lf 47834326425623) (lf 1098983321835044876) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905708437720) (lf 972854492306014220) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10403094675) (lf 109962102210632) (lf 8707836091368343273546) (lf 10403094675)) (node (lf 4362575917) (lf 1116992771199516716) (lf 4362575917) (lf 4362575917)) (node (lf 51133398294605) (lf 122608834625574) (lf 51133398294605) (lf 51133398294605)) (node (lf 9445859000902036996286) (lf 8707745989688981749780) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572230797) (lf 7600761199080276983824) (lf 121506572230797) (lf 121506572230797)) (node (lf 127007486189767) (lf 864791189650931766) (lf 127007486189767) (lf 127007486189767)) (node (lf 7852564549) (lf 1062972120223285308) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 1098981670956531748) (lf 3391803) (lf 3391803))) (node (node (lf 10847144907794593103878) (lf 9150512881256066826256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 131405532717255) (lf 8855419050058031251528) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 882782497342259212) (lf 16040911055) (lf 16040911055)) (node (lf 3449251) (lf 8707836073776157229098) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13624270987) (lf 117658683621420) (lf 8117477222917199183932) (lf 13624270987)) (node (lf 7852236821) (lf 900805692213264412) (lf 7852236821) (lf 7852236821)) (node (lf 5973401685) (lf 1004411578487455764) (lf 5973401685) (lf 5973401685)) (node (lf 16846250171) (lf 81370840072212) (lf 16846250171) (lf 16846250171))) (node (node (lf 10470203538) (lf 131954482479180) (lf 9003074078436385194076) (lf 10470203538)) (node (lf 1135012671898730652) (lf 927851479636181036) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 105181121517887267174711324) (lf 860290894329774122) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3162371) (lf 8707836061681529323540) (lf 3162371) (lf 3162371))) (node (node (lf 8117414155484147122316) (lf 6862972500923845558288) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57730333745223) (lf 8855401025763917086774) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196226605860044900) (lf 1004418179181199434) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211591) (lf 1062968266563715108) (lf 3211591) (lf 3211591))) (node (node (lf 33538124898341) (lf 963856087935844376) (lf 33538124898341) (lf 33538124898341)) (node (lf 630857) (lf 1080983764853276748) (lf 630857) (lf 630857)) (node (lf 16846332147) (lf 765688906225369100) (lf 16846332147) (lf 16846332147)) (node (lf 878287698908119056) (lf 882803390479368242) (lf 878287698908119056) (lf 878287698908119056)))))))
set_option maxRecDepth 524288 in
private def p26973 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c0f582b11f36096414381e1009e40fc1c5836f08de11b414d452b83b215ac81a856720ba3d2c8a8916720be0d242fa90510a56149c03380230a9e14dc29a842909620ecc2f5839f224a16ca2b5d16720be0d242fa90510a56149c0ec80670046153c29b85350e0a4164226914f22a60cfc3b887010f0e15ac714807b22c2411a2b5c70520b207648a783390e1615aa382d16720be0d24295852703b2008c2a79149208e021403d915b1f8238a48af83c707061c2c19f870520b945a68968770a2930ebc0ec916720be0d242fa90510a56149c03380230a9e14dc29a915322921dc4380878722c30e7c25884288ad7459c2b5514f87a20edc8b44349a29e0d2482e8f4b0ace40d40ec916720be458413e9024a2b714dc29a843b22b545868b083c71c514586009807b019e411c05583b702ea41628a7c34920ba159c81a83291e96072c0ec916720be153c8a991490ee21c043db870b1c5201ec03c90471f8216448bf470b8a9e459c82f81d90ace40d48a991490ef21c2c39e8f4b22ee008c29c8535229e3f047fc820b04d640948b08fe8a29f1de4385873d1e96159c8a5903486933d2c2d381d922ce153c0e591510ad60d24196858b229e0e2c81f83b30bd615bc2d9852f0f921f943db514f8b160ecc8a74349a08e3e6c0ec807b1c5200cc0428fc10b1a169c8b3856b22a2072c009854f0a6e15c47fc87370e021edc297832b069107668b3905f03b245e47a54349a07e0e2c1a4517f8a5e15c47cd517d82e6142a8bdc58b0b6545e629c8537050209ac75c8fe9007e03840165173807a45d28b5c58d041216ca0ecc1d91e9600cc714917322d640928bbc5671e9600ec81a5173a2ce417c13e8f4aa27b16dc3e6c7750efb1f643e641d98efa3e6c0ec9035227a3d2a8b5c05300a200446a08d4322d544ee0b4913aa2d7033c050816902ba06aa89ec05300a20074008916720be14e429a8d411a860a0413e826b1d7240947f48257056e0ae47e081ab2296059489e8e2883b307348b3905f0a9e14e429985671e9641740ec8203041a09ac8b98fc08efb3d2c00e804900aa40fc3be90350ace417439b87010f6e1d1c3a08f9b039a15bc195801122ce417c2a785390a6a0784143916b1f821634101852f0bee3fa412c82b103d601ac7149175819e02923bec73d0e161de439b87010efa15bc195916720be153c29b853506f20d6c1a184590876109c828516b80aa40fc2b78f9b0e6e1c043a08049039a077c10c85390a6607e28b3c56520ba459c7a58569206a00ec2a7916b1ff1455e8ab8746a2d745ac7a5856520ba14e42998d411a86083c101820d1c523f0481281f903f6088c15b8fe904d23ae4021816f227945ce0fd9025056e3fa28b8c2031ff145ae7a58569206a00ec194856520ba153c8b5917122a60d028b8cf4b0aca41748a88569206a00ec2a7916f8ef21c2c8b6c73d1ff145ae1dc83d322d3411c03d8e28a2cf1cf438587791e9615a481a803b0652153c8b383c50681459e2b49153206945962a78ff8a2c7190c08b8298a2c30adc12b515f84023d2a8aec7371ff1456e82884c1085145663c391578fca1dc2382c7750e0a1f348aac5eb0b65454e1c1905aa29f159c82e8f4b22a2416c2a7853100ce0cb42f5914f0b6644941ce51518406083c7e080791c51453e013801b07ae0f641b6903ea29b1e1c3f28736a29700d40e782010ac607628a4c32922923ae40118013067e0d04226803520b238a40b880fca293157c01c84530689451e321811708ed45060da818d0a3a1cb43f987a88e5f12fc0c6879f0fd61cba3f0c7230f661f82082c675099d03fe082801501fd16e603c80a0800f0ecc00345b5866a4502290c5b90a4216d28a2d13901f5450e2c583bd0b6d45062d18085075144fe2918580a27b03ec011913922770344050513981be03740d5513788e219121f4c5e307d144d628985e307d9446e1038f288d730cc41a446b78d6e1b0435c478d83aa446a003c00700061e323a2c51307d11c3e3878744a2671d0c3c1c7a70f0544c63f28786a25f0cc41a6512d8e021df2002c005000215c40ef512b8efa1f943df51238662448a894c7e50e8d1e4e3bf87888e0f1c1c3c95127800e00043e0c56f06b11c0e38187c08eff1c0c3bf478d8b160e721a5c33106951d263c68748a24b1e1c3f287c8a24715a41a6512181c2040a3c6c70b0f191c6e3f287408b931f5438d41158222045401645c58b9214cc2e24b638226043c0164a418cea04dc2674a31860a0c72315c05b00be00b2312c62b0a6a1892512ca3114820ab41508a24948328c45b1829f148128c6155829d055228c257ac495092611fc5394ae795ea0b7c1658ae709ae2b9257ad11f22420b4c26b8af4a243135c5c4511f95e60b4c5c3511da23a10b42209032a23b40d421a9050a23703843018254a093446c81b83bb2091446e1df83d120612ff652c848b17f9446609981370755445e2a9864d0c3544560c9819b02f9444e226843520ad44461c390729ff3072c0ec426784ce44448898f5f04ba3fe2133c26704e6096c1378f3ea227098413b8f32a2234444133d11304ce09f479851139ea6098c7f751119e823f9c135902ca21f40a42f5902aa21b103c4dd510b880a270a884c0450699441e0218102a20b10bc2208ef4a207440c73083d121ed440e1e983cf1cb9) (q (ReplayFast.packedGroup 6 0x14ac2db471d82821a0426842158e3a1daa109c1c10de228c43b2874b04260f3410a42179462085c3a68768a3271bc45185151a2a205428c7c07b0151461e33a84d0a2f31bfc3b847238e461daa25ec12b0cd212f289dc7070eed1fde3e987aa8feb01f404287448fe7014402981aa8fe31c2439947eb831a1eea3f4c5d707d51f962eb85f08fbf0d7423c47d981da183412b47d78022007408147d58aca45e23ccc62f0f311f0677991be8ab31ba48c343498ab20d223d9c3c123291e9e1e991928e8f19cc3a3476f8652463a3b6c32b0f810e7601e913a863f0c1418f421f8616087a0f4c1cf03d10d5e195835686b70cac1ad429186120a420f0c1cd03c107760e681dc83bf07340ef422186160882125c32d073907460e8824a86370c1418d4319860a0c6218bc305062d0d061948340867f0ca419f434586520d1220ec32f08390d66195835888370cbc20d47318ede1cc23b0c76f0ed906363d9818c8e531ecc394471d8f661c72391c7b30e45003e3b0800e8e7f1d8439f47178ec21c5a384c7a70e111c563d387148e9b1f543a647978fbe1e5a3acc7df0eb11e6e3ef879a8fa71fac3f4479f8fd61e7a3cac7eb0f291d7e3f5875e8eaf1fac3ab474b8fd61d2a3dcc7f30f711c363f9870c8f3b1fcc3ce475d8fe61d723dec7d30fad1e963ec87a48f171f643c547138fb21c4a39ac7e50e691bfe3f286fe8f1f1f943c746bf8fee1afa3ddc7f50d7d1ee63f886be8a5f1eec29747b78f7214ba39ac7b70a5d1cce3de852e831b1ccc0c647318e6a0632396c73103191c36396818c801f1c3400747098e12003a37fc6ff001d4786023912e856b0c1c15a439b865a0e6a1cfc32d073d107e197841ea20b112488251d783a6475a1a6c3310699474e28791d2a39f07048e751c7861e471a082c50f020946a618691a8a2130cc488451ab861e46aa8dac33723691e1e3788786a32316448c85161866a45828b2c33522c945de3069176a0a30cd48285149866a4522385c32b0e1529062808a4084570c4c11543ed8a260fb20fac1d303e907e60e981f883ef074c0fb44cb8a1e132a1a3c331068d0eb619a83ac874f0cd41d343a5866a0e921f3c51307cd0f9628983e487d7144c1f5429786220a5a14dc3110535108e19b8422858f0c3c16342c1861e0b0215fc30f057d07ee0e981fa84a30754128425583aa0952215c3370855109619b842486df0ccc1b7447b8a2211ea23cc51108f111de2888476852b0c4414a429986220a6212cc1d504b1094e0ea825284af075412b41fd83a607f21b8c33306e10db6199836c86d30ccc1b4436b86660daa1d4c33507510eae19a83aa88530cdc21444738a2211ca23ac51108e90c96186832489a7143c26944cf8a1e133a266c50f0999134628784d0a2330cd488c51af866e46ba8d0c1d32341451e28891468e8307543a051638622458a8efc047224547760b980fea3b7047c8ecc7ad0e431f7c390475b8fbe1d6a8ebc22300fa07e21a6c567069947562dd85bd0a99474e09f8104817f02fc05d802ca3a345448e0434386520d0a8e7c6f10a39457e201915e9de73bcc218844b088e3b5a779cef3087e10ec76c4ef39de6114c8594427866e109a8e6c2e509de46da8e5c43f21691e6637491c908261e743cf87f30fd61ea43cc9187030a1182395c6e9092613bc8e081b50f6a053c3b7872aa36f07048db51c9825e19bc25ec4130979471e33b82c0a38b17542e9854ca3871eb43eec7df0fb947060da84ef0a3946fe77090c1086642e28decf03218a10f487a51bb8d861b2c35744278c1a109a8dccc951b3a10f46b950879da6421c21e9076884f03b421351b78de2147481f8a3085870c3c16151b581c610a28d9c433087a32ec1c78caca363144425451af8a1e144421151ad866e038c21351ab8cee0b0a3a3c6f50e8d46a637b8324a34f0cdc21350a5a14a0f6485842c5861e0b128d2c30f0cee0b128d1c13502f946862d1808503f5467e2aa8582a33b17842ee854c83d7073c03581eaa2af08248ab519ba336467472283b91ccd46768cd919d076e39228cec3bd2337396472a83cf1c8146661e583c7076a42aa8cbc6cb0d8219828cac3bf0776430a8c9c035231d46460e7807303d5463e2ad8344a2af0f4c2ad858d0652073c035803503d6455c1a247798f4e1de28c6c5650d52188a8c5c6ab0c49462607c814ea30f124c28e51858dee1ad28c1c5cd061602bc10f431d8dc60c140e082e7063946068a786f30dbd45fe19985130a220dc23aac7e50ea945e62a6861d0b7d45de076842a851f0c24147516788fe122c5284787860a1e1a8b2c07b074d458609b8133074d457e20783f91391456e3b1874f8fe61d3a8a8c7ab0e4f1fac393514f8ce619c42a640ab89ba2c4a053c0a7002602aa8a4c07b0751449633a85010d690fa628980c307d1414603d83aaa07f1dac3d8c7b30f611e1e0e0831e8e8f174c36f47418c1a03b412a41818bfa153431a862682ff05fc0c781808e1715d4027835a8e0b038438041d983b2416a380c0430cc705bc07d465f8cee1b7a2b5c6630d86197a296c6f50d5d14ae3be873a86931a1c1ea85b683b3459c82f85390a6e14d42988d4103b2006c011806706921494293852d0bea17dc8288fe90ad640d42b38f4b20ba45442959047010a01ec7e08e290066459439b87010e82) (ReplayFast.packedGroup 6 0x6c0524c83861e0c4413a82530c06353262fc3450f9a16ca59dc2a7055e2d7a258c311061e492a0f3c53525ad0796187831124964bec670830f062207946418c3103ce10ec64b8c9283cf00ec61c857107060d0c3b9870325ee16020f2d2fb00760ca461c857119c20734187831106260a04128825301aa008c2f985430c0607f462f8d0f1b3610f42588ff907060d0c3b8873503ca079c59d44b1865230e40e687370f1e1cd420f858d0b2212c46dd92bb1b194bee120830f0622492c6b8828118f54be602a8064a5ef179c189830d019e08fa97ac20f1ff10d262c68348a5e712cc1cf52f187060d02295c52b0b654bbe2b785eb25dd450e04c84e922854bbe1be85809b0f19442c14d0987b2092a3c9c58d0b1634249648d86800f0f640038793224d4a9e36d86c9254d4bb62b78580a5d715442b7837d0bd616048fa85b2a5d31e4c12552e7854625aa972cb5b054e2e6a971c53b0b8d35ae6b585570aaa32aa6b5cd6b0ac63302970c5e70b8515fe381857ea5bf159431085430b7d4b76298853b0b854b6e3f0811ea5b3165c8a452d78a86171a96ac5650d4e1882969c5430c454b46008801d02014b3e35486289ae30c3c1888d71192e3462966c06b01294b2e3818580a5930c3c18992c78b4602140fe52c5876616ca5fec58d0e6903ae5fe80eb14a54b0e2c8824aa583296495fd2bf16ed2ff622c848917f94afe15182a7174d27a64f4848b12a14af649f82a512814aee2cb9050a5730e2c1a3518f808605c48c752b78e6e1cf439d91310e2a1df4125809507fa16ca95ac06d0e7a1c5404c52b380aa0dba957c6ab0cc2188294bc175061e0c34679c6ab060133be020834c99db15a48844ce985ba2b82670c30f062203b430682588ea71ca43a94cdb97760a9c5b04cd7861e0c4c9574cd1861e0c4c8fe4ccd82de0bea64bc60304a530e661c8c9698cf01ac04c4c39a52e3344134826304d6319c66b8cf319de33b42ab80ff02de30e40198ff9199a1c4c39d4ccd861e0c4c0a1817302de33a461c8cdb0132019c035806d199a33842d181fc99b70f448ef8cda99df4a5c668826b19e6098c66b826918ce0c3c18682fb05fa05bc3548ceea20f05c488352b1861e0c3417e52af80f207d2956c569068d4aae32d929d0cc14aa61bc856f233d4a9e2f892a586260c3411f52a38bf6036c20e52a1807e4a7e0718100a53b15a494dc38f068d4a6636486d70cb54a5e187831104a6492c3018c67050233ca677ccef041e30e2904c6012369118624784608c17182c90452958cd61a32949c3d31db14a461c2919ea51f050434084ce8fef1b8c3fb51ff85e2078c8ff4461821618bc23052858ac60d0a8a8d1510a390a4615381090c620a42880d28520ca193c88052858c9619448334bdda50a29b42488a4c890f2f7424e8486a51b045c23d528b8376048a5eed28b17ba127c524528b8912122c52644878936121c53952898c5e194a872d19b0f6642ac1e990e481d7127c5fe40e781d6039c0d54a7594f6122453a50dfa1be39841dd90be959313c427984d91591440e88190baa50f127424a8bdaa50b126c2498a46a50713c427984eb15892dce084810b16e5277e20283ef13bd4a0618781350355488e06085d7244549fe09a82c4a4fb13b493dc495236d49e637685ab0cd2136c3465277838a46a2917c1f90bb648ba609d27713e20fec6095277881e0fe44ef52758bc6030c1f55267a4ce2cc28f2c2cd03c64792939c3e90186178c8d0822aa4e3059489c5193a496099a3afc04702010ad60e081e3059a19bc0979193056a1d7c3b2526fa4c2300a936c07922b549ae11f9269838a0be48d45267881e25ea91ed23d0681456e2cc81f8843f456c10f521385ee484a932c1c12325498e1358fc6937b0fbc20283ff1379498620184091791497e92f89f10806274a8d5c1352355497e202840f180549763018626a4b704ac2719188a4b3066c8eb82c4a4af00f40505251a4a204ec12852518e824944129414f81e606bc0a752558cd21a32929c4f509e22ada928c60b099d493e01f8064a49b043c14a524789da06ec923524b81c20942924c11708f1491e24a87f78a3a1fdc34544cd866e0cd4266524589a2066c3a2472d8e421cb2921c19b09a1490604a923f8e2e1dea91ec58324771c0c3b95239808a0d32905c30f241548de01f87f3005948d63fb851ca467010435c52318e421d9c18f522f8b461d128ecc57906dd47060da849501ea47648e0522d845e07e2915c0e1245300fc08052278a66150c313522584761712911c36107d5488636685f08f3f1e7c3d5521f9462054490ec7290ed5181e3038644826304c4099862aa43704c4099802ca43304240915217826e05f290ac6012359484e09a91a4a3b3476409252118d861b2c35a520f8e2e1f42906c63b0dbd482e33d82c32413181c36f52078ba2087a902c7030e71480e2d081fc8cff19fc16252018d9611da3b4c2e90ed147fe094866b056947f62cc81f6a3f715a41a551f994621a343e98764a3ef078c15a51f58e061f2a8f9c66f072a12fa8f8c31b0e46048a8f7cb63053547b634084d2a3d7143426851e98086028a127c67b0272093c16351e78f3a1c928f2c12f0cde0ad28f1ce09041e3f7a8dfc24d052917662ec85f0a32b159c1a34215842a28c23b4c6e514611d3609b84d08e97))) (q (q (ReplayFast.packedGroup 6 0x145c685858f0f754d36287851309760e946c45349809e15d41ac4399a62e0e349a443518a1e144c1a983510dfe1cd403383990b120eb46c4534b9b460e5436385110daa122c24f866118314d261ca8511094e2f542458da2a62f14441b99317094e368a9a3c045069a4c6a9a1c51126854d163c58c76a6870e3c253406f8076330a007c06f0096092c294800ea683476c28e47078772162c3c887070f161ddc1cf80030edd4cfe02a917ea6371b3c363850f0a0614140ba86b0a3c3144428991e0a62f28541bb8d7ca5c714c497153138a1e4cb28f0c05507160daa6dcc56723c129de1dd834494d3141498d8176869308241a44a618a1e144c04285a30759297e301825694ab1aac2834a158a22144c98b4395872a1a1450a850f0a050e561ca8a1514be14442878a6114aa29442098d97235e109c21286011a52323c1368db894c3143c28185051b6a1b3c3638a611ada298c6c483c118b205d467686b094c7143c28983a7074a004c299912e94c34c4c1dc8d8894031b6436385f1140229761f783f914ad280628980b5949e100c53140b3816602d437f49fd8f7a186a1cac50f0a260e5453083ef14a90e5698f8d89072a297c28984251402104c6cb43958a1e144c98f8d8913fa29dc532839514b527f6647931f1b12285428785130d4e1ab46dc89fd247235b42298a69140329441ca8a5c93fb356c6478197033e143c2898c5902ee05144fd8a01072a27f299ec2b705f94cee288850f26514cde15b82fa999b00ec666533587a20d12990c0e10201285650a8a1b9b724c846a34a159a8e36b42879335266e330c137827504ba356c6478d2902de180c0708c5904ae0adc6858201142a136c50d53398c0618a299bccc3266e351a99acd47266a330c99bc27501fe323a99acd47266a356c1378cc2a66b351c6d6850f0d5236d4999816f18b2330c1078a1509ae2842999d333191d44f6287851322ca0e942da83a7263e31642c4853b1a16006c6da917f041235f4195855b262644f43d340b7816e481a999c27519854c8613b8cc294bf14442898a5f26420fec11d894aa64b0e3498a53218a22144c52f83f914e1087e05b85d1043d4c4e287851322ca4c7c62c83d31b6927662888513262627341f789d8a627144428983fb080a2f9a630c453087a36e49978d96989731646308c532626318462993252642312c62c5321885e1094627531981c610aa625cc4b0aaa4c643e2877926420d0a992cc5918c24c92998c5e70b814c96619803918961554629844906861dcc381931918a64c4e3288c4298c33164625855518c230cc01c93312649318662c8c612626065c0cf850f01fe05f4996c6a70a0531862128c4f18b2312c2aa851118c24c8421d8343265a1dca212c5110a1e1092992d32506854cc6229843d18c2313c997c601235d4cb6381932b263110960718424a657191c2545329866e45da993c6ad22f94c4e9898c4b264215541a093258ee61c0c98c93238c8e46c2990c03b186d4c4e98f93132636315298fc50f0a264c762cb83a4a637143c356850298971444289837306f24c5462553198aaa144428992a9189630ec2b88583262f0dcc98ac05506d54c4e1db83d118991a3e371868ea6231a040a082c4a3f31b9433491f898bf162c2ad8c5ea38713b430885592386194a987c6f90cc1197e37a865ea61b48ec2c0530b870a15546c349e9893e27a20efc04f03bd4bce03683bf25e54ade036858b256d4c162cc9304a2db1c548b65309856e4682983c6d30be1002e20e800b06b54c0610792c4a5c316649704411882213549805305856e07ea981c67509954c0626584b3077e2fca97fc4b317e54bf62cc85c6a5f716642e152e1a5c2160297bc5571ff14bbe2cb83a8a5af127c52852d38b460eaa962c55125de4a369028ff8a2ab0f348aa521f80da0f0404a513b895e348c37c86de9b77140c09b850c9ad7140c2868d2b826e134a691c4af0c6e129a67bc58b0bd64b12679c2b704ad31de036858b18ed142e34281430a1533862c6820903d5332633b86b098ef0f041254c7387a60d02637c643251931ae02a8370987b30f412e8c40986344ec1a24b57861e0c340b98cf295b71b740f28adb1a3209a463d4adb98ee1b740f28adb187a09a46184adb861e0c3456d8b5718de113c2298d23199234ba5abc26904ba31ca59ac1b3243d2b6e66b8adb19ee09a46354adb966a2b6c63782811a5d2cd656d826b04d2324a56dcb3518de30e456d828918e52cd667082691a552b6e187831106262d5c59a81e315b534ae187830d1a561aa417e4d15807a02a2641c0db19053386101929704d2158c01d8d23079e33368b78344999305d46794c838bf6107a63bc6dd03ca320c68a826918ed32f63538cb58aca18a2641c6dd03ca320a658c565193f165c2e34c8384c609ec63747e38ec21f8a36ec1e50dba328a631c6eb0ca61f8c3b0831e97271bac18f4b4b85d22baa592c53325a51b7664f8c350dba318c187830d04b6333465346dd84be327a0f2c1e5186a3384187831106260c34128924b04a6008c2a1860303fa326c64182fd196a32ac631843d0da20c3c36e86c906260c3417d8175148232f435792bb196212cc5c98b4b03c62c92641ccc918c609fc65341e59ad612c40f28c8d0502320a6cdc015004602926c6c58d0b65353601e8d0f80ca) (ReplayFast.packedGroup 6 0x4b4037804b0166109499185110a1e0d446d58d9d085a12ea1a8c00f0c96364c21b8516816712fc2128d7f1b1e10dc36786c707964a6c2b386af1b161a1c5fc404b825a01bc0078351084a10441948555006a0f4402580b31afe363c21a85f5068a1dc420c8735039632ca20cc57119c502ce1e88035001e155403680b307a200d421a92f322b20d12059c00f0aaa10946ce844d0d7e0d146bb877122623422026c6472551012e096806f06a210441e88035001e1554194842508fa143c2898527016630b46bf8d9d089a0d143b8877b0eee1c5c3de86bf1aee0de420c804b009a0f645f48a4f096e136c28c870d222e1c7c0914419884a1afc6bb912d1afe01b429486ff0eda035438940b380de1cbc6c78c2b025a0d4420883d1006a003c2aa8435068a1ddc3de87710f1e44b429485270a460ca420f866d096a1afc6ba83790e5a173c005841908ba117c05984db0c3619243dd85190319002e293852300151cb635f8d75185611f4289835706b2117c0258a4f0a321cb408e46bf8a22144c992441f87a200d42aa8435068a1dec38b87710f1e143c289841f001a035435f8be88e5f149c037812d082210d41e88035001e15541a287710f1e12cc20f80d5226201b41cd877b0e2e1c4e03686bf807e03ec2b9c14307f6024a208c00f1ac635cc208864d1a7114962b88cdc882335cc2128d65086e12cc36386d50cb60e5a1a8c12d00de003c36386d50cb20d446b18d731ace192c2218397096610946b243978a1e307a1a8c6d500de1b1c32c812d001e14941a8864d0c96350a1a8c0350aaa104499a87730e060e5c1a84525801e14942b88cf48a4b003c6d580350aaa104499a87730e061b54363865906a219446a744bb8966122460a4411889a11046d54397806a155428785250ae233d42269335183e1ddc26d89fc86a30d446c78dab088210942878d9d072b12cc60f4351806a155436786c70a1e113499a87770f7a0e5460f84db09ba186c6118ac30be617dc2fa86b305ee0d4468e4395889a1554288850f066e45dc071842b0be6150c29a861b0d0a1a1c1cb826b1a5a0e5469043978aaa331c65d8395870a4cc42be412d80de04b21a9c51106e612b2096c12d006632fa096cdb1084a36542fa800f0aa636140368395025a36e46b4843b07761444287851317e22fcc5f2834508320e5c1a98770872b10946ca800f0db21b1c288850f1b5e0f042f885eb17fe2fec2098bf4825b072c65f406f801e12ec8ef812d00de0e546b443998d52355a1a9d131065a0d4c1254395877600d40078555265e3654036832d0a22143c289839917e22fcc5f288f1068a105c20c83970ee20d4e37f873500920d4c1ca439987320eec9978d950a22143c589841316210e6665f820f0402082c6d78d071aae15942b9406f825a01b499786cf077e1afc2aa803508220e641c183410ef61dd438b806f1b3215942778099196e08041058d031aa615ce35492fc87330efc9978089073215cc6cc4411886a104235fc3bf265e02243678197033e143c6b284b3082213b42778c01156605f43548d6f1626083c65645f98b321702096d32f011235fc6c28d6307a210d40968d8b0ae7065c0cf850f17e6136c26e8bf90ae62aba096d32f1afe36146b1843507a204b4587406f8f161c4c037458fa3c235ea2b9c6a902f9145e259850f0a26302428a83d923c235e225fcd830a2a361225dcc8119164cbc64286cf08224cbc6428435085a31f494e8c88897300cc7fc43dd8966320a1ccc3d5006a0d143b8877b0eea44c438b806f8efa01ba1cac56d22fe35ea1aac60306a3038412b412d841e32ca037c06d0b164bcc1cf806f041e32da037c06d228501a6633923f0edd003e1ca80691b46286c0078d6d265e365c5318d8900de47846be406f88b60f640374071893e14442458c1880df14442898495180d01a60078d6d253a286a007ca1b265e365c287800f18c210d46478dad00d2356c355917c80d3330c1378d46801f01a4037800e80d3158c661400fa62e286c9978d9706861dec39f8d47001e035406c80db191e34a430182570202010c62c8cc3229609bc68582b71ab5003e9a5931706861dc41cc8d7d1436144423e878f265e365c197850f0a26003c6048917182a107c05983530bf21bfc038806914364cbc6cb850f0a22305422e83950216144c60481bb185e1cc41ee85170d7d01c61ca850f0a2230540858513181206ec61780690e621ed48e783fb07f22ed44f0823d183901a6287851300d201c462c91651b11003e9a5931706861dc41cc8d7d14364cbc6cb850f001e04b425a84bb1b5a362489e86850a0504b66a383d9072a06ec3c7912d14364cbc6cb832f185e36245308d0b039e02cc096841d0a4a17cc2fd835b1a520d442fc804d0e5d0d4628884db09ba306c55e921304ae0384999412d865e105c1a8400fa6964c5c1a18771073235f41ca8a1b0a2211f43ba877d226244b43bd932f1b2e0cbc2878513180e2414085845d06aa1bfc1ac80670a4615cc00783a71b11003e09683950376286c9978d97065e30bc1d784b90966003c6d6873126261afc6da86ed0dc616c21aaca1b265e365c2898511180e117420b8395021624140dd832f185e012c1aa87350b124d34398818d0f6a1e8c25f84b30b1636b428e8db50dc61a9c60744bf8cda30bc6c484bf14c2)) (q (ReplayFast.packedGroup 6 0x1e40fd81f904320adc638824503b914862ab91708a33143c289807b0759145e2c5858d19022984636450b86e6117463e84b5808a0d2a04cc09918ca012c619800f096a33b463e44bf8a1e144c8b244b58a1e144c25a84bba2ca320225bc2b718f112d60e58557072a0cbc01d83b906821dc439a85f30ee61c0c8cf86470c4d106629787330efa1de42d88611067d0f6e288850f0bea17dc642932918e10d4e0e7855117f90d16154811f0e460c6a033c4191599012e025931f00cd07ae011801301f9024e1fd8b2080cf024c0338c6481334cbc642409383d6019c025800f012632fc04c8515197502660078a61193a024c65f8099268632b204cc3d50b1a08240358551065200d41a28ccb084a32dc21a87a722ae1dc43bd877505621e3c38b877d06aa02642db8ca109d2320a049ca61193a298c65683d3006a1544978858d041201ac1e9803501250d261c2929124760d021a2c329089a0d243e687a683d7331c033c04b001e0d1403383db19220d4c0f584251b310d4e2b88cf083d7143c28981cb0aae29841a984b503d616241d244b594c20d4c019855722b907ae19791290e6a07ac2fd85f5056234b41aa8dbc88bb28541bc8c7e87b7012c1a283db00cd106626e8c2687b7003c2c68a6106a6155c8aa80330aae12d2033c04b14c20d146368a6100660d4c686800f07b6106422e8d0700ce155c2f584f50a4212d63e8873f25e9117628785048833143c1ea85051a0d019e01985570a1e144c03343db8066155c530850f0a26050c1ed81731a0e0f54033cff90e7a1cec38a877d0132019c1d6858922a90f6e53086cf033e0b14680827d04c634441aa8cf886a7083c1008d0c868b4c7c025409587b24d22049c50f08b901be3e4913118ed012e025806f01260d141ed83530782162c0368095001e154428784190d0a16dc3e787150132050c2824419809601bc049834507b6003c2a8809506a601b41e0850f0a0e050c04c87170fa233da1a9c095001e0f6c2a88cb306a64bd40078419084a35fc2a886d90d8e144439e87390ef21c0c01f84b51ac647842b4929d1aea0d2c6c185f106e6116c2f58a710afa126460b44b58aa20f4c978445d8ef61dd438b877d0132142c2db4095806632cc019803507b6003c04a8cac87b7069436a8d4b198e0a6c1ed878d04ba34b220fc55525e10d16049804b00de0d148ee8d5f0416331a20ac1730a1e29521edcd4b04ee36f21a2c20f1966082410883c10126012c26a800f0db21b1c28885130bd617c45fd8beb07b60fec4e88a01021606ec245811d236e1c7c5d2874f0466481c5a44095a3c232bc003c37d000d024e037804b1b72025404980330689024e2879327083e11742128cb7001e36e420a8ca9040a327425a809319961ddc21d85f50f7a12dc176861a896f191c32591b1197512d62cc86cf033e1a9c2b284110b820b0c11881f688bb4c4c22e445f8ae2160222ec20b0a1e11749938d6088bb117413b8d3488bb143c993441f9b72143c656820b264e354220ac5570aaa32b21a2c03519590256025806f068a003c9898db9084a02521cdc59903f50d16212850f265a00cc00785571b720d141cd8d72868b00cc00785571b720d141cdd16f01250d161cd8db904d6346a049c345012635fc21d8d8e8127003c36385110daa0eec04983410cb20dcc2534345878e0d121cdc411267636e4007839b012b144c6568ccb196e32cc2aa8035087601b41dd8a7716361dec38b83fb01290e6e2088db9073510463018cbc8737003c2ab80331ff21cf43bc933b0d8e1b5432d841101260d4e69e82771b1d024e1dd839b06820d4c04944119ae609dc69c439b87760e141a0412d83821bc418f903f239d024e6b38d831b56364c21d8a7680df003c640806f012631f42aa803507760de41a08771225a0f649a48c688167065c0cf850f14d1024e00783b507b20df4288851317ce2f041c78c8908fe2f92037cc7f025a012c640806f18fe31a40e6806d065a003c1ca8555006a0eec50a83410ef2024c648858b07361ccc34285f3235e321420a80b2812700d42aa8a1506821dcc381877b0e2e0e5428785810822141c0a1840f0125104650a8555006a0d043b98703072a160c32386a7192a192c8d88c8887371dd43be83bb0aaa162c1cbc5eb0b6102ce0258c81001e0eec01a8555068a1dc4898806d04961dec38b850f0ae61422037cc7f032e067c044806f02ee478463e86c70daa1afc02a80b322fe3254298853d255d01be63f806f025b478463e406f801e1044644806d0aaa00d41dd838506821dc4898839f0b1601bc64840b380da0eec01a800f0aaa32241c283410ee244c41cd87730e060e5432583f90af901be644800f0d8e1b5428785070d4e325432c864b088e307a025c089001e065c0cf806f0096322c6408179016604b41cb84118d7e31fa1cbcc95191631f42268553006a4cd43b89131077e01b41cb83d907350e5e288850f0966321419b917706a30d4463843958ae231a21a8c26118e904b664a8c8b18fa113400786c70daa143c64486590c9604b460f40b3992a003c36386d50166322432c864b08860e5c096c4dd158502ce0598c8509660e3c09691e118fd04b6287851306fa0f645e840b3a35e14d494d404b80de04b402580b306a24d0c21286c70daa196428a850f1b56364c21b839486a3) (ReplayFast.packedGroup 6 0x4a1a097c12f23e512f627184bc8f23158c3c841e9841207a23ddc11305351da60d987688f4f0ca43d347b78de20c623d2c0b90fd11e8e2878a408f2300ec1a0478b86fa0e0c7b0477783aa074c3bac2fd06061dbe09a82c683d301ac2c681e88e6713041d547318c864922397c49323850a3e318828e8e5b04dc267471580b20daa389c199032205e2343c40b08120fd44ee466d8aee0db2331c057035519261ff840b07ea272230dc40b08120ffc4e845f78bee3a941318e7a8bef09ec1328f368be704040bc45b18c16095a297c513017206aa294c1b9023d149e42188450a99146e0d981bd037224ea27fc3b709660f7427f87a50f2112ee25d80f901e628ea25dc9f701ee2a6a22ec41309c63bd220ec5a3010a14041d5435b8bb615321a7c07903f505460e28324816706d40a84071850209b4650406f8aca166420b404d98160fec4f1400b8016012c04c8c3b1932010c0268cf504d609f4669841d19b101360d286d519aa0a6c12e852e801701bc03880b319ba0de428d855506861dcc381800b19ce01348d840b380de002c67380710a260df45318ce307b20e3c5e6400b80e20dfc059800b19ba149c28885130096026461d8425097e3394671845b07b22f3a005c0b300e20dfc28b85550a360d3c0258099187632640e584bb0656144422d842f11c623941a18771225a1e3c005835b0e6a01242fa85fb19ea1174669434f816601c41bf851100de0d3c672845b17a90d3e288850f069d146e01d8c98869f0cdc8bb932f19a609b467a40b3816601c41a7847d072102ce0598c3b0a2a33ac6769346816716c402580f10112146c0598cf08a37012c03785f319c601c428885a70a364cbc672852908b617ac60b451b80e211f436386d50a26196428d83d9181917ce038847d069e298c1c845b18a2a33aa293c04100de01c41bf847d0d8e1b548fd865917b6146e67a864b19cd01be037851b0a4e09d469c932f087a34fa293c06f19ba146c03780f10a22143c22991b9066e45dc1348d308a3701bc28d8cad08a6332a28dc51b265e32da28dc06f087a32b2037c06f0a6a15a48d7851b199610fc65b451b80e201bc29a91af0ad2146c2b3931b14c616c421f8cf480df01c494d834700820d348848a630a4e01bc22584330b624cbc67a406f8aae360c629806f1b4d16c62ab8c4f1afe3664037c3d900de186a293d1b3197632dc225932f1995146e28d8db1087e365228dc4510872367220ec16f224101c60388cde882f1aa42e04071993201c4997851723c2337435f8ce70be6026422484b506e6155401c83430ee61c0c3ba877d0ee21e3c03885b10a7614c467280d9082e033c61d827b19b2146c678820f0bd645542be85270912107228dc5170a22143c2d386a90b82179c11e857d0c8e146c244849f0a2a29d453791f91479105e2f9809919ca145c8f08cdd0d7e339c22484b506e6155401c83430ee61c0c3ba877d0ef61cfc3b8805500e216c42a0853f0a7614c420b8c3b04f633642fb8a6119c6186c67886a90b82179c2be865119a9186e1078cf68bef452c66744178132072c89885550652145c28c8ce3075e17dc667859100e61cd41cf841713b117de01e81a5033e01e401681fb01de0adc13d8cd88be712d41b991e119ba1afc67380710b6214ec078842500960cb46728c3b193233c4217851900760f142f58ce318be080c1068ccf19b2173e03c80cf02de47a2038c6c70daa33d466f86bf23c2339c32c8cdd0c96111c03845b1a67e337a2b9c16f01fd14be3c68cd28a531b6436385f08a4b1dd43be85b08a4305c407f45178ae2145c6738521009630ec2948ce50a5e10bc218852519da33d2297c57119aa145c67386510daa1b1c330807180e229b2294c521084a0262290c5170ae2339c66a811b0daa1b1c33086510a2229cc23f8a6c8a2f15c42b786bf19bd12ee2128ce4867f03840218100865b0264025800f0a1e10941968cb7186e4aec8ef9313196632b465f8555076e10d419f87710f1e0f7425d8ca08a1701e40fc44bb81321e340d286d5053512de2b292ce83bb08640ee44b58a22144c98a445d80861b3c0cf80e106aa00b403c866305890cb619680990096091402180ff020205bc0708419883209741378d16883334d41318d12872f10d41db92fe872b0ebc6c2432da3be0262122cc4b18910266025800f1866319404c8c91083209142ab8419247231f401d845d0ee61c0c3bd873f0aca0e5419685f3072e31b48cf8ff90c8e07fc8c68c7888bb143c95d8c8106820edc9898c8a88330dcc22e8c7d07b7159c25a432d8a1e4aec640832d0aae072c1ca87710ee61cd43818591072e31b2122cc95009630cc04c8c91001e3194122923918f90e5e2ab839525c109161ed850f25763204196855703960e5401d83af06821dc439a85890b2231b403c81fb04d609f425b8c708133012c619850f0a2612ec04c8c9507b6145c0078c650aae072c1ca804b18660cb4297877d048a117463e934719161a1c1de8396848b31940e58099001e155c0258c330a2e0e5464a83db065a14bc3be87b70e060ecc2f5857d0b6210643438c7d268e322a04cc04b1866003c04c845d0a1615a463e40998a2e003c632855703960e540258c33013214cc2b48c7d065200ec28c8c8107720d043b8877b0e361cd439f852118da4bdc1068c7918d2)))) (q (q (q (ReplayFast.packedGroup 6 0x379421d8dee9c0f082c0ff8e07087638426f1c3af1bc5305e8ae81ff0416380a2fac5f51d91247e48f917094e3305c535847f14e1305e24a8c16a31331bc254517f84063f0a8becb01142212345914fc59ea238bc1008fc4a2ef08241088f1e923f247c79382091bcd45c67ef8e6104023dfa771cee3178d45b603992c2a2bb3c841028ddea2b338d47ab82011f953c967978f2108763c928abd1d325dd45562b38cdc8abf157c7c3514d9d623b0421d8eb6a287156c2aa8f84a0af155c2ae8563218d320e6418453087a415a641d03d087e40ca3f8c04f039a01cc3f847078e0e320a473c8e722830ffc20488fc97a70fbc5e94db59b6a2f2241fcaf5107d3f961008fe4923f080c8f1483f907e247a89ec1ff211935d6107874a8c1b18346ba51178ac60612884cfbb04063d0a87ec4dd17e54396832820f1e9d40be1c1837d205d41fe5fa84ef156940fe71c820f1eb5403e71d8fd104023d7241fc49f107d3fa616782e515c5239e46d840311cd2f365e68a0a9def3bd421d8eda983f158c60f4ee387f22f026adc2a5055e28a25d2cba50812356a5d2cba507fe2e6260ccc19091629b20c2c201030936f61008f7a9aa71ef46a94db5893e29126d6cdad07860ec48354dada0fe0ebc8384da7827647aa6d1ceb91e9609a47f44d998c22124c27687f68f67466c87287b307aa0f448574d978fb231ba6c4c04f03c135fe1ae847a82ab03cc0aa4d7d8706155460f47e38fc64a224adc1b9035e256a5c4c669171135e67578fe704d23d02566c4ef159926d64da8403135535de1568a349aeb03b421449b79aea26dc15689409aeb0aa415589509ae726f432489ba9adb103c2028ba49acb00f4032499f933e4af415782a71321267e4db89510546267a0c3c1af01e6061a6b0c37925d9357e73d80331b99356e2018b948c5704f43154d53895e07626a8ce3520fa353e1dd906e983b307424f848914e1351e30182549a7f02e41f34cdb945e0a9451f4b819702336a696c1c1036a06ec4fb4c2198423df2694ca2503b12f5e26e84ef17ad1d5e2bb836886371d5c3b2415585c20c6c90e8154975f2ebc1fc8403173d34862cd83a880ef01dc03a81aa9a3b01140504d1b8b3a07e268bc0810355299e2448a669a23004400d80a8849f00ac014824f2389343633582db11c5342e00d836c9a13137409591409a070cdc947892e9a0316740fb4cd989320ab466c4cf980a604625edc2a7093e06ec3748bdb05be1d9c3db4bdb821218c45ed4cf785c2496a67acc6b07212b5614f8ad499cf1b8c6734cf1881632ba18dc1b305c20c6a566c2ab1599179629e85430bc92d160848631168929f617082cb14f930be311826693b30b044ec82c293eb27d46178a1899d704a416a918899cf06ec24a80f709da4d02672c1bb0e5d338e0ea829699bf16742854cdd8b26170a1adc5df06b52ca677b842f1dbd2c8600c8027015112862508b091432125c59444a19642128424c8b0099b303dc30b8b4499ab2bb41518ad699a70cdc199847293eb124c6178a10812f025c50880f913e9333e300862699873bfc9498dcc995f25cc1fa896e99330f547214c9180fa07e2647d1a709a532260858c0a98ff0aac1568a0898ef03d40a94c718a021d324c2c3ef13092d1696d86528f2f0fec2028b4488ab1eb43cb845498db48d43474ac181e603dc560409781e6025a634c6c50da6196a630c40f07f225ca62fc3751ed1316617a825698a71b8c276851c97030abc1518b80989f070c29745f39db23b8c1bc8efc8267008c09985f29897066414c4c3d82120a3a265c4d1099604ec8d34c3b8e4614a260bc48b182d30ce89c8118985f125424f8b28959b0b845664c2d828204e421447e182461f843294c2b822e0a6a613c01d00c9307e01d8c1e83bf15d40ef4c25893e2cba611d0e91cd20eec8634c219dfa09a48074be781d22f9a60fd16f0f210616019916d2599000e019916d0005060e8a6839e82a7054c0c18154824b00dc7fc4121824a0614090472b825203e43954c1d94f2122c6124c1b948a2e541578bc88c5704e43154c158dd6302a607cc0f055a0a8449f4c0f933e0a7c4a84c0d981a0ab41508a2e981b2e0414f8a78977728fc1568bba981706e48f84abd80ee2af2539ca731ed60f1c6f64bfd97fa29e424a8c20975f2e941f78bae9813050416349dd93ba0fbc4e84bfd893e124c5354bfb80b211ac1b74be78572095a5eec49d093e2f823dec7bd17b92f6e390875b0fba0a3c08f826d0ca52f4631881090fd52d265a48adf053a2be25e7c48914252cbe50c848b165d2af60ae80a08f07010c55e47438e861e0c3854a55802629525e6cb09055e2bb25a4c2a105562b52590c49b1415061e08f818702992bae070825495c305d40534acda39e40fc3db4ac38c9a43f255ec16f01f6026e01180a0812f03dc54140038136000c04b4a7787f62c7253aca7505c60b2c5754a7595c20b5c57d4a73878a0f346ef4a6f80f20292534c2d115dd295600d80649483039412a4a1b807a029250ac1c302ed280602a836c93fb4c341a049d9810207e21a4c555069127261d992b6922f166c1d5490583ca30f227fc43509fd23c601993008e5f1b8439748e38dc6491a3ccc4890f31211601992f4882f159420b4843806a29da32fc30f0cbd1f462b8930a8f9f154467b47bd893e) (ReplayFast.packedGroup 6 0xcbe1e2832e8b9f08446ed45bf8b7e2c641688ae28b7f0b9c1668b908b1f158c2ab90388abf15542af456d879a0f14721452b876a43a228cc5450a6e16fa28bcaef162e0abc50644bf83a608aa25ac20f15f9107e90d8176882f380c7eb8f6b040239221edccab07b631ec13482811ae10f6e655830f0622492c68c825d1a6d0e662ae852b10890e5656c8aef054a2c5a197c3c70786399a0e5c0cf1ac9036606c8eff217e10f487840d99652112421990b681af16342db400b955e13d45fc4007997e072c6b4858f001e155c06b80d90a26001c1b98395080642ba003c00f0016072c6b484bf1b0a03641ed8daf000e4b1206bc0d70bce0cbc00783958016072c6b484bf1b0a036428b85810f7e1f1c896873f1ff200048f08d7b07b21db2197c00b039635a436c86c706e60f6c2f841cb8ac600ec00580d90a1e144c0078ff90e7a1de40e5834122ca0e520e5c37306f212d46bd400b865e35a40058a631b09002e00580d78aae003a005cc5500da0cbc6b4803301b2072c7fc873d23c235ec195804b01ae1c24027800a865f315401980d90ac63fe439e87790732210c1978d8487330e646d8932f1b2a10f4025439988a610ec2e78c8a865f1e9c98f8dae81b303646bd933f0a760cbc6c2851914c231541008d06865f0e6406c8d7b001e4cfc2b6853d0d7e368420b832f1ad2158c01d83af083e0d243b986470e0616042f58daf065a463413d8d5681b3105c1978d6900760e64007800b009e301c683820301b236bc6588704980f002c027800f082e0cbc6b4803b14c21c166c283af07b2107c8b4876c882f0cbc6b48383001d0cbe1978399001e0e1c94e8da0865f0e641978daf041a083c1018d5718aa341c03c84bf1b0a4cbc6ca85110a26478494e8d151af636840b783d908b6322c2198c06865f0e649978d95065e072c91c8c55006608041058d071aae29842cc84171b0a179c007800b009601b42ab85170b02035c3df91a30dfd0e666d883991a0e07fc1008d5718aa0a041358c8b0e0a34921cccdb105020e628d1c04f0b1d173e2128d9487330e64645804b0b9e31521cccdb104fa355a06cc20303fe0e646d740d781b2035c692933b1b2931b63718c6c867f2f3c09a91a3067e05ea8f3c4e324b6479c8e453018626178436f5151836a454209fc13f260148fe01e923ea64f1aa42e352f1895e12a41ae92f0a64b458c3069146a5e34bc41f553238aca16fa97fc35d25fd18062ff86010e594c5e0a0867d084e4c5a98dc141262f1a04161415585520552967d2cf07214c4e2b285f0a61708dc4ae52d3866a159496947df8d8a1b0c3ef5301827600b297fc47508e6068436983eaa5eb0f941f386d325e3068423d52438cea134a8f6c3e507ce1b34921467d828247b233cc6790cfa1532970c5d70e894b6e05c83eaa5a7165c2a652cf808244ba961c5ed0dbd4af60678d4ca577175c95bc6f90be14abe1c786b8a5270e2c35c5291871a493a944c0cf014d4a1e03c91728e9716343a5527380f645ca924c07b00860292923c07b014948fe03d802c9ae701d403d87449783038c016439f8b160e7a3fac5d70fea456a4decd73137a0fec5e052359a024b1c3a2521d8c3a187c1ad5215862218e436f5207810a4b4a8f9c6370cb524e68f989250c2e24e28f9c6190c2624828f8c6090c0a1b7a3f1c5ff0bfa1b7a0dec1bd0dd61f8c18f51eb8cee0b1a6a1c2e7146135066a18d41035547a63938765062d478e31a86330a99047e37881bf2462047a8e9c6f32387348c32d51b98b320d3a8d9c6f923aa18cc30e865aa35f18dc3efc35d0fbe06841f5511f8e461e1a294c10b0c5e1bac18f87670e421e6c3ee852908c210fc3294b45a4e608fa572c3a107d927be1ae927493db0abc3c349e598820f1c69b49e188de01641b7406987a601a24edc5790dbd0dae3d18675242a1aba02bc05706d526ce0de8a30842b06f410a80c8934b1804211499ba23e0b7c1658ae492ef0b7c1768b9c92c714c429d85c0929b081c7ad47db808e1ae218ac6750fb627bc18a89b3131219dc4d286730d821b2c32d897703ee1a4c34a81e302a227844b184ef05aa3f323edc675062a26cc11c8675235e27b44a686e71312173433b89a5060e19944cd89e50c5e123c3dc87db2366194a4cdc6750cee1b2c4a6849f03761b9c4f0861701ee2d144cd811722c61f6423d83f90812276c1ae89c0a367185c4f051af8cea0ab44a64315862a1b3436085f1047d002e005800ea3571bb43718bbca05f40bc81c837520811e6626b8798a287158c8a1495b836e256a615c639185530f61538c3c908b15744224c718cea31c2612c64318552f3e17b91aa965f2cbc6128bce9cb339641e283cd076639028cdd19b078a0f34710519ba0760f1c7175177841e3c72807c3b32061306685d8e5d0776436a533caf51832127c5334b239bae403a508ca1109162c8a509c47f092a284a701ce03041e08247904e039c06080c6ef50af961a0fe458a4e01924e24ac209891c9baf375c7004fe59f0a3f947344e599cb20ed41e390ae9cb339241d78e589baf0844103820d1bad38068bb8ddd040638028bbc20f22ed0fd620483ff07ea2faa8b8d08b070641ba8aec0550cd93c963e08ef3089210bc77c4ec99eb638e41008fce9c230dd41c1907a9c0f048c39183169bcb305c7038f25040a)) (q (ReplayFast.packedGroup 6 0x38a21eec3b718620f72729c639052d390e1f688949aab04d415f4d51a0f20de48454d4f86ea3542051cd4f01460dd41998d51870643426a7c0a306620ccc666d09d06fa42f265ec56319991cd67b283751edd028e198833510f6028c39a8cbd21b642ea65ec4cd09b2220a39ac735014605c443d8f750a920cc419a8d4f04f6394c76c8eeb077232f477f4d4f8e6a028c0ba84d510f60cc46a7906e8e6b1cd443d4c1986620cd492490c08e6b0cc419a81038e6a42a41da8e428147355443d8f750056009c00c8103248623847298c1900c6028a60cc331066a0efc60c8d510d5a1432729c27d04f63c026aac87b0a920cc419a8b21077e32f460c4d5186620cd46a84c19a1be355485483c11c850efe60c8e5321520efc721525b8dc634227bac87b066a3dd419883af1ec9436e1d790daa4970cc419983909aab0ee49254d4f86620cd419b8f5720fa420c84485631a9e05c46aa843d1d95394e1db83d11ca5492e1e98e52a493398c1dd90e09a9f353c71a50d586620cd419b90a9087643526c4c5751b11490e19883371de64304920cf01087a43ca91ac65b24631b2c3585219915e31bc494520d87f610148f088ee911b0c24185888c9e4b08e43cf48d586660cd469f48cd866a0cdc921480f88fa3c923cfc79f11aa478446683fb0476203a8b4c5c71cb11e7e3cf8333066a0fe48b4479f881e203a25ec4f5036a1b8c23f84bd0f3e1472904cb211cb14786199833521e145a669f88cca2a345448b4886e87db08bc1f651a38b863962148c75b0521463640e918589de135c3ff84cd104545be48983ef12050fb611683ec90cf215c6378866a2d31374497515d866a0cdc981515189ea136c435514d8946334e31b8cd287db08c440783ed119a0ff446a43ed8bc60ccc19a80c307d9446e0cc819102f543be87790bb087643e2849d11b21263f341018f58a237453488d8f82a29b07fc1068fe0899b04dc26644df89ee137c49750f18bae0f92058c333066a02bc05890f0a26b136447a4921893e122c89a89210c6e24528a1c333066e042408590faa26b11f42458cd3122944a60138019014943ee4538c6f122943c64839135112943a611881f894bf297c3ec80e90209431e1688d98a16f15942e150ad9eda40f413a8ee0a0af1b7c26382fea0631a8434b86de9faf0a6c2bc8643256539b634c92e29c9704a427982d90122454262bcdb307a6315a724c2d125292afe26c84f309d62afa707c0830759380e2bc8637256537b62eb915c9b63164c2ca86de9b5f0f0c1e58e429b53127c08482a7251536962b18d5498db186424a8c6c9b4309dc137908e98db13b46364a03958203e45014d9f8de6198253bca7712f133260769146945f28bc14f8cc89b2f04446284d918da61b1433043a3817a0e8a6c3d05722863dac2a88f689b03187430f854c9aab00ec8b7834295872b0c87d4d198df63462664c29d147d2d8637b8cc8945f28bc1548b609a4b3b842218eda9a3f16841614d0582e6040a670c5790c6e0dc266bc3c7006a0d02643c3cd1bed30d661a8c871cd1319e1e28c66997300d49204c87986a0f147234c67876642b2628c63708ed14266d3850896af165c38449858f2e261251dc3c71bb51f262aa857113f91d2e7a7864b1ea51cd61d783c71ca51c466928a3a87470e8c3a247078982183237fc5711b0d1b4610c81de89a302142d181f885ff47c42144249898210a2123cd9722c507a60fa80bd2469079629985430c51076e151921881af035c6288cb903ca36946688d050402076a0f2ccb901ae314410781da81af035c0edc1a3034e1b240ca819d06221b5c1868d410cc22d2206bccd71a0a32e406b83db040648e46d240d781ae36940ed81e50d524ac20edccb903b6347c1318d5483cb32e40ed8d1f04d636a20edc1cd0672079406b8da50346069c3648195033a0c4436b830d19a234146a0865d04022d220e6c30f0622325a06bc30f062236846d480d7192e347a06bccb901ae022419c8adb09a23414101803b1b4236a42ad830f061a098c6aa816f252e0bfc6cf86851ff20f3c3a540d789a234142c6855b065230e462883d3006a082403580d70286319c0e6871081af13446828c511972098c6aa806b041200d41e9858d0ab60ca461c80d7039b44a467081e9039a0924123873503b61bfa06bc30f061a1f2406b868505fd13462688d5504c632e2268c313061e4b1c2688c870346069c0ca819d04be3502268cd811b4236a4368819d16ae13446cf92091b2212cc21a87069b4332e41878311050209ac643924b1a3d36561218fe69b0b14449064b3581222cd25e0d13902010ae615c825894bb2e0453c4795807e2f0205aca5d0169115e28e84570f2a1eaa6bdc6e5025613a459a4d718cee46126b4c5310a7a18a26abc6fb02a1349669282371291349611c8d249a6f04dc638850102f649240be4d25881e29aa68bc1f500fa345a68cc6390cc1341e641914c98ab315473683c51c9532fe1c79232907720ec41c802c99630aac1548a58824304840dc923099570cc428c8e5899170f2c1e48e4898f70ed41e38f6298ab0f1c1e690ca986b0f1c1e690c69867165c1d54c07946e0a7c5ae4b91a0e60df48344905920a30d2594cc330355210e2a385390b8d1e9e365847a8e131c1471083af1c491c161e383b520611afe6f681ff1c1d) (ReplayFast.packedGroup 6 0x217c0dd88e1054e476a097c0a901460cd419b812f04b319f445b412f8a9214dc3108335025e0cdc86c84350a060c1a11ac63108c104be11a85490a6e1884414848106660cd419b86110c2a113486a843b060e4334097837519ae2144254877108b231bc42f912d115e1eb43858290846b00ac00c8335066e08d421d845301fa3ba211ac5490a6e18840158019066a0cdc86c843d01fa3bc2097c335066e10ec85440a9825e08d412c85490a6e188405491e1014620a41988335066e0cf433e850322de0c1c30883af218908d605491e101460cd419b8327067a19f428292131202009c2a2823503f10cf61f788b886770f1c21d8e5a864f0cc419a9199064e02a48f080a3080a0fbc45c881906760ebc7228b2105ee070c19f433b815247841f780a311720c9c097802b0a6e00643d2830724ba2f3c07e432789d604ba183c331066a0cdc85590d70876439a16ec631054a194a054c0a907de243c46a8921104d02a605485370a8a0cc419a91a28153009c00c80a901460b748948333066a34fc0138545060e48b4909430787e222e216ec12f1052152429b8331066a188428c82dd0c2216a487683af21950b76013801906660cd424683f1122634fc052425989fa13dc26f886e847b412471541fd8d961aca097c12f10fa20a411e86eb03fa249419b8335014622ec33e891b004e151412c886521d2484a12cc12b09ce0b9459a423d8f3e08f440e91e10f3907f619a802706620064342812f03fa1e7c11e833d014a39620fec0a311761e6441486e1060e04bc8f0890703fa0fcc40e41fd860a47844838337066a19f448d84e50cd208d444a85d10f721f9c6699254825f2474199833507e2101a051c1fd01460b742a48537025e188449c833104b20c1c19e90ca84b30ebc12c83078b5e21f212cc335067a43b20fec0a305ba152429b812f0c420ac4414802b004e1514193833106660cd419b861109ee1e6c12c830707da07f419d80a3025e143416e88290c22152429b86210f410cf629b85450b8d0cee87390f5218a434c80a8fe31f5a17ec06d833b067a15d42c887f08f4314dc2a28331066a45a40158331066e05d488382d7210d1e6e05182dd09ee20a430885490a6e04bc310802b0662006419b879b0f4213343d4c0fd23791e86199833718de028c16e88290c22152429b812f0c4214342548481183205c4921479b81460b7427b88290c22152429b812f0c42151419883350f36439c86283b90b8e43fa3cdc12f0a051d862d385f081470b744148333066e23d40518c6f12621d82051c2dd105223d430884810056008401380190952028c41d476180560084013801906660cdc63788a3107611861538ce4860f19ac0e090c68147343405142dd825e240c0978333066e0c1c637892905ba21bc414892509be1d8449791c908261e843cd846110a11d8609787b489bf135426684de860f1d8409782dd10de20544148867124a0c1c19983350dd21edc49784d710be1ea43dc85cb0ffe0f9448947ff8ba2226c1f682cd11151ede09787b68ec304bc3b087b792061ed63da83ef12251ed609782dd10de0cd419b8d2b0d9a0ccc1f24761825e24bc45782dd10de20544148867124a0c1c37484d710be1ea43da87b90ffe1d841f682a50f6d1ffe3ff889a90bf15640dd8850902b0cd419b86650cde34ac49747ff8ba2173448991e112691fbe97a891285bb04bc16e866b0ffe240a16ec12f05ba13f63f784fd09f224923f7c90309f623d216ec12f10521ffc48188f50dc20b74308868b0fce1fbc3ae87610ed20fb444991ff10f51ffe0a18915025f20543ff812f22ba135424082370f3e0b3c8db4815825e233419b87a310be066c199833507de0f9c43047ff825e0cdc3d1881510be10143ff4815825e23340cd88f7102a0ccc19a83fb07ce23ba480c40507de206247bc8290dd212042028e4b10051e961988335066e42ac86b843d1dd91e761f989068f3320a419983371221101e4838d3f080e2072097c901025e23ec3cc840510451e6619987a507de242a097c9011e4a43ec24091cf0f521e743cc812f23c2437a3ccd0fb10521204199833711ea1e6447b8c6f21b6228a87dc4d72269437e4148481120e1e6447290db854a04b2488c62f0c6243ea480c911120223fc868c40f102924c631888a2920320a41998335066e0fbc4808403123a24ac3cc92f5124d244646a890107de0fe447f4901921e100c47748299052240419989310f4a0fbc48848299052101448049319262103c41483f911aa244285ec3d906620ccc773843b1da942a62298e5102e23ba2850c81107f6103c46e91e111d13ece3fd88d51079219e19983370c5e219a6bdc2f31aa932ae7d9826b1fc5245629b854506620cd42e3920891cb0ccc19b88a518de2422470c333066e042c084921890cf18c490c484d86660cdc317863110cd210621990b48a7f10b476b452786660cd41fc8d3f11b9125e1748d7a81630e1c85040ad815a02c2240c481092d123619a8caa8903149c246883709022102246c485091a2382293c47d2495125e426891508fa152429b85450a7e149c24b924b11c9334e173887c9243103c20291e111fd2136854847d19a6213424a8920a153127c2498840a13b3d4c7e382011c6141e633486e50d153dd60cf86de9dd7083c7ab43dd8076158c1ee4c31841e))) (q (q (ReplayFast.packedGroup 6 0x8bc25f83f707f608c441244e18052005c08043f787ee08c4486428d85660a2c14687ea89bf13ac40d44079c9247e420344cda3d60bea25fc3f107ee123620783f9102d12060ea81d30edd1186230886909ae218a230c4dd09de2462168c2d110e5104e43a88d905b622c2203c821014620221fbc0c30bc612fa1f9c23b0b850fc61f8823b07e2225c2048063111d0fc6402840511210cd627490788147050405143338caa195c36f43318a461492193c5710aae160a148c40f080625c212cc6350af508d677987c1101e49020a6c447086242d2086c443088210b485c40a383aa074c34082c6805706cc0d8880c804f1f7c3f240219e9641741018fc08033053401580190146103c12c881d07e60064199833507f2103c7d9810d0042009c40e410d9212235440f402180321bb401084810376042c07b93408147149c850402b80420cc4199902e803300640108331066640bc47491e111ba00ac1fd8810805700640108333066240bc148401984b2028c01085490056006412a8101064e22ac493891d1092043407b823519ce24d41f88e9b04862302193c2390f3e018c19343f389aa461219bc6f90cb108d60108481123a03dc61d87868147028c11a823b064f48340108481025a13548c6423581460ccc19b8c6f0042120442489270372042c88f81228147028c3cf86fb0c721524015865b046a152429b83f10c51009e69f890680430c9c1b9802100320194193802711aa20f411d83f710910fb62778cea864f0c9c0318027106d0c9e0138326867b1a9c2e341ad8df2196a013c027029b0ccc19a80cf1a7e08ec29b85450b860cc419a8e5911fe0fe44774027804e028c2a4802b035a1e7c1518235029a47845a24259a29a028a0d6c0270146152401581ad046b095c72941ad84720a7c403840f1155053645283fb100d04ae36686b281531bec37c823e804f0aa419b83350cfa0ac4051848107da1e7c37d83f1025e02a4013832522a206b40e38865029a04ac11a882d04b20c1c11c87ab1006209c3e982f124f108d60578239081e22620a6c0a30df6152429b86390c52196a095c3ed0f3e0fc405186fb025e02a40138865111a229c08480a30df60c940e38337066a19f41588481025605344978d0904721bb449a414d8902496c11c840f125504ae240882d24b60962056c6390535009e3cf80a30df604bc0548865066e0cd433e83ed0f3e0fc405186fb025e02a400c8027005603ec16481af01e608dc0508235025602b4470889b111620b418580af01161c34392814c846b009c2a281f90a6e208c441808b1b7e370c11c82030b823742056c1af025613a40a78725228608d440e80ad0e190c1e371851c825f0bcc0a840a987e2028c3cf86fb0a9214dc31480a90c72196a054c29f0a9200ac12a83f10a6e18a400c80fd115e215c30c80f51d5a097474140a390520c1c05180a9055e0fca054c337066a028c33e8407060e06ec41486e9090202a4432884d067a15643d687dd0c2e194a054c0a911ea028c0978bcf09021524015853700320ccc19b8627020209548c49242814702a405188b6880f02a405188b7066e0cd433e8829060e0fcc157840710520c1c157848112361374096440790521ba48e0830687e704bc1f8c79f05ea1bdc1f68677004e1514192818f03f20b120dec617055606f219ec4d709de21aa193c7fb081e48344244307815200ac0108027003220ea148c23b11d1096619a8337104619f44054235860a0c2c721412f815223d41488307087a0fc412c8235025e152429b8621014600ac00c8333066a0cdc283867d067a22e41ec80fd1dcd0c1e1f88259046a04bc2a485370c42028c1998335066e433c1ec85070cfa22e48f08d3f064d096611a82910a9214dc310802b0662006419b8259060e10d43d443078056006419b90f5089e03f477c42598056006419b844d0876114c07e8ef4846b02a412c890307e2133409785490a6e18844148333066a0cdc27690d321ea0f6411a91e11a7e4bd48688e00846b08d4209890a84b3140c05480a3066a0cdc12c42918152028c19a833704b20c1c097882906620ccc19b83f30c2224bc148909b07b2244c46a91e1105a103c49a42918c22135421f829087e7152429b862106620cdc85c833506664294203841310520fcc8f0823487e720a41f982359226239411a883c87e70ccc19a833711aa4bd41f9881e880f0ccc19a8337121623548f092f510460fce2078e00860f0c1c09785490a6e18840548331066e13341f890c5217212cc47d43f1815220a43088902860f04bc2a485370c4220a41988333066a0cdc18383f107e6101c308886f1a06138c85a909f08260f643f78928880f0cc419b90c5217212cc43584fb1a050fce2a485370c42028c4148331118a22f430884e121890fc62a485370c42028c414833106660cd419b867d23da231445c861121490c1e2a485370c4220a4015833100320cdc18390b90c2221bc07e885101ea3b5a183c5490a6e1884051833106660cd419b8307214a141c33e88b9067b23548f083279016103c4604307825e152429b8621014620a4015801906660cd419b8611087e231433e892f082624a497a891301fa42f2097c5490a6e1884051882906620cd419b812f214e42c43088437087e231433e892f0523104c4948333066e31bc457848110a2) (ReplayFast.packedGroup 6 0x208418a85010d5d02de00b821f04720c0c17d8547004a00ac05181d303aa47ac0cd85d7016d1d466ed8e3104d6384a3a1c2811d3514e6419829d106112de0ea81d31f6e0974797449783aa074c7d792631e391236097823e8903123c64444619df6441476d4407843e101c01580170a961be425b87e4880f152c29c8626843f087c41284031025087e207840511f902de1d58744805700ac20283fb11d900ae015848d04722092015c02b101a02dc4158817091a209410f82d783721fe210fc801101a1b9410f88090146120441086c10d9a063626d880d0dca005c1648a310eca1f4c3b084068057203405b882b102e005c16483f10ffa00ac400830101460b5c410876309d2125c3a191f8816f206c40b801707e2063417a82f9100220243fe81e307da1d4c05b418d902e06343a8880908c21fe23a8c1c10de2200410fc01705920fc40f1821f1461118600b82c901460bdc230927a8b0b042408585848e871d3c10480b68e1b284c508466380b2198a376c5af02f11b8631181788d171b04910467d84ae099a060c0c1005919e60df8d988cdf11cc398863b04a9121607b82a9090a042c61d83168b0f011c94f45858e86362228fc5870a3e1612334c57713b5006600c8d808ca700643ca4649803248fa315c0190cf104fe00c813e883f006420f46238032486a30bc0192365185600c91e28c2300648f745fb803248722e8c0190c5504c600c813086b700641ad45cd803246722d7c019246d16a600c91d48aeb00648e2455f803246022a6c0190fa9060600c81808a9300648a7454580322d8a08ac019022900b600c802c8a6f00642a645278706335a194c32919ae00d48bc45258c3213b434545198406083c6f845059baa082478544fd9f1a08046fe44e78372381a272c0351bd112fe31b84a3261d06760ce8f74856b0ad447c43ed836a0fb20a6c44302990f7621a83dc882719244de43a3894646ba19ac777002d0ae607482b88617158c2af428d80f63472145c6f12355090e2ed83a2817f006410c83f1017d05560dc8154843b0dcc678418f855e3052014c1b319ed005e1f8828b002e078c0e98243031d005e00b823b10f21014400401788260fc414581e303a6090c0ea8fb11f16005c10e80631f720a2445484091141005e00b824303aa458c0db828d005205c4254883f05a33b2c7fa82691ead00a62a385390b8600a40ea9211052d0a3600b821d038600a41468501242d0a360ea9163036e0a34145824307e20c2c29c854703a6170c5918875110a21fc44388810b9a1bbc317866f0f721d8c932428d846e0872145c1d503a600a48e3828a848707540e98029238e090c19a828d059a0b42146c4bf048608ec14644bf846e090a19ac8790486100c11d8884856702e43a2428d91a6100c4644243851a090c16682b3080a21e2121c2b30486101446442b384860a3440682cd10010a3610e823903aa074c01491c711620b7c439424384720876014801724d20cd210dc8d7036e227a00bc01703aa074c01491c7097d005e27e84e5002d071e0e391a8802f13f442981b503aa074c01491c710e604a410d8025002e200405084e70a3208742828e14843b0fc410e8801015e0c2c159824310e20a34378823910e9090e1f8830b03aa458c43f823910ea1bc493281b70ec6090c4434519802e0094050880110a637d4282c08d10f113f610d81d503a600a48e383f103c60a2e145880903aa074c01491c709f90a2e11d81d503a600a48e3828a89fb101445a44e79002103c44244e58476104e442840310f10cd61f88219047d0b4611d828b917e102403188b2843707540e98029238e12fc0e9818f9e3e07547d8825d1f71063640683fb119500a61688029004a074c42191731645049e11d88d28053049c168802903aa074c17382f10826355442d412785a200a40ea81d311b2049c16682e511863554436412785a20fc401488d903aa074c10d81e311860afc0c78135024e22b443681b3053a06343b58316843700a446c81d503a63e2c7d88fb9051222b40db8937055e213a0c6c3f1061607540e9829d1fce3e5c7dc828b0436063216bc6e513661da43fe42d1805221d444482d109ca214c3b487650fa6075413382d70c1e394c19a88711102139c051887289cb1394439802911120b4443a81d505ae139c729887089cf0a746ca44e583aa074c6aa42d190ea07540e982d105d20afc09a885285af152c0ea8539185d0b461688874848718bc3dc41b783aa394a0c7c1d503a60b0415f86cb189500a611b83f103aa14e42a381d3048606dc01482391152063c6bd889d0b8221c42d582db03c63f420c7c1b70052090c11c88550a7200942a381d3002e1704050887105e22c8a014c2390a9607540148539004a151c0e9801704ce188c37d8151064a03ec0c782bf0b82028416b8b231af20a7c41741b79056090c4568239036e24ca121c1d5052e0a543618191064906de42781b709ca24dc1f880af09ce230c121888889cf1b9c1f885cd061607540e982c1057e19940938bd08487213c272893707e2078c8c187510eb6090c61e44e583aa00a40e980170df605441928e53109e21b407d818f115a03cc15f829f05ae3aba271d163095112fe25f887305d6216225fc2d305aa214a16bc4bf05ae0bb443944bf91120b4c46143f79d02097c79e43f187e2)) (q (ReplayFast.packedGroup 6 0x40741d790208ffb40b4814864b20491fee4d182db13711fe6363866f0b8d1fce2da8e5882ab1bc40aa47f1833605ee0c9817a8fdf1b2c360865a82d705ac0af81aa8fdb1fb417382e515891fb65dc82f115351fae7878f17086a3c4a3f3c11903550cf62b2833c8fc740b41408eae8fab1a742af47c18aaa27f23dbc555261a335a3dac2791ebd1ea603b80a48f4b15541d783d9224e0d023d0d30f0ad6159430a40d181c200b2065c0d1019606aa3cfc79f01ee03e449d479f929203cc4b0479d8a921aba3cdc993138a0a944d441f3849a07cc016421d843a32ba259c13f099d116e13a82791f01106e5c08cdb14b9087610e83fb15fd0e7e4e48844801b116c25991310f1e0e7c006841a8307162c0c147878a420952264c7870992393c1008fda8993080c1078e04833b13240ce4799841a1e561058e608f0f37847b982091e451e067948de904123e0a3bbc2031e8904f627a84db154904e609e81390059197632e863304a91dbe381851e88e311c48ec476981060eaa3b0c2a3055e2dda05fc0bf04551d4e0cd91612232176c1f5474781a606aa2a3c03f0a8d1bb637687471df2113476b4747886a10dc77046ed9dee3c0a36fc67705ea1aca36cc08103551b561d483a70b3e133a2ffc565196a07942fe85ff02221702331c63709461982003c0070cc519a600386688d9f001c3764111800e0442199c00706651b1e0038db08d1b001c82b42ff800e0bfa337c007206119960038b288cbf001c5e04659800e345a305c007260116c600385b080ef001c03b45af800e47c22afc0070fc5156600392148a8f001c8a24539800e197a292c00722751486003860a8a27001c9384511800e4a02073c00701cd143e00385ae89bb001c9054497800e1fca21ec0070e8d1066003855e882b001c89c43d5800e1b7a0d5c007035500a60d982e123d200a21dcc47f14790cd65648334862b00cc0188e728353134438e41a58bd645aa0cfc60319e5065e4ef8bed07f6274a04cc09507b24d143c0407188fe1254524406997aa122c523404b841e0f4c60f400f81c23412003c0070daa1b1c32d80690a2206a40d28197033e299c2548d40800f01a40258d1300e2001c0d285110daa143c2898603001e0a6c3c6825304aa008c00e8315194a1aac15b8cfd267214c429985690aca0dc41d68d391a9634ec69e83b904060de460f404b87aa09941318071000e02640258521186d0f561ea806904d23292203c94b091225421eac3d5013201c48ee800687ab31e4038800700961484623432d927e0a744a0421f807e4482034c6d5034a0a6c10f831500e2001c19686ab265e143c2838099028605d413a825f186e32dc65080310c0618a465a82530ad2331c15b8cad193a10f41048068865b0cb4665827918c90cb613a82771929087e36a81a505361b1c1ea865b23621b540d2829b07aa1b1c196865d043d0f5603880070f1a105420c8ca104b632a2196cdab04ee32ea18ac315065a31d41378c78865b09d413d8d34862b3294632827119510b5e01f80fa848b116c385421f8a22299a10dcbab07f626ba0c6c013004604020b7c23905f901c6038821a81e332c45d382ad146d01c60c68511084a137426a86cf0d8e065c0cf80710d6603c40bd407187aa1b6436380710be103c626a832d080d01c626a850f0a264c7429286a900e205bc07840718a22143c03882452652087a122c18d0a22143c0389329092e0c5414082d681e3065c0cf8179048a03c402542d785ae363a292c197033e48e46dc817889bf08ec20944dd831a143c19b44978a1e32dc6568397196510968b38a53092a2fc2196c0f10d9e069436385110daa129c0258373065a0a6c35a878d02de30fc621825d186d0d160dd8344880f10946c9818d0a1e144c8ef8d67072e10d46c18b0f263e29848b2891e87ab0634287851307aa0fe45f484d717c90f560c6850f06a32ffc26b8bf4866f0cdc27684d718010cd619a8ab909b62aca19bcbf909b62fca19ac4dd09ea300218acd9d050232da16bc4b308722fca10fc50f190232141cb8c7c80e301c41a88c9480e301c469882691995086e0c6850f0427084c27790fc84272acc26b8aae836f150c29a85c2831b06341d881b6831b4c7c0c641b7836e0f0c6b141b7836e0f2c91c8c4c836f0f241d88d8a831b143c289916514c606346b783d5189106361e783d118b904462f792c2816f05a42dc40a38cde044423a402b843e00ac11c80a3016e20cc155884a816f028c0db853881470ab414f82a9043500ae10f802b0dfa0b5a015c21f0472087c01587e5031a02dc203801704260cd417e86cb0cca028c2d38407002e0b240df831511a2236437184db0d1a1fb43d8851d08fa196446b8679119d0c562d381bf002e0b2418b87650fa61bc418a892d0a4a246218ac1bf002e0b2418b87650fa61dac3d886f1043e101c18a868d236e11f419b89370ab2248a18ac4d709b6248a109c01705ee0fc42028879116a078c24b418d816e087c203801705920fc40ea81d3100208e440682d7031a0c5417b86ad1012204c0f1821309be32aa18ac21f05ae203400b882b05fa028c41081c10a8d0b5e36086f50669063640682d7101a2004015821f0bae101c00b82c9062e1d8c3ae831510560bf4051818d1041151e015821f0bae063218ac3f10432005c17b880923ca) (ReplayFast.packedGroup 6 0x177c15949938d4e4b7a4b2c945081e295a4a4c94909a125468248e20927f00ec49f494d8de62002425c3111095252e280817e8e0f12a48b1870718dd252693a85b4915b00d4456493f806600dc6e5429185222c5221ac43521e524e64e5840f17e924de89592a8926b2aec1fd896492670d6c1f549318aca1a7436385c2925f2e845fb8a5117e212063758480925b18f4308492b9abe00c46f3492992ea0fec58d47b7832205da3d2c37d0f49120e1c187b683e7074c0f941a58aa20692240c2af090106f624181bc883f005c20f4529837214a2493c2df14f924962bc91369033112c40c42dd8dd60b72491c10f237d1b7e37b86de924300ec942491d898214cc1d580230a6a10a248dc06100ba018c015802c923316f42dd823b005614da19dc3af06750cfe17b833e8a53120c2944399841e0e6248ac2d523cd0dae280836a92270fec527491192220fec5f6849f149d24464a2849f13a51cbe39789aa921f40d41d79046921b09ec13e8ec08adb15b485f83c71cc1242e1e283af209921ae220886a92132f941fd89ca902f242440b8d24921342ec86084511db123ee48488fa90db08ec015886c90d7111c435414f8252053a248c49100e1219614c8ce30a8920ee1e583c31c650ec61d88864887310e441d90b892130f0c1e4903a920f28ec7a14903a35a134a308cce30c2124061568bb691ff0aac1548a6c91470aa452645f7914617dc1e58e209013202481448fd853a0aa451348fba0c20f1481b48f981d206aa47bd21f241e45ea2fbc8a3206d0b462fb82d091a336bc72e83c7217521b62ba886c906f46f441b91cb0dd9002e941800a85ff039c17f400b801613b42778ab890cb23448cc886491eb18dc6cf48ef98fe28641548af88b5316f437a85a90a923612476c4af01ad20ce41983d48d6b1bd435a48e9877e2c5c5778a811fd21ff2041c083074d239604e809f0059130e2618502859f0b3c5a5487b8cee21ea470c6cd0d690c66375831891bb0f141e68e32899b133418148d98c7a15ea46bc15d019523565068b1915de49f458748d3898a140a242c1b9090923468cc8e44919f005c0be817f007e188a466cde9040a3ca2465c20b03fe382a45dccd1117523166998cfb03fe328a461cfcd1c6e08047ac46218aca1882460c681191d22fe8ac88bf1c1207fc6f348bf840a082c79348bd871a09620e8c56503a122ee6538c45040233fa45cc13f0ed122de01192ee914b31ec4528dde916739341008fd89163042427343b187960ec41e18e40915f12545e14213957e084a1bdc01b06e107462af8620816302c46a78ccc81630e041bd80b081b7036c0e848ad807236fa455cfd50402391a454c38122a518fe31f857a905b18fc41648a79fba36f472e48a598f6378a451c3c3078e38aa210c4210209227e7dd8e2104023d0a44ec10b09cd223e447820d111e080c7e7489b827a2f5c55544fd89fa3c6a44cc6c3260d225e96b8bf6912b0ecc72b489380761f22448c203041e3832447c94d1e551afe59186bf040a082c79647999bce1e6471a487fa27a3f7a039c59100e60f64974809485b70dd420b42d985b221fc54882db153d1e5684687951efd22361058e2e911708341078e1e9113083c81d48879bd6082479548859f8a22141049176910b376c1018dfe910741746188f4a9103458c512487f859a0b9c54a45bf8b7e2e1416d8ba885b30b9417882d9171921f60fb81f50a76342a43dc6f50d6121c64388a4d144e0a9451a48758b7616f42a4884a90e7093417e4871a5ca0a8c1578b6a8ec34b043b08d5b146d1d863b092be90df0adc1298543069d21b62d2853690d7205c781486981e63aea26dc07b0b49019e03384f509b62b1a433ccc922c51a8e351865890cb0ebc72a45a18d52159436385c0857b168415e486397ba29e424d8a4a90c31a04604485f8f16317c7b8485b8b7201e417981f480ef05a403b48598df6198a31dc66906de18ec2d442bd857a07da42bc5af234d0db640a8e6d06d921565608a0314d5214e72f864d1cc521462af86270a621912427c1c302f11a9636a87b28d371a6c352484d8b761bd42de8699109718f41ea426d9ea63cc41368e72909314f48d3480f9ea2203c75f48438de6156241fcf4507b23d1a287c4150a1d028e3a080a2907b2ed426c8ba09077113c37648378dda114c8de467b8b2a19ec29b48339b0a18fc29b483190623d841bf8f6890630e141bb8f70905f470c25743b987721c442458bb2905b0d8c2bd482b880a1cbe1fd8b9e877312541dc46bd837631b233cc1bf0cf21af4397482983762502413c01918d120961fc89d690474404561482181ce469a352c6a507a9207e714864b1c591d863b082a716b9207640e844f08a240f240ed03708a6418a40dc44d1d75206622984512175205e224844b088a431240ac66906d918f6320863d0a6d101e4f484069027059424b4119a2be204a03bcd9b014a046403b459f8b3e0f52409c40513b92046891856a901f09a47f6480d8b3214da3f3cde7023636fa1cdc51302ca05643f342bb857602041cd46a3857606aa238c6990d460f5202cc05908e1202e80e838520491ff63fe880b2132193c845480b8c9a1944847480987064072403c0350f812016402907306fe41a2402c377070a41ea401ce11172119c62e386710a6d200630a865a8fff))))) (q (q (q (ReplayFast.packedGroup 6 0x103c31f41499746052c0a48dc68c7f18fc49a417d8c4605f2493c2eb124e0b4c5484b8d85be0b4c1768b8c95570954555825297473abc81381471c3d2e1e889903c811b02344ba4a47948e0a5a148c291080a100c4bc49b59ada26d249dc1bb127503a612a825301d24692114c22919212bfe113823e8ed31da457f8c329547010c6cd81009197232c46147e38f6a06dc3f18c25121b2bac13347e394ce12a455147b58fc609ce5c382730f6a39d2139c27304e23a0a3f1c7e3121a3d4c13f8e72967f1b0c59f4b9f936e10140784b918cf60b125c3c27504de09dc7694961801646da219c961208d10c62188f7908663a0a0d3c1a70db61d125c2c35f0bbe0f925c0c74507ce177c1b74adf97ce05e230dc61b15bd2df687083b51cc529664028d5120dd29360b28159092d26f61c189bc8aa7005461345498a920c2c7b685531ed10676233846503391f8606083ea86770cec52640678812019a24ec63102121f82128c30f04a1126e24d849d14b1181e2bc860696ef15dc9594649818219241f3417b87d61d4c0bd4adf95be100c8854435886a20ca5b7c1150fad276e4ed840317a52a6e5c382d5153527462318426823304644e841778336064c0bb4b6b80fe4bba060c0bd01812b7e30d910d178d257e01a8f54916f0fac05e8c3282571b1409541fd8d8607f231fc3f912bd18268ab931c88870d9431f44238846469c45b84ca86770f1c1d7833a822b059c0ad81aa810f021c08a433b86763942160c4430581158627584d71745152618585610aae432221ac6cd0a9105362d791ac821b05340868435089a2b7a21ac10d086a4302221c6090882110c83b4609a11e113483742bfa622183415f414da1de0534862842f21e90b068449095088e41c215fc2c1057e18246164b67a266362259fc6cb0da61b5c41947698b2e1da256fc4372165287608b8643033a31ba3e6cb3f055a28722d9c7cd0b6527164e2829f055a2b7a5b1c17323752d7637a868b0d612d2e32786511cd52cd65b783fb13292ca65b38b95054a2f2254ac4ef02591b6603e86d889bb137454a409b802a026a351cc910d450dee53682ab0e21090e121837a96472bbc1578b1696432df41518bb6963b11943464b1b894e205423d494193220a7c4a048fd803a0314072482791fa28d414f8b5a8bab14e42e9c23b0056174c2ea882682db05b42864b1186be0d942534077814e029400d807694cb2c4449e495394ca0fec4a94b11a5ce25b250cccd51415228e58882ab1145271650382a11431206e40e8eb110363b024a1c9c5055e250a588cd7717352c3603f83aa8f9b1f341a0497b92da25ec157893c95ff01fc0d547d58faa1a4433489188ff708c42684083a34a4c4404142cd8ff60b9c16649a7961a0fec4b8499f94860ab45df42cd93720b344d348d58ec210144cf45bf8b7e2352198c34106621f0249dc1bf036a24ea579d109207501ce7a28f1d1e1a01cc7a34a2d853a28b244bc897092a124c52c4a6985da0b7c5d4472f94d21cba038c01106dd01a603880689217242c807903a95c7031420a4961a096192c827491592e22c445408b13161e2b8c0d8891481232bcc048808f12c12bce557808b13952a968728e2c95472a94551485190a20f520f8c1f1045506760ce81aa959317ac28f47158c7a0a6a1b4cc2506d21c542bc829a9577456c45f42978bc62b2202cc29700b20a52103c20715763f7c102908c957708441048fca840f382473082071c6921fe55d887f041a080c7e54abb95763dfa564c0c304552a5633f8536880f101c075464587aa19a4322488d8c7a0a5a445cc2514cd173e2e78a95111a3d422e7ca951116173a40fc81f1c612b1e1ae8a66958b1594561c1b70c4d1bb63768d910df6157c3144abf844a346a55dcf27040e3d5a559c637261d2aae07482c4954b36847ab82731f011f8e3f18f4082a31bf40a84aa39e96409413e905e953f039412b4a959c3e3d04107902a90830d6c1f2453f878e41d2230ced91eca09a47fd4445a20a1184222853e88c34414420846090d721ac40b4a83841639a253ed03f212d297671f82011fa522ae1be837511551e660968b94870345c41c091108f2b1e5452e879894d73dfc77f82692021298e1978a6294d310141f789ac880f10142034a639916430c1e68e44886310c42258e7894c312a41c847978f2e260a44ecbf114a222745d0443f9eee39ec21f8f8094bb084477548d595c62c6453488d48d7f375c35f4a539d2a3a2476280731d8d1fb607c80f713f50ba63f68b2b15e60ba45414a4da0d60ed47194a498d3a1a444254a47a40e0fa251fc3fb15e128e64a083fb14711ede0cc87b682db05b40b081aa89a704fc269415d82d205740d545e584ae17942d84a3d87de2c724a8c0e5005923e608a8477071a11ea072c0e511f120de2378467072120c649885c4905b451c1c68c6e8a9320b42a446ed8dae1b243304439906e1bb422884388e6b20c439a423da09208f44a883b71c491cce75e8f4f04d23faa2cdc5650d8e1a442e042ff8b360e92124c7330a8609220cec19d05fd28ee2cd83aa94271bcc32d4a118da61b1495549fd948e03cc551459f94720fe451f454d8a9a15aa2cdc59b0b3d27762048bc293a3457c4e883fb17d5276e1fa8ee2937b0dd477249b3864e155c94649af9972335a4d1d3152566) (q (ReplayFast.packedGroup 6 0x102c57e40ab92aa13cc0554057852e015c3ab42cd859a25f2089c113052910de21b8b8720c510de21b9053087640da21bd113086e40ca23cc7ef0951035e0d186d701ae299c3de838b08f126fe4df8063154526fe02180cf1a1d1e4e3c98db2934f191c1934973934e10141f7897292a31e3432e422987ca08a41f349358066080496642a18b2e0a8245ec5eb1e9d22de0ea92c9010a2542119c23303ed223601989b2902744041934753827246921f6c49523a20fb22cfc23b0b3d19c629b85cd017516563558a128b271b3445e91968a1f1a9c19e81e725c6164c96a84438aca07741994359937e10145e1428d916e4c720eec5950ce103ee011801303da02fa002c0fb203200141c1837d200640140b1c0411025001679f81dd007600cc8018e1d18763cfc0ee80331c3a00dc756803b2006000401780fb00563e5480c85710aae34bc2f585810f7e44b438d80050432204c802809506b2401c1eb807b051a110c3a981630a1d204e02a838b00c907760ee8e1d01f630f20eecf3f20323e542b880fb0aae07742c084830f7e400c89680411fde09d475688130b0e0194805838b071e4014122901283bb40642f385eb20363fbc44690070b2e077480182a18ace170a0eecf95203215c479f855719ae0f1c60f87710ee6080438d87031f6e467c26882a103b9223680c8fef1e7e3e542b88557111a400c66b87710ee644b43818095233e1bfc5139004911b40642f5901b1fde3cfc13385e701f600ac2b38a21187e4bdc1008fb70b3217e4446894d144a08b449a4c3f9f2a1cdc89680952572401225bc567253503ee80c8c3f200a0df47ca804f018e3cfc2ab8d2f019a033c0698e1d1fde099c13a870f1d5a025401f8547082a03ec8038173202a0f2c0c28fb7096e02143674c3f9886400c0208c3e98873cfc80c8f950ae20e0c2ab80cf1c3a335c3b98703233e3fbc3288a27855a0a84809838d00b2289a61fcc3f06e61ae261fc38b046e3fbc4518e53104d0dd61ba8da4987b3cfc7f7826704ea1e0c7564c3ba472406a61bc639142525ae49e829f12d530ce57086ad2449288635685c490273fbc00e80111a5e099c79f82751d5a1f5c07d88128e8f03343a3457f908a0e6439c85230afd1e162a8858123ea45aa387c5710f0a44b438787bf03c20a84193490187aa0ccc913818091ff11f49928a668f9b1f3415582a914410dee1bd88ff120130c637a85f082f705ec8a44c2f8d8648c2616c40b139525be53384a903b11dde7de8777208506f65808b0312de2bb40de8b08984f00ac00a801d1b361b8256fcadf02fd01c61a386b90a6201c24e6c53b0a66489c3ce4485939627344a28485135524c623381aa868b29141a28b948db707ec0fa853b0b3a0c4c20c412b8da61b6c095893111c112e601992b5097102360468b0e8e9708047e1464f8e9619443278f86918322fc4604c19a34e043260ac5eb070616ca542c741251e4942540d2cf068d0e5e8109023204e0e5c80e49559502100c2028a8504762552608c12d173130262cb90b6980b07e42664abb95761e52444c8891e85300620a80fb0cc922264448e2097ff321c7d44bf9912e07625f9cdc31ba2080c6df48ad927e22b25f8c2a909cd0b6e16d84c897db3d3465e903687a30f448814beba23a40dc829842f20b1238636288e087a30f4464c90be87a30f441e78e6097d30f941f581a10ed12f96648874497af2c1c207896e888701440624309888616a2182c309060a2d6a315c4430c552f5623584ac868b0d145e34bd384762f464108a7f15f92f062048ab494ff100c583489b92c617e453f482187fe102458a406780ce226a1a2c6ef068914463db86590f6e14420d4c1a910c1119e2338820977f08ec2018a4a95f733a457d4bb98ae207825dbc6c50d9a1ac25dacc911a3e19625d9c55d1aea2112314c56b1b3e18a25d5c66906dd2ea681b907104b63ff2543c4ef09da2a1a5c8c6910d3a191253fc017172128f655384031541237646e8a7f05c22bb246ec2df05d62a5a1bbc4c9123e0ddc20b475784560a5c3ab4891845e13422cdc6cb0d82166a443c2111bd50c6e7f2888711223f920e0d0af080628f20dfc1c1037d0c5e18d83168a7f237429f8e3a93d73c141e98dce93af3a341e98dc08127024c4be40a38e62028a46cc5bd0b76236443a442388461822484c71d236920a64f583fb18211e1e4eb8908837f06fc414425184a21e1a07dc15901f52e3660b8f5496cb16bc322460b8c82182a28dc51b13ed2a469298a9118092d8614f8b6495c719441a44acfa052407470f8f970ae2120a4ebc3ef080a275a548d25309e62b3a4edc9db1196099c187852094ef01fc49940fd83d62b8c07e4a75a5be4c8c32b86550d8d21d6188887493b7464c3da486b88fa21aa481c3f513b5020e2da8082888b11f422241a5879a0692294c2af0a5110865c68a74827704ec21044438bbe110a0f8c6e51a8502ee05d81f091d30bd45b042298b3a08a2068c1d501a120360e9880c824f049c0154847805608ec42348c18ad623a231dc6c30c7522c6315890290eb1bd443a483d82822302412c2a3116115862b0883c809b01342078824926b47f436f85f8921b3f241008e32919b4c8413348cb921a1ed233dc67b24fd0d861b087e09187318453b463f91962334461408783320684043414b926a) (ReplayFast.packedGroup 6 0x3b2a188cecf1cea0c3c6e480330aae46547618357068212d43b98c1b0e06269c744430f819e49cc01e8e751d9e45cc2ee8a5506e63a245298eaf0ae2058c1c68ec31d9600ec57142a587860ebc7668ec70b2e0cf413942118c9a3aba048c26f04b609c4738408d812202344aa4205a0de42340258f56839b073459d8a2b054a1c420e6cb2114d9035e04486a714e9022604486c90dae4aac06b87bd11d9035e044838f0d921b5c95580d6836b06d44ad851a8347015492741958ac600d47fc804b07a61cec3be88c1030902260448cc1032a32342588d2704ba35120cac08919820a046db81cd04d2349a044c2110b6e084465183db011224346a4408981120844651820507b6068c0ca831309d233ec4f282011af90c362aa923c84230c441868a252532081418782fd0d524a9c188830d0476018c5178409104d08161088cd1040a0f6c6a28ca3118a00ec97b873d0ef2149c2dbcadb137e3102102c2051ab209bc6604205840a031c1ed8905187215c495285e70905081610885a7120a08141ed85b706220c3453245b786220c3403183831431081604488bb040908462db86dd0112084445d8cc4842308441078ca68dbb1b7456d89bf188a083462d45b7920a0f6c01a85b7119e331497b873d0ef2149e2aa8526919f16dc1ed830f0626233c2c4858d03ee326c486c3830095233e1ed83d3006a16dc3c9c555182916de1ed830f061a35646d987930ab6330401d820d1ff21cec3be88cf0b6e1a142df48cf9b660f6c62b83d3119d241648288cf937e2b6a45dc20b11763572460c3d3081a45aa26ec58d09b92256140826b1b8e2bac70948198aca1e842ba83328e931e441a085551e9d16462c891910e924bca3a9c817103221ac22790f8830715440c14583a40e4c6c8d0451182ee14421bfc56f06fe160a338c3cd001f003c6f54249923a44bc00980150491003e0078e6b0c1b0104891400f801e0a046e7400f808e477c1e48e65001e39aa13ec1c1047625ca03fc07f01820ea2007c26b04fa386c0078e38814b0ecc052427f8a021832052cc670ce20f2487180a519da43ac3a988951dde09fc840489582e214323a9c6710792438c0ba86710792438c28680a5819e0ecc63383c921c633b42d380a515c22eda052c04518620292338c3cd112901b600b8752804b0094338401f8aba01b2008c01f002122b603189a2846713b411947d585ea35c23bfc33911591d2e05e8ae48bbb020453740bb8bba02ea040c23b01011c566918b1a86631544198463b8dae18ea324c03d0c9116ce58e885689bb156c2d94361802e1372008c01106c105f600b817c8e1f1bd43ea459f8b3e28e2378c56514911a8e5b393488a83376c60f8e20846706ec24a830682930eac53b83a4810317142cc8081038e0bd41194081810212e497d92dd019e15ac0319195045e13440a480b1256630945128d528293228c0ec87091b690206117814912c616640fc808109a23344031874717f608a41e0414980c612bc2cc81f9010212e40118cd10de630dc8f98cf90e8d05160a48ba31c56051475d44e98b32334435144b98aca4bea25ac237137608e42078bc6840b1afc45d86dd040a326a244c489171a0e0c21d44a58812106a244c489182e07fc10583831c1912267648383121910ee6f58f2b040a3b221ecc74b1e9d0f06031823b12050eee020838f00c90ede4aa8a8709ea2caa1b3c567193d0d9637486f117350d5e761834987063b3a0d3c1a7170a177c1f2857905662c44987861a834f0fa41a485df0e8a02f40d0819307ca0d942bc836705662e140d385410a7a14ec2988715068e45cc1db85c30b8e08e4337847106ae14e42528487119e23021dbce590c3608e421d88850636105c1c18b2886af29245c843498bbe14ec2688be485770eec770808f06920aea0c1c5eb07b21f3c1a287ca80db0f0403688450306162c1e0820f097213a45d940a5814a35cc08c408f8692023c1ab83bb1dc10d5e2f38a271d061c3c783408fa4663b8419c808f1dce0d5c1e38dd286af015411d8d64811f3a0c770803b1e0e155c11d85e706f215bc6b087c10f7e1f143e3871b0ef21cfc49092f7069208e47478ec10f6a362412e8287053a00144d48741011e0edc21c43458ade1dfc3818357091215f215dc61b144e3a0c64980cf1ba60f1c25a8afd1e12080410585c51d323b4c35682bb1e061d1c0838515046e0d12513c3831e0d28862ab85eb079a44fc1cc470f91263a3a1ddc0410d720d261b983491dc20e3c1c58f011dce0eec3df912d0e363b04747870b048a362422c8a211df10eee78383491dc20e2c773856f1d060dcc1c78f010aae160c3288ec0876f2b846e943499d063b041b98e8f076e374c1a48f010e1e3bc41e38c1f04021ed412e8e99261200121a4cf070ae23a0c760803b0ca222341a487b504ba08041dd80051d324c2477843b79e0e3a3c2b880611d06018c5138f091d8200ec9238ef10e1e3c0432883490f6a0edc6198f028e1f3a3c7418f071d820dcc1c68ee7009e1c3c04a4a2786e63a0c78383c50f221dcc3818ec11d1e1f445138f01071a3b9a513cec10076158c1a087710e36307c6c4804b04061ed412e82871ba63a6443780049443109c144800492fb00f492344b587a612d24b8c25d000918ae3158832861308ec01583088eaf0aa4522443b92e2))) (q (q (ReplayFast.packedGroup 6 0x1dd401a91b7180e10144a04035929208ec4be8815009e00d211ac5590e0d06b62cb83670b8e143428184c102e6165c04782350ad608e40b9823b12fa165c047823109a20dec0ec89f5118a209c48340d58bda035209dc6dd263903562de823b0056165c23886150d32177436386a90d5a0b2411c80d50abe1b243228609035a0e8409d81cf92364aca0d6c59720a20eac009801b225e1b5c1c6810d14ce234449740d588e21ab42cb80d50c0a18241f5819b020a2c3206ac23b0056165c2de86990d5a1b1c23880d5046208e42ee814908461d2c1f5819b032604140a68659184e301206ac6150bba117430384270572133c0a4408f8aca4c9a027c45d0e822bac027808f215a09d41e38827183d013e13b82811d66341c41383751d6100d611d897d0bce2524027878b006a3d0c7878f610ae203541e58a731ece165c2f785ed067a15247b6858104c21efc79a912d0e364d246c483d7050e0ea4011825081ab3c3c2b88f611e423d0c11c823b12fa00ac2f387851ed6165c2f785ed01aa191c3d082590a3e06b422187bf0c663db4896826126923cd41eb83a9004623c206ac5e71e423c3c2b887851ed608ec01580d50c9a3db42b285c711b21aa45c6839481ab32c45d34035878e00d424187c90ade3c42027c23b12fa179c4a482391ed2217c1e3803501aa165c02740d59e560c6c26e8f84809f3dc478c804f078e3cac03581cf1e9e17bc2f6830b19ae0ca43b880d50e363624143828904a23cea185c23b0056153c18585c709624b4c46c86a904b210ec1ca45278a4a1be411d802b0c3a187c2ba85f08a4b08ec01585250a4e18742dd80898d220222293c527261e364431a8637247223b467a83568a4f14942b286f90caa149c2e345258bda1be411d852508ba366c478c65b0c720952292c7ef0bda1be411d8525022123b66b991728a4b18dc2ac803d00ee099a1f9c59707e6491a232c46507a911ee31b86570a4a11ea46bc6a70b890d0e1c285550685156e01a855b18e5233e3358b88918b109425f88968f531ea45ff48c18b8a179450948bb814a308a44acddb079a3d4242bc02b1862046414880c10e8a107435f463d8c7a0442428d275047d1a36531868d076121362eb83a2906320c44c38405168d20c6117883090670aa414e8a2a9063018c41842ff87aa19d417f4831968208ec2048b4c829f0b540a74743947e25b2104cbf30412083c73745e19dfe37341078e7a84db178411f426b84da09ac15d8269000909ae13587428b233a4c75d8eb71b8e164475a4827a13a0a0440cce930402371a2f0c5e10455205671888951bb5201e17580f303491fe60d392b321e11fb635481d08f530f1c1e28dfc8ed3257455683fd1569022604488188c57022431547478112313a184c08906111cf60448a4c8db3022436c473b8112240238ac08918011c3e04487468a1f022428744438112110a288c0890a211b760448be88daf02245d546cf81122142233c08908cd1b260448b6483a302240e846c78112213203bc08900ed1a6e0448a7481fb022407e468d81121da20cec08903390536044814c8cff02245b7466f811228720b6c08902d9045604481148b6702242d94435811210d2334c0890e1d05ae044816a8ccb022438a465f81121ea2322c0890c89196604488568bff022454f45f5811228ea072c08901c9166e044859a82bb02240ae42ff81120bfa2d0c0890b41179604488308b5302242d44471811211c22eec089106516de04488d68b63022434d439b81120e6a1b6c08906d916be04488148aff02243fc40cb8112032a2b1c0890bfd151e0448546800f0224003455f811219a2297c0890d9d0446044811086670224199452781121b1a292c0890d191486044866e8a37022433245138112197a274c0890cb1137e04485b0897302242d744b18112157a24dc0890a5d125e044852488bb0224290444f8112144a073c08901cd11360448496887b022421e44198112106220ac08908290f5604483d4835702240d54447811224c2187c44f061d0f6e12e82751d510f4e13b82ba879302242f2802311f90f0e583808b154d0b665808b0308ba2c12074c0e9238d07ce0f9867e859f0b6416741db8372076a167c955059e2bea1abc4df12050d4e044819b04462ed20d6c089261e110c0d641b3836628da1a6c29d14510d261548c068657050c07987ed14a1093600a824d10c909ce24d8db48493111c22482ba845349d42688228834b3b3c1a08ec300824abc1a08ec300824a4c765838704e63b442f583411d86010473a855d1d8a15bc0d2857d0423192c89182ba834b15bc195838704e63b442f58e750aba0d0476187bf0f861df41088e9504060c440d2835303060f246e48ec71d9a33b412485f5057508461a08ec3008239d410882731da223c45378dc886270f141894341869239d474482731da20f1476783138bd6224a188c2031b190c3e22682ba842309cc7688211079a033c6e4421180c609cc7688211019e37241078e7484230c3c11d82731da2033c7678dc90aa217ac58383871d964a7473a82bb042215fa187c357047609cc7688ecf0bd62f1a152cbd7081225e2139ccef04e63b0c1528eae84e73abc1888ecf1cea3abc1878dc900660dcc0308e890ae20c4c1008e95069a3b0c40382730bce12e2189c3731366307c3288ec3071e) (ReplayFast.packedGroup 6 0x2bbc5898029161d03be30182550046325c17a86ab150a1a7c34a81d501de186c11f83e924ea27bc2f185f50666181a077c5d726261cea012c603004a03bc12b401f9e96416482e8e29003e411a0aeca05055627da012c02501df005489140258c06095401282f5056e15a43018be70d561a7c34a81d501de08fc305829703de14dc2ac85a5199e1b52077c5690d561a7c34a860303aa15d42ac89cd1095009617a85690d3e1a5430181d5004a05742af864101de15ea0aec1d50c0615a429b86950d3e009417a86ab047e15d42ac89cc804b182c01240d9814e031630181d50032036417c869f0d560bdc52f825704a6008c00e810f02d6089c0ae80c5057222645a2822a844f036417b816b0c06095c01186ab14be1a7c00c81d5044e08ae4e683ac844f036417c82f706aa180c3558adf0326297c12b802302d6245c8d0822b047e1a7c3f2422586621f2427e40c5844e031457f416b81b20bdc30182571b3605aa0f6c22303e905ae06c82f70d561a7c17c80190c06094c12b810f004600543ec81d50c4e273489181fb0f6603c46a9896f110a05aa06cc0190c06089429980d90fb2095c1298023021e49dc0fd8d9b0d7e23bc6a9896f02d7190c6bf827c818b175c06240d98cee484c11285690a66006430181d524d24964915825b046207b406c8a4104aa1d0451280150aa625bc47c921102d6173c14840d98a62248c612891b234e12a40e78d5311de228c1bd8a590e6a083406c425ba4d219dc909823f0a1607e437a86b51296008c52a827f04aa1f9441688ff09521e5413e42258c06006431341498d3a1a442b2814907aa044466e41498292159400c8ac2829317f436986a9002e15942dd8669167e1aa400b85bb0476159434886a7003212a40a4801718e234dc21181931265052611d814921e24b3c20940198c3e006434886a9002e08942dd86150221089600c86a9002e1a44353861d0c3e1bcc3428143044a0f5439d855924d223d431a880d25a6484c5558c71134a0c2c15282d104b62ea2185d2391b7205fa12dc425067236b44cd8beb085e096c80442d18ac22b9c1cb829d05a21104216906c85a32dc426c8b7a854b0a94573908320de41f427f8ff4854b42247bd82632019089600c861f19b9055e11d802b0ae9006630f861d00321b4c0ab86288033006434a822502ca056496886f30572156417b861f054a18dc270851b0c2a06842d2822309d10a9600c82f90d2a0ae411286f30c6e0dac44c8559054a06341d342a582b2059431b826d07c2001c1cd426da5b62142112c22502ae006434a86f30572226417b8559192e18dc17c826d0e1a29c415282b587720aa4419847f14590a9655285eb101d09b617b8c9705f2308453585eb145e368a112c0190c3a187c11281ef057218d40129172844b149c067926a82af006434a861d0c3e0ccc2e981ef24d6033c0ab41ef84320fc42e6415780320bdc34a833300ea174c93581ef09c217ec13e806302ad07be00c86950666174c93586ab05ee0be4427813703de0fc494e8a6310f222d415a88c883df006434a83330ba649ac3558131109d04ce009813280eb089468040198c3a187c3798017003219dc90980750caa1cec2ea85cd157e337c935818d0386144203ac01924264a1c00c8bcf242619dc03a878d031a2afc421415b8b9a03be2ba823e80eb006409a8a150de6484c00b861f1b3e364430a81ef0be249aa00cc15b24d2006403a82a511ea02b464b82d10f2a0ee407785cf092220ca077c15b0de6449400c8075054a05fc13688f5015a325c4d28d91002e018402e862301de215a168c70d05a109b600c80750177005c05d415b8de6187c30e9269003201d40bf8693002e1cec2e68575047e02ee0988a1480eb01d400c86f3224a005c30f818d0db61afc05d88e1222a063437985f50e8a09f205dc0190c3e005c03a818d0db61afc379869307aa17ec13e407586aa00643799125002e187c36586d30c6e1854908863902b6059c968818d0a3606841a986bf0b4a0e9c44c80b905210066943861d0c3e02ec00b8019019e49a48b980750a4e09b205dc0cf0a7619cc8b9897d017621b493542b98d3e1a541ea42a58f6e1aac389428981a2219212cc2a508162f5a0d6cb63185d06761c787da8323014c927415781fe06740ab8190833b03fc35f815903234b4401f922900ca0374387416f81fe49a444084a8827721ac40b8753061e3bea047c47d0ad61ef203fc359009f0ffc616403584760d9c2cb804f0722015401a808f12fa171c971802b0472018403f83a506e204ec0b784c708da04420b7d201096504ee2b58117106e04340e681ad17f101fe1b385970722023c2b5897d0b8e0d7453388d101e20762027c035047625f42f6802b071a0a34027813700fe488c1d083eb032605e4329928f02dd01fe2cb823b0bda0ea44be838d051a013c01a8b6b0472008c00d801306ce079c047802b0bde04ec0c8819d00fd08d63978197055e244c4a2407f8b6601fa0cec0230036004c2d987a7096504ee09b823b005605e409d84bf0cde06740d68761086e1e1a0d6c8d50bed04ee8d6807f88f212ca027c23b006a17b40158239039201742cb806111720c041c6894903ce04ec430928f01da01fc22340358bda06b41c6847d11a613541b3859703ce023c1b985ef047208d44a4823b0592)) (q (ReplayFast.packedGroup 6 0x2de15b834f00f221bc2a181ed04ae2f9c2ff8015021e032c05b413381ee03e44fc4127923200d208bc14501dd044e58f8a0f055e2bc205dc29d140d011e0238019017608ec0158a130112226205dc0470032284c3198c37119649a40238019186e28bc05d86f323e60b242078403090902ee031809f808e00642b5809d8032474a03ad2db0781011e9348b9f036a49a40e1837b01e223bc275822f008e05249138075002e027c04e86bf03f20634288409f82920cfc0fb909280eb0524355801b0225011e934822f0f9a0dec07884eb11de070c11d81b5008e0b2417b809f0a0205d4356817302c223fc8db80bb0b6201d448f84a9022e126c5d740bb91fe190c254845b0bc1027e17b82c9047649a404f91bb0c86020453384a91fba46dc0f184031715027e17b822f0386338c3dd81bd026607d414d811714ce12a44534047a4d20dec07884eb11de070c11d81b5008e1adc0fe833f036e1eec04f87f1223617fc14c409f81020634144809f0c7d011e00b9269045e23bc078837b036a140404e88ff024e1eec05d818d0512011c55d84af02de12a413f81171afe0e9c19d8e5901023792093c643185e12a404088be813b057c04f809d0a8a032a089c1b50226070c14a924d033205e493488e50806211c154812682f305e43af8a62837b16dc08788e4836b49a40da841b08061d820dad269047623520b5c1490fc50416082815b94ae103c0318944820b296c082811f89da2942082c23b128a0fec52792bb0b4e283411c8a37063a0b9c3b291b70fa611f4347860f0ad503be08f8a9913f603bc0828ab10a522aba08fd30b081e047a082c1051542102c5e0823b12b9047e11c8ab4820b03bc031895d020a2a644fd82af093e103c09683fb156a2ab41ae90f102b6047c546415b86ba175c3218c6f0426002c26386f507a9047e031895d020a2a6407789fb13da1d9c3ee82af093e04b408482dd023e1144557410584722ad4031840f12b903be0778ab5081e2f0451e806312b903be11c810501de2ab454c8ab710ba4aec4aa808915720b9c4b040898c2e16ec2de853d01122532082c0ef155a175c11d895d156e27ec245840b15620e8c55040ef84760fec4ae40538fae493a028c05100a619fa076d2ad0ad5039648c86ae81b339ec2298f80812f07242a3406994aa00f46b28abd073a113202bc27507a500a64589318804b01d426f802303da039200fc07924ad006e00d80290c06015c313801f00c6009417a8c5910ce07bc4b740258d52180c014801b00ae007c03180c5266e00943138c2512de299c48f88ee804b006c354806301b1007e355869f0d52015c012801b0052180c5f386951482325c17a80ef0c0609540118a850e8229043138063003e1b3c23a835d02d5007e369891708ee1ecc00f40578c3e006c30181d500c6015c64b82f502b6180c34f802900360094031805704aa1aa464b801d05ea1aac54282b9072233843f28a47047d015e30f802900ad009600d86a900c6009202bc60300d2189a00fc0eb01e2007a00dc6030052006c30f805700d318e431440578036187c00c86ab0d2a1aa4014860317ce1a7c3c68a41192e09543a08a8518a20adc00a801d0dae0d2c02b855300d2255404b85f305b101a6065891e80af006c30f86ab0d2a1aa43018255002a0d2c64b869f003a00a43a08a4118a21b5c15b878d17ce11148be805700d2032c1bb40578c06154c12a401b8052180c00d8c9705ea1ef46948626803700a43018be70d561aa400d805705720a4c92e8569084e041438780c501b23f5c10f8487084e14cc0ec80ed036a255458080f905b106d648f82b7266e475c19085fe81db1cd413a85f2815742ec60f8f7a80af1aa4055802501b2031400d80290c062f9c355925d0a66109c082805704ae008c48b87b303f62454139891e80af0adc17a80ed047e015c24380ff123e025c2f981bc81db175c243891f12e502ae11b80ab0052180c0ea83c106b615a46a980b1114502ae5bb801b8c860ae40148731228e1f64355860301da10a438e83df0d2a1a7c2d7801b1a4100a605584af015600a461584a68157018c01481b5015607be35586a9018a0bec01280d914c607bc11c925f055a25920f7c22d0d3e1a5430181d50c3e156411c835b06420f22055c6ab0d5203140da860304ae008c52f8355004a036434f869503aa02ac0fd85330b3a1cea055ca63110a255450680ab10d106d60da82f50d52009435580d914c600a434f86950c060754078861f02b615620dac6a9004a1aac06c80c50c1e298c17a82b7059209040da888512aa283457780f3062e0a0a014c6a90052089c64b860304aa07bc35482b7044a221434f86ab00460bdc1588a850e821e340ea89cd012e0eac2c84227992e180c12a81ef0d520adc112888500460bdc15886ab150a1d043c686950666025c48b8590844b325c17a869f0c06095400e874114821a540ea8a250c3e0ccc1ad80630cc907be3018a4117ce1aa4077c0cb01b100a6077869f0d2a0754014873b02d74c4c08c40298c062f9c06c86ab04aa008c3a0802501de1a9464b82f5056e2a143c680c50d0a05ac2f3824f0c3e00a420b831b0efe0e0c112416b8c062f9c06c86ab04aa008c3a0802501de1a9464b82f5056e2a143c680c503aa08fc2e6861f00521da41958a2504123afa014cb4912aa) (ReplayFast.packedGroup 6 0x497c4b2889706530ab4035431784aa08e418b8235063b225c0354317847233bc44c825524660e2c01387e921e208a407581a112fa0a6c035891f07290c56820864b20890c4e1738a0c861f0cac037430b87164b3a05fc5ed022215ec0ee4079804601e405f42d985520aac53d42c39b4a0906035844900dd0806037827b2055076613a826f068106b613c82771d0104562aa81d8820b2eec15482ab14f1040660383490699037e50282a91539030e73382011fc102ae2588cb4815309846ec406580ca39140198f6680cb00ec272402f80ca02a41c68063071e00bc01b810101560f9407080df004649d407f80c30fde04148ad82c7022a171411c803508420904019895e822b00ac044926a820b030c01b80ff020a06b4509410580ca02a4031838f071a00bc01b810101564adc06183e501c2038c4a4829104ce105c8ee832f0209030e01b8065015203fc1c68063071e00bc015810101560f94071802324ea195c00c833305a212c46b48537196a4c4c0618681098a480c531810586e60f5c49c81050522221426481d7053e1a8c3f540c380c603fc1c69275091a1a0a055c037005e00ac08080e3003a1b342eb85db18d217ec99180ff01560f8c2698e59066e35ac114829103ae1e02055c6cd01ba038c06f802307ce04542678916815315ac032805d00c600ac1b98037005e0b6407f929f2642040400c86231b2e36448cb8563256e0b0c8ee844f099e030c8eb80a90cc206042b48a63084a0cdc48f80aa8587355c1618b4485b300dc168c0ff00320792166c5310a7a18d43144065806e00bc03280b901fe070c2894065806e00bc9688064806f1dfc01882cd197e00da166c47d0efe00c40178810806f357c01b892a85730c0c12742a58ad2180c0ab4031927e377c0188e7685430cac0d24299847601a2149c6390c210a2630d90f108250a0e127880884ff12bc035420b8dd61b9c57b41ff9d9210ec0ff820b1c19098e44c930e84b7252435f42578ede1f2a12ad233071e094e0208810849f010489188cd0f69090670f8ddd048209dc71e4241a53a38cc71c8017070609541298647049e377401d8e3904820c3212ace330706377401d8e3b0a7e17ac12087c084a7387c6ee856524ba097470a424f9076143c71b42418ae237d211ec1a51af209d412f8f32845729f41158a831f0908ae106888683b30e1437f923b0685014e11581d9008e071c029422b8d5a1a9c3da42278d5a005c34b82270b7a16ec31e42278d5a1a9c3f186a7186d089601180fb04ad08462f68874838f018c10886a70ad6018c0ec86ad038e228c1ff80f0826704cc4fe421f8f7a01aa047c08f00d507660ec86ad0d421a9c3f18c370fc631a44ed42118d421a9c41741d983b216ec2de86ad002e1a5c0888b3f011212a20ecc06b0b7616f435680170d2e044459f808914cd06ae03588a9070e40e20c2cbbf148905ae2e286390bca30da035d05b043e40d4108905b1f3601ac10f9035030a454c0b281d91e961e44449877b07fa1cfc0b58e29229608920b5c21f206a06148a987910ee244c40ec803d07e605ac823916d1f8101ae2f3821f206a061482d915303563d2a010c1d900820d2c0358119071608a411381d50041089e0358290844b4bec7e0416582ca40d410fc04103b244ba0b2d05b02ca084682e8f4b02be3e6a0b2c18502ca3d2a0c2c33900d6243c1e3897d1c51059601d915303b21d243b8913102ca38a401e83f3208e06147e0916d07f2454c82d81ab91263e6a0c2c1651c5205ae8dc806b003e07648a9803b0e921dcc381905b1f36224c19385e70c8e17e417b816a82cb454c01d87490ef61c5c82d81d9126a3f047cd88930bce4bea035d05b018e033c7a58e2902ca155c0408fc1040201ac0c2903522a60f1c4d7418583b2018c1a341659e96033c7148033018e416c82e85510bd606ac44188f7208e08bc0c28164835741741e68e2882cb13447e0415982b205940d54209958207f607f81a483f708245f98e8104023a5a0f7c9850f2d0756150915507c9074e17385bf080a0b320b4c1690cbd06f61c49232836b070c37041998a624aca0c1c845240a288208bc23d022d05e613b897082eb171446b86ad0fc505be026849918250116022924682c3146427e41459cb203ba087c3790f9101be0378dc702c23ac491c81611d6201bc6e380450d7205840878eb080df39cc0378ebf079a3af42a885eb108a0e6439c8523028a4b2a0b0cebd00de3afc739815f1d0d05161b98145257a371a0afc383062501be75e806f1d2633bc7588e7302be0e0c60f820103fe371c75780cf00d20584743406f99de3ac473981d3010216640af806f1d5e3af41c18c1f0f6a098c10585651d36371c01e8079125a3a1c6a381610aa501be7438e7319de3ac40af816f010200ec75e81610f92179c037826b14aa4c120b7c3831d79058675e8e73007615c41b9815f0f221f0460f830d0ee2179c896871b02c23ae41c68eb3012a077c75a821924e6134440c41618c8e192c15d89930a2a3aea0afc3af078e3ad49398dc6828b3af475f85510bd60f347398315041e4bdc1cc89c90b1a3ad474987fb1629043e75f83731d7a01041c5838f00c63acc75c8e73028a371c1e6820f021d0516537897d1d263ad41018182821f3ae475e8ebf0bd62c5444c930f04222c5a065c2b704d5)))) (q (q (q (ReplayFast.packedGroup 6 0xaf4088416983ce08ec6198621021a1e1a081c23d00c208ec0818169014d040e11c80c1184a2acc11d88d501822acc11e803507161c2418e40c1847a4b8c01a80610716015411d802b06e24b8411c81930342030432f826502061c24462806a8207040415a8102873b2354075c70901d601aa132c873249908f611e8c25156617bc6f682390fda2894047423d8bde015436b8e6d2565023e257808e812308f4048806f04f60994798439ba5b628440584399886210fa124ce5309c5036612480d91ec9056672c815b02b22e544578283800e46da0acce590162056c11d8ba506ae02e43a28577073236445fd804f01ee0aa4037815905050e660ad823b04e649bc1578397104a30942048b74871312541c44397890e12b403543958b562dd218cc4951821082e377820b15f1058627e81610a0905660ac830e85bb0c643b387dd05b9053663491f3029909261248e7708963db21c4c4ed0c3211541194383850201ba1bec3f71ea1057613a825d1d55037e0ae82ad01bd01ee485807b23350dee43f8573123d0de643f850b0f2904ee019839e81c7306408680e302750dde1ba8403009d0dd61ba89e3080a013a1bac06317b20ffc027436b81fe215403743678fb210e204fc35d013d0d662e28149014d0d4609c82c4861b15c4186424780aa1b5a0e1c6f32469061e07f879f00dd013e1ac8bf5030e0d443c3823917422c3c0278bc311e6056c154806b06ce2fdc2548bdb06ba2dc43f482470c86070c03080c086cf0d645fa83510f0e08e45d0815b0552061c58782df009e2f0c426889c830f0d645fa804f118a2f0a0aac2a902aa14540c3435986a2179c49c4351809e018c5e1404f809e10245fa404f8476013a1a6c6fd0fc9007e067801e85b71864686405180a2493a10ec5330a86165c42040b186e602c41a5821d24ea154c1ac85d707d606848788259892e129c257847b0fdd08761fa823107ea09641a8834b01620dcc817821d14aa456c55f87f3256e0d34256421d86e60d2c42f8351043a22ac16d435984b20d2c11f42db91660e0c52e425984720d441a583730d0e096411482db09120c8c05883731a46168432d84ae86a726b44a382a3132d0d464df8353137a0d421a9c34b06e60d4c034880286a709ec42f43519daa0df476e434b86e608ec481823b25b61b4c1a8834b0bca31a21a8c0cf04520b6c1a7c23b10410d36612876086970dcc25780b085af154c927873d05ad0d265ac848b14450d167c4906700ae419c01f932102f10d0e251856a82ff130c232411782fe045a1a0ca6700d50cfe11d8862867b1294438400f801e39a2135c5650de21702130cb1504d62c9c27c814304c208dc148426b92aa09ac57b833d24d22cca19ec955067a2cc41358af7038a1bec50b8b270c320c9409782c915d219ac471426b84d60aa450b426b962a0cfc135433d867a2cb43178a17021606ec3748cd9164d098657b833d165a285c2458261236d0cf650b8291067a08dc57b433f89d62c9a19ec33d166227b43b38721184a36a456e433d97a2128c33187df00c6230a15dc2a7093909ae0968b27092a285a130c26115ed027e04f85c4800b001413541d5814e0ec204fc3e5067a1ab41f3819b230e06840c9927503aa08fc93482ba800b001413b809e8577029c346821301de0cac07f830f057609dc73e433d98d21f8a121c53b0485030e3c080c30406083c705433b8742140a102c2051c690cc6880882300d50c4e1c183c50f910c464fa806a85a30b2493f842084c30b8416f8954849b0b4491341ed8aba0c4203cc01300f106ce17b831280631dfc0184071871601c203ec07d03d903160a480c4835f06bc0d941c38046093200ec569199d004600e8010836b0a7c0ad416586fa0d1207ec7d701f904de365863a81cf005c33d40cb81961ed204fc26104f239c2002c2bb000a097c135407f8d3608ec015856525c6171c2218b24802b22f47a8400780fe08ec19883570a2a135419d8137013e039c96d82b30742001c8a088eb11be13dc46d40078386001c26a874702ca005406e80cf03690596472833c81cf135428a833100fe0cec04f813703860d5c05c86cd0bbe1cb43a680e7074205942a580cf067b070c297416583860d5c05c874713c2119c1ab823b17a2171411480cf123d027e09b83570e8e070c05c823b018e1e8c04f80e7067a4b6c36285df067e119c0b2433f8a6a152c30081b70f390cf6237884913c10cee03f823b067613cc1ff8a3c867701fc11d80ef20fe13bc4ee433789624b4a03fc33106ae135430d85d7066e19d4922833b00fe13bc27580ef029230c219dc6f50d5e03543594337866e102c2028bcb09da2f0a19bc33709e20ffc4e3433793aa13b44e54331866e08ec19883ff08120d4219bc33107fe102c4e784d713950cc61988bc509ae2f0a198c405080613644e0823b17bd02a63a88179015237ba150c2a101dd056e0ad8a45023e102452b430f81de03fc187415b823e056a150c0ff05410c4e5e7823b018a21ea08fc239066228dc52888c5023e296c2768313236d047e08f8331118a294451b804701de4734506411f8476251441c833707f6293c2eb811f186201ac04483090951047e51b8337023e04b219bc897084a0cc411d894507f62134527411f823e296a198c23b128a102c522432f997e08ec18bc255062e) (ReplayFast.packedGroup 6 0x1e541bc803d0142011c592408d800e098a044c0070d15021e0038087063501fe37c807e810f001c2f384170992043c0b0407f800e1f941ab4073800e1f92038c417070a0c6a032c4170636247c0b081fb08920452029c56924b900d600385c4805300d411d8029135100d602982af006a08ec9308be080a7061401ac9430053101460d400b8d52005c003800b259e0d5c10e85c2801705240778cef0d22183c003847d016233742f283330c5a002c5e484b5095606bc5ca8c251652318a005c00719ba30241f280630232001e67785ed0052001c005839100fe001c0058391005208ec0158565017e195402940298052002c01a84b7150100d60398065006a00a4003800b047600ac1c8807108fa08e40df80bf00a618b497185c70b2e0874384827d0e5e065c05386eb18c6021c16480e703a5021e38287090476169c3ff82170f060e0a039c065006a00a42f7823b005614942b58801096e2d5a032c035005217bc2f68007001608ec0158cef02b60e4423e8239017e1b2c0328089097e20042ac821d16e609f43978a6909cd019611d800b000e33bc11c81bf005600a405f862d072211f40ad803506e6014c2e392fd0b2e0874039872f032e1bac63182810241014e2f785ed000e08ec01585bb086a12a201ac00b000e014c6778239072200a42f785ed047600ac01a821d00ca18ac40084a880a708e411d805311aa00a42f6800b0056236461285c70b2e08740cb8407010e12dc91c8b7d0c9a43741da8e5e810f001c029823b001623546128a6080a700a42f78007047600ac29280890ad612fc40081e725c612dc2cb83b11b76140c45288b100ad00d60ad872f05460abc0cb87ef0ab22cd2014c029000e002c11c85bd0a6a17bc2f6823b173e1fbc2ac8101119600d41f7840521e20d4a014c0070016159c11c85bd0a6a14c42f6823b0bce00a4878822900ca0354093931108422b3a014c0070016159c11c839108fa16f42f785ed04761cbc01483430f0e065c374805302b60484641817f1039014e11d85670f0e08e4397827d0b7a01c40438709011a1ffc0e982bf2622014a046cae10f06206a043c23b000e002c2b382390e5e09f42de85350a6217b42f392d9051a049c98881d3159d00a6003800b0ace14d429885ed005201c40438709051a4bbc0938023262219f2043c0070016159c1c88525095101c6118926d09a21c22014c567046208ec2de85350a6600a487484d123fa008c41e842b0f0e014e28184368053001c005856704760e44014932b032d00a6003800b0ace056c11d82390e5e09f41c8847d0bde17b429287ef0ab2227c84e878716e6114c273806f029a3792003c029047600ac03887a100161ef400391950161001e00585ed06ae08a411d8289005200ac03887a100d6014c11c8bcd000e229c14c80a7137e05ea029c02900d608ec01580710f42014c11c8bcd183610144d489c705ce0a0a038c00b047600ac10e835680cb002c2eb828d21e100a6005823b06ae0a242eb83eb0342154c12c400b80520e34005402980ca280401492e280cb0194005838d094d01960388c250bde002c2eb80650476015494880290d96021c055865a810f0744128800480e3002c11d838d0aa501961c683d508d2091a014c0290bae002c11d802b071a022418484aa8053002c0de86f5047600ac02a838d1a9a0224948836d026e16bc3368369262a08e434b869105fe118c08b84390399002e11d802b001601940148089008e0d02014c065010e08ec2f6808d01aa4b8c01585ef005205dc97083370f6900a60328087018208ec2f6808d01aa488c0f392e3001600ac01485330aca1e8403840d59ae6286a038c03f00e2054407280eb01c6299c06a40eb87c2059c20a833b039d039611d92e1073a068405e80d1052900a603280c1011a488c11d802b007e188c0f392e30016021c2e381dd0b2e090c970802922e635ac88a408da5c6002c6354065801603949718c6b01ca079c971823b014e002c043802b00e201948cb81dd0aca040c0464065801601c407281e7010e08ec01580650a6615943d080eb02071434071823905d103ae11d80a7011b1ff4548850d01190196060800b00e217bc07292e30476029c2f68373010e179c97e85c70b2e090c970819b032606841b08325059e246c6d38509066a1a347d1806520e21f2484840e5818217b404386f50cd203941af891908ba099a072c5ed0cd21bd4005823b00aa01c41b8853d0af2148417f80e301d5002e060823b00560d8c00585ed0b51002e060835d1566021c11d81e70c420394053850d00161ed40f3823b1b7208e404682e9059e040c08685b5057d0236160808d1c6d040e17482cf12120432075c1d5009d03960608ab3010e08ec0a8835d032e079c559862104761ff413e87870e5e309417388d512a6126403540c1a32a03040cc93150bde17b495987f9048e14f42bc92e324e6465c2bf866901c6121c06ac8d1009d03060438c25018214d42b288ca8183021c02a8c25156608c411c823b068e03046b2821f1692122459484050f3503062f6823b005616643fa887d25fa2cfc29c4087847600ac11e838b00c2021c37a80890d521a6435680d50abe03942f68239042216a425c8077021a07340754087847a01841c5823b005600d40f380c115660d746128103124a20dc0b480870462)) (q (ReplayFast.packedGroup 6 0x2068e6826080eb2f8452582ad14962f7413f407189a21332033c2eb04c1018e5e782f7018a1ada02fc4fb18ed016e7b184d11e4101661ca8b7880a320cc388829f16bd00de2f583128043033c01b8021046e018c11d83c100ea2f445d288e707ae0e6c1148d3f1b2231a42fd8185181211f44bb882502c21a8c2644037845e034c06680cf006e08ec01080631c0623041e08bd10d7e134491788ad05661b642358d90806f08ec01080631c062304067805100c6008402c82c9046e0564701822f14c613440668595006e129c235816c806f018c8cd8a63004208ec8ee803700ca2f4202cc1bd01d90146164802100c608dc12a81591122018c5e980590042095411b8063110a01c40284059846e018c11d8283174901463ab8b9480430f04010805100b2033c05c823700c6019c02d84d504e61e6202dc05101a6033c031805900ce0204046822f00b6017c0be82f703d222140a4808e811b018c5e9408180b2018c1cb8c25046e02040468092817317dc0e3919a8127018c0c2408d80c60d94696808d152e2aa4545831f0e4636a2046c06306ca4704049831f05ca02343b3876b0e421ca40aa409380c62e5a046c7bd025a051c090408180c608dc1b280cf00b2008411d8a0b15da128453f8955024204b40a3854080cf01640108063095e06aa02cc237045e033c010806311460d2c02d823b00b20d3c6128487095a22b41b784d125ba247a028c3c10042018c11d8051016208a4067823711460e5c61280930b8a2212028c0630476033c11b805100b20234049806717c2292c5cc8b6917c60cfc08482e7031d019e06780810bd2018c3de823700c60c141b2806b17aa1c3c4bb8067018202e44128b9a8183016c02f806316b622845b6812d026204fc09e406780b6017c031823b106a28d4098813f00ce04b205cc63100b6017c0318da9104a1c7c4638b9d0f72174409f88ce81270d945058aed161212845858ad7037604b415d868910490236031808d00b308ec19e4051846e033c069805b00be0f0405c80630476309402c8397090e12b45c0836f116e228c4b1891f1041008611b802100a208ec204810480a3008403180508043033c11b8021011b08ec0468821010338b41ec808115490236031838704fd008601080cf0119008603188a3047606743de8020811b018c451808d00de08ec04980c1160e21dc5768b09041604c41a3856900c6282c0dc8a310ece1d6c2408b030e1e30940838ad718160a3c134864e818333bc1178063114622141a385330ad2032c0fb409380c6228c099806e811b016c06982c90082018c20f88dc80a308dc451403380a2425c12790731eb6030471c804b205200cc049808c80a3093c8398f5b205207641279073018238e41e38f5b0066024c0288c1e8127093c04940c18066029c06090972052031c02385c48183030401e803314de223a063c0c1007a00cc0039097111e013c2dc40c1807a093c01980c106e64be405840c19eb6093c8398c1f075e49cc840408d834a09d47ad4033849e41cc04680cf20523d6c01981d8811b41cc0678e39078e031c0408fcf222e3d6a028c08d03fd00ce7ad9097045638e40198fcf032a093c83940339f4a26fc71c8f5b212e211439b871b0aba08ac01989c92102134410c81df20f6093c83980c100960dcc1178050818346842d18085212e38e483983ab0096160c94789d1070102360468f5a81270dcc0d180b0811b00fc00385992052005c12e82771fee42643c685650b8a24b402381ea80ff00ac01e85b906a101ee0038c30809f013c046804f00fe08ec0358029000e226404980e500f6058c23980a30b0e0074002407b847601ec48840938476101a03fc04f0476023411c8b9e809f08e40498029000e22641c6804f257601fa027c23b037e024c06080eb03e21d9c390804f0052001c44c838f08fa2e7c03d815b03b6048c083829b166903ae060804f047606fc0498029071a0e3c23e8373000e065c5cf8b9300f61d9c3b1815b0e421d3c091818b01d61bd461881b30bb2172c68081ef044216143bb40eb97de0fec4ea40c184761cba027c23b037e00a423e80070df2198c95b85d3009e167c060821b021603ac08080f70239040639087ad046503ae5d883fb1371013e0148007256e174c37c8663012611f411d804f1052254c08582df17e1013e04981f10ed61ec4372847d0a3a314c278804e812711f4003823b01d64aec95b89290ba6024c11c81bf0e860b8c3728a310ed61ec462940eb8052001c44c868b071a0e3c23e827d0bae0d341f58229186223bc0d0807b05362bbc58b8b1915b20b4430982dc81cf08ec4bd84051646047a072c007004d03564bd83fb022503064d883fb175901ee003823b00f6286c8cd407f8476175c1f5822901aa068403f829b11a902fe79d8e1b041e405a048c09103ed02ae15b80248143006c3124091887a0c0203fc007110900a603f87bd00fe08ec11c8091015601ac0508028815701fc2574091847602444df807f000e12bc16b87948143102c4bd409184760244034807f046208e42a98a55000e028405584a1110a2afc87481f5019630c459240ab847601fc003855304720244034827f014328944778c25095a121c48f85e108b609d412f819f1e6d024603f823b046208e42a98a55000e02443da8d47184a12b4243839711de) (ReplayFast.packedGroup 6 0x29c0b1800b1f3e410c02091fb0139029e005838b20863d440208f9f22460276005906500d60e1c2ab856b06620dfc3df912d0e161164533408d814e0234053840b1729023641580110325018e008827c80a300642b54027881e009a026c0190016070a00cc04d00f6187c00c8655009a04ac19985931206006402683330cea187c32a812b0de6069c09e85f4809b187c30e814702ae046200ccd910016187430f862902aa465c00c804d007a345409384da809b187c026830b068d013630e861f0c520b3403d804d0016484400d81550b1223d400c818f0016298c0778cf501fe0cac212802f1dfa178404e808d08c1013630e861f019e0144355804d003203fc0d28a0301fe0694207816680a3018c30e861f00a2055c0a380190295018e30e861f00a2055c0a382eb03810146349804d00321bcc1ea83330c6e03fc031806b00de03e402840638d261bcc1ea8637009a0064031805105d61c32031c01901fe1a4c199827104de39ea028c47f092a27fa026c0630de6013405e8559003201440c3840f00f60dd2026c61f0c3a051c0ab804c819f055c03d406380c602f611c837680c719dc34a801901fe018c05e81a502ce103c044837480c703fc03140bd85960b84549409f81ee0e22040c00716b900d600386b4805b001c296402180160082015c0e112a1002e003818f005612dc01a8007071a00b42b28081017a30241d8800a805b00ac25b8007006a027c08c802d0046048493486df01fe0d9c002409f800e06dc01a86ad044e232a021c81f1696214a015c00725ba027c299802b036e33bc021818f023205d41c8835d019d027e00381b719de010c2e18597031e04642b58175013e033e071802c817b001c0cf4043800e159497d85c51812235c0db859b033e0524354804302d623d467780e90996084c31f817f0e1a0efa021c007158900b60038376804f068c154829f019d008e1c6927480230044003834d0bae30c495d8023009e009c035802d0086145c043c04f000e0c0c3ca40439ae63452016c8ed0ad9009e00392bb0022009c5334023800e0d342eb8c31009e0ae2008c04f0022001c2eb8c310a190046003834d1132175c618802d25760044030838d0336013c0c582290046026c3088a6300621d840ad808701de01bc07a83b717d900b6021816d00e61bf400392bb0bae00b40098023017a062c970835d010a001c53384a9040e039c035402d80e61bf400392bb032200fc2eb801100e61b0c00392bb005a4a7c06e8d7f25e20d02021c5d71ae6010c8ba416d80e61bf437a804f060504a62b481292555016611c80590c1a00c411682f90b4e0bcc0f281f70636105c01b816080b300fc8ef817305e60d5439e82f90b4e05b40d0807d052a22140618417079e06d402c416d838a144c0b6406389762a6c0d240218042018a03fc02100fd06be0108b3481ab008406a41ab804208d20d1c021065900ae015854c813f008404f419f80420d620c3c021030d06760108316808b0084022416f804205ba04bc021012d01a60108068818b00840624139805604e20cdc02107750666010924e82c700840b14197804225aa03bc02100ed06560108290832700844da419180422e7a0c7c0210c35062e01587e0830b00ac324409b8042026a0c0c021127505fe010891482fb00840cb4119804204620a5c02102950136010804c82f70084488417780421cba0b6c02b0dc105a6010885a82cf00843cf415d804229ba0acc0211b350556015861482a300845a2414f804227a20a6c021136d051e015835a827f0084607413d8042295209bc02124cd04ce01089de8263008492f412b80561062094c02b0301049e01085b8824700ac2a24121804208fa08fc02103910476010894e822f00844bf402d805600b2089c02112e90446010893c821f00844c4410d8042255a085c02112d10426010898e820f00844c1410380422602080c021133103f601089e681db00844ca40eb8042274a072c0211319035e01089a081a700844f940cf80422642066c02112b1032e0108966818f00844f840c18042267205cc0211315029e01089aa80570084015409d9dfe39840a390f6812717ac338408fa09617ac826406d901e05741be4049804200fc07e401788fa4a8412780210066005c1b98805070a202c0c8825d1fae023a00bc03f049e024c00385650092408c80e8f97085e24843b887730b3644b43c78703048a0c9c80f864700aa264c96f90270d3a157c00b8fe70c060d54406806c802f005c95183dd08b240841b883df066d012601f824f04ba012401d922b1fe63e3c2178114809315940038557002e3e847f886ff0f1a0d5420887bf050e1c6c5dc80490272226c0f9812b04d5024e1279075210a3e9c01d842f022a40aa047c78d1fe102361e287928103001c06b40758476013c0534067800e226202fc02900be292c033836b00ea1bec1ba9269025e023c5f1406780be0dd4525849500d601d45cc8319152a13b4553809d17c5017e1ba8a4b092a0234553805f01022e6202fc08d154e292c02f8be300ce2e3c094837509de0fb40a782d50d761c94116875d160e47dc5a14067954e292c17a80670411017e5258375011a08cc3d58727154e292c1ba82ef00be08dc1e189c2811b292c03a8375008e2f8c04686fb025e023e58382db171d023652582a91731))) (q (q (ReplayFast.packedGroup 6 0x1ed2033c6f705ea19dc00586b100ce01fe0628bce80cf19dc17a8d1100fd010e0b381fc80830104202815a80830224201815a80430084638400789de001a01cc015080600de0da806701d9004600a8023001600dc00280d9002200e402040058716008c01b80150016001400880a3008217ac00384270731010673f82791f0d00de02b8014806708a448f808e802b0dcc0208003006e24843b98703002a01bc005803320ca08040368281068a006c7cf83270c8e1892019c3730016025c0198043000500ce04b8037002a01bc13d809d006602dc399409d812e00dc1b980150046000c8bf82c2812f010401cc5eb000d00de001801500de00e40058f511e1a00dc7a740158082002c00380150082001c04b800300160dcc6d2820d0bd6443c2b98aa4812f00fc020800300160dcc7a889210ee61c0c07090651f3e0c9c323932101fe18949348bcf012e0272070c3730082008c0058f5100d6000c49087730e063e7c40990648083008c020800300d610bc19c800b06e64a8482a8beb1e924a8400180ff02e2012c71340dd814a0aa40bb407381120a7c039402f910a09d40fd402381ba0e3c1b9800b013a008c071919b0016298c04e8e5914e609d413b826f18aa14fc8c591dd0c8e00bc26881fb01c1038e0ad80dd071a0e3c1b9809d07ae002c05a8229110a0c6c20b84c902c21a8c9a482a7126d038661a8a7313661ea206ec09d071a017406e4067881e019a06ec1590309031e0638196804349a401080dd0139008620e80212341037614b808c801b0dfc3df83bd0019035610c808c80bf103c02f40cf881e042a063c40f0185001e00383748187001c13040c1800e041205ec00702dd02e6003826c816b001c0ca40b1800e064a053c007031d029600380b4813b001c08c4099800e28ba04bc00702a10256003828a8127001c60e4091800e3032047c007026d023600381208113001c08e4087800e287a042c007169d020e0038b7e8103001c07e407b800e2d4a03ac007018d01ce00380c080e3001c05c4067800e2dd2032c0071679018e0038a8880b7001c5474055800e2cda027c007159501260038bbc806b001c5c1402d800e2d52014c0071851004e09182948023015c0d68f88801f088c3ba40098236054a003c2390026013c15c8231002600a4007804f00ea047c033930f0022001c024802d13ea00243f9817a805b4c3c04380d500d5003e03a802900220dcc0038231001e179c027838f071a047c01680350ade120c00180551ed629cc78787850132016a02ac5e7001e15bc241800704ea060c0248ede806b003c00380351ec2060c8514035801e001c2f384830ae23c440258faa805b00a41c6838f001e001c0168de11bf2393c0af8e3e805b001c014838f1b0e013c23e801106e6003c2f392ed0f7e1f14896871b0ef200b472c814502b609f40bb82e5104a36246fb87a51bf500b6014804f071a0044009800704fa0c0c12d40138dea01cc13e807b0ba61bd40398067087a01d404480070462018c01680350036013c17d805503520194874801322460ec4078830e80cb084c0614063809e1bd40398067087a01ec03a8089000e08c403182c9124e020435f808313b20a943f9814505ca0232031c6f500e6019c21e807b00ea0224003823100c6020435f82a10b6a340472c82a513b1018e033843d00ea001c3558191110a475c99b80970009015603882fb0282383a007c055000e013c9448029001e00442da8007063609f2007c8bb014a14ac0074055809e0194014815b00220cbc003928900c608c4033823900aa08ac18d808d03560a8c048930f035e0adc124406586e600a202ad03900873d3c832804b1c5901061208002801322140188064800700240018041008601540e5800b1111010e02090390162010a001c009008200a400480411e86163c04280b100aa06640e5806f1c420984200840d0222000c07a8112810b002481c80410087017c2f5800b2075010681c800b207617ac1b98f430b1e3e6422f81830f8e1f0c710873f0efa00f40ae8fbb15e607b4092890b11f6463c0374009813a32fc0048085008a48cc1c5837300d60104891864f00860c541e688450306056c39b848f225a1c2c7ce408580820214891806b0c9e010c219820f019d02160ce83b319da10ca004c09d001201ac020800b010a024c047904b070e2b240c1805f0f8638941c5877d012a019c02790f1261e049c09981ed1f7d0256005808f00d62ff4676856a812702740358041008a024c0538373070e47ec338856b0129029e02f80a704a604c2053c067261e029a049c0850bd6024c71688451f3a1cdc896825501d60ff4206934917920e2c8204085801201ac0058f47010a49cc44a40859e9e0e1c56487bf0e36021204ac32f1805021600580151e9e0e1c02f838b1e8a02542c68f1d0b1202140fc821903be3c3204acf4f00164bac02288851e1a1b44268400980d6002c2c583b3012a00547a78551070e03841c38393107e3d142b781650afa1e243df824b225a00243b6409580d6002c05e820f01ba2a942f5838715921efc6f9912d012a388c070c38b00bd037605e8ced049e080c4df806f05023f1c05b8004817b0ecc05e856b065e04c205ec06b017a033c6768e2c819f157409d40bd8bd60e1c12b87ce813b32fc04e40a7802205f204ec00b1ea2) (ReplayFast.packedGroup 6 0x3cc00280b50016003400b82f503d600741bd40199a320012009c005014e008c00080d31a32035a003c0050002010414f80a70916001c09f88590201001e00280a7004600046128d19029d000e00280a7004600040668d1901950006010802300120004010801300810006002840f016a001c00080210046000c93480291a3200d2009c29f0029000601080010023008c0044003800a013c68c805a8003006401084050082008c00a829f0002000c0498c250121000e00288591a32122c041400186e6000c00d851f0ae21efc38d81e11b120004008830d0716004a00cc005016a008401185ab001e00e468c888a801f002c00740098082127c19440058136002c00f80a7000a009400a814d0182002401380470032037a013c2d9133d00964778310803f026c005856b00a236440538005003e005404c8027004a00262d582ed0011007e06a8e53015a180c00f80610245009e05182a90175009601282a916c10096521829d1465007e112801e803b08640fa400380063c5200dc0031ef9005e0018e7a8027000c7b2401180063dba007c0031efd00360018f568013000c7ae4005802a008c0468061002201446c882fd01f6009a001c0a7002a001401b89bf014e0054002803704de093c12e82770046002c1b982050012005c91580028013093c00583731c7a0d1402590768007000c0258e14800b029c00a8023001600241c580050ae6161c0068041055a05f497f8a6700650036011919700a236442b5800f049a1bec09440058012029c00980050716005413a825d0046002c021801d2316014c022803d00da006c7528e9f1d463a842ae8651085a0032009c009014e00142b4802300a21bb40538023001236441c5801501720372004c0090ae600fc01280a7002a0974011800b00560104156922b02f2462c01781d7011e022405f801300720242009c03f184a004c57a81eb022a01647c9402f802a0974011800b06e627140188c25183e2cbc1e8402b944a4c840c680128013029c00a8057004a09d412e800b06e60184015822d00820ab40048169014201b400d8e9d1d0a019c01d89b28013029c00a802b00820ab4191832104ea0974011800b06e6002401780ab012d00ae053801500ae009413a825d0046002c1b980c111de075c050806d00363a747528e850b5a19441864025814e008c2b580250ae600fc6c88051232e005412e800b00ba003c37d885906423464116802b0e2a007c02081a1053e031c04780ff05e60164274834903c63ed2007c05d007e023418182fd01f6246c068800f089d009605380231b22005403080250092216468c80768093023403c80278526009a012c0a700460144323801504ea09740058373001200bc04b933d056e1bec19080248087005413a825d00160dcc002805300da006c0c18dc480633ffc70b888d1f2100260188d871ff21ce43818043183e002466140439b963b744468e8a8007000c137825d1fe100de137806880370f6c399401183220052004c9eb0fa2275a003c0070042008c20280091a3200dc00a4009881e001c0088021011606c4116801f0082005405780c90e32172439387af00360bc427a8009060d006e0218028800f004404a808b081e01240589265042a1dac0c48729000e02ca00cc019028603fc3da4011803200840458143002226fc01f91210151006600c8021002a06440108023002a022c02a800b009a006c35587d50642017c03e81430a8e010407987e704ba371202fc143008203cc07f81fa80ab050c944404d809a01044df8806809b0064010802300161afc3ca804d00aa08a405e40558032002c35f80230f2a0134533835d017901360528ac7045100b6116801e8043102c02f401f811a013402a802105ea007c03d802c803f010402a804d003e0bcc15882c90302029c41883730dc613b407b8233092a186404f86bd01fe01bc3d687f708ae0a7c3ac866700c6008c6e640638ab6012c3b882850eaa036a026c065011a013403886851aae018c27a80a710b220c404e850700fe0bc40208023092a422203fcad1097a2b4a031c063081e0432026c065011a0084016804d00f7103c0844065811a015602a8040805b00b400c80a7004615aa02ac021014e0154011805080ab216402a8b510916008c68c806b053e2ce202ac06500aa01c405380230ad6183c686883080ab033c03880a710b2008c68c808500aa122c14f806a80cb045c207806480430084207807b0082010e24f82ad013601aa010c0e500e2042441884930086040c155807f021a04b426b8021021d01fe2498acc8087042c005808711d20bd403f810d05d6010a043c11705a61cac934810c80e3021c0388403020d021e05b840f010e0ab406182ed0cf220c205bc40f00f50206020848b0101028e56a8a08809b0bd4026409da622134498b409b8046029a024c2e50091009e0138098811f023c79b409780163aac738820f1b8901261788048811f002c808820f1c31022600590011c2e083c79a406984ea0692033c20304ba09d4748403d807a097c13a8f38807b3a9c12e8e7c803f019c179809b1a22022437d8069232e00f400f82c71a32351c32e403d807a04e2034c067004601a2044c06701120bcc04d870081130224033801100d1022603382f50c49019e4df9289045a04d409786c1058a142c6ab8067164a)) (q (ReplayFast.packedGroup 1 0x1d2002c0050006029c01180010df6198c00c808100e601aa001c0a70022029c00a8005016a029c0118041053e00b4003800f0b56004c934800305d6) (ReplayFast.packedGroup 0 0x1014e008c00180050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26973 : (runProg 6 (evenMask 217) (s26973,get4 s26973 0) p26973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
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
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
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
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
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
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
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
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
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
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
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
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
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
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h48 h68 h76 h84 h86 h88 h102 h104 h106 h112 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s26973 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3986 u86 86),Z7595,(R u1 Z3 1)⟩,⟨Z1082,(R Z4916 u76 76),Z1082,Z1082⟩,⟨(R u40 Z2042 40),(R Z5810 u102 102),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u113 Z2946 113),Z6935,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4294 u86 86),(R Z7709 u116 116),(R u65 Z237 65)⟩,⟨(R u26 Z1308 26),(R (R Z5079 u86 86) u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2244,Z6140,Z2244,Z2244⟩,⟨(R u127 Z3166 127),(R Z7051 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4616 u102 102),(R Z7852 u116 116),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R Z1550 u86 86),(R (R Z5375 u86 86) u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2384,Z6308,Z2384,Z2384⟩,⟨Z3318,Z7166,Z3318,Z3318⟩⟩,⟨⟨Z723,Z4802,Z723,Z723⟩,⟨(R u40 Z1829 40),Z5650,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2670 u20 20),Z6610,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3645,(R Z7286 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4030,(R Z7635 u92 92),(R u65 Z27 65)⟩,⟨(R Z1154 u24 24),(R Z4964 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2128,(R Z5850 u106 106),Z2128,Z2128⟩,⟨(R Z3012 u106 106),(R Z6972 u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z294 u86 86),Z4430,(R Z7738 u116 116),(R Z294 u86 86)⟩,⟨(R u26 Z1398 26),(R Z5148 u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2262,(R Z6184 u82 82),Z2262,Z2262⟩,⟨Z3217,Z7099,Z3217,Z3217⟩⟩,⟨⟨(R Z589 u4 4),(R Z4668 u106 106),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R u88 Z1646 88),(R Z5396 u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2510 49),Z6432,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3434,(R Z7192 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z751 79),Z4837,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1912,(R (R Z5718 u102 102) u106 106),Z1912,Z1912⟩,⟨(R u113 Z2744 113),Z6676,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3737,(R Z7343 u83 83),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4096 u76 76) u106 106),(R (R Z7657 u92 92) u116 116),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1235,(R Z5010 u76 76),Z1235,Z1235⟩,⟨Z2147,(R Z6054 u92 92),Z2147,Z2147⟩,⟨(R u127 Z3062 127),Z6993,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4504,Z7762,(R u79 Z344 79)⟩,⟨Z1495,(R Z5175 u106 106),Z1495,Z1495⟩,⟨Z2326,(R (R Z6222 u82 82) u116 116),Z2326,Z2326⟩,⟨(R u127 Z3248 127),(R Z7117 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4740 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1735,(R Z5466 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2533 113),(R Z6474 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3498,(R (R Z7227 u82 82) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4863,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1934,(R Z5753 u102 102),Z1934,Z1934⟩,⟨(R Z2801 u86 86),(R Z6885 u83 83),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3794,(R Z7429 u92 92),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4160,(R Z7683 u92 92),(R u84 (R u68 Z183 68) 84)⟩,⟨(R u26 Z1292 26),(R Z5031 u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2212 u47 47),Z6100,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3122 u92 92) u116 116),Z7029,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4564 u106 106),Z7811,(R u65 Z440 65)⟩,⟨(R u26 Z1512 26),(R Z5352 u86 86),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2354,(R Z6262 u83 83),Z2354,Z2354⟩,⟨(R u63 Z3265 63),Z7136,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z707,(R Z4761 u106 106),Z707,Z707⟩,⟨Z1798,Z5605,Z1798,Z1798⟩,⟨(R u49 Z2550 49),Z6532,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3613,(R Z7248 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R Z941 u20 20),(R Z4884 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2016,Z5786,Z2016,Z2016⟩,⟨(R u127 Z2850 127),(R Z6908 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3863,Z7484,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4002,Z7619,(R u1 Z8 1)⟩,⟨Z1086,(R (R Z4941 u76 76) u86 86),Z1086,Z1086⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5818 u106 106),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u113 Z2955 113),Z6941,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z247,(R Z4310 u86 86),Z7723,Z247⟩,⟨Z1343,Z5099,Z1343,Z1343⟩,⟨(R u48 Z2248 48),Z6152,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3196,(R Z7057 u83 83),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z518 15),Z4628,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5380 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6338 u116 116),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3325,Z7172,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z732 15),Z4808,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1846,Z5658,Z1846,Z1846⟩,⟨Z2700,(R Z6620 u116 116),Z2700,Z2700⟩,⟨Z3663,(R Z7292 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4044,(R (R Z7640 u92 92) u116 116),(R u65 Z31 65)⟩,⟨Z1171,(R (R Z4982 u76 76) u102 102),Z1171,Z1171⟩,⟨(R Z2134 u106 106),Z5872,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6977 u92 92),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4458,Z7743,(R (R Z298 u86 86) u102 102)⟩,⟨(R u26 Z1406 26),Z5155,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6192 u82 82),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3221,(R Z7104 u116 116),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z621 15),Z4692,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5401 u86 86) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2520 49),(R Z6440 u116 116),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3456,(R Z7198 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z755 79),Z4849,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1920 u102 102),(R Z5724 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2767,Z6686,Z2767,Z2767⟩,⟨Z3758,(R Z7360 u83 83),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z88,(R Z4112 u76 76),(R Z7663 u92 92),Z88⟩,⟨(R u26 Z1242 26),(R Z5015 u76 76),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2151,Z6064,Z2151,Z2151⟩,⟨Z3082,Z6999,Z3082,Z3082⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4518 u102 102),(R Z7767 u116 116),(R (R Z374 u4 4) u24 24)⟩,⟨Z1500,Z5186,Z1500,Z1500⟩,⟨Z2340,(R Z6230 u82 82),Z2340,Z2340⟩,⟨(R u127 Z3252 127),Z7122,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z690,(R (R Z4744 u76 76) u106 106),Z690,Z690⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5478 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2537 113),(R Z6486 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3524,(R (R Z7232 u82 82) u92 92),Z3524,Z3524⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4868 u102 102),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u40 Z1938 40),(R Z5759 u102 102),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6890,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3810,Z7434,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4170,Z7688,(R u1 Z199 1)⟩,⟨(R u26 Z1296 26),(R (R Z5037 u76 76) u106 106),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2223,(R Z6108 u83 83),Z2223,Z2223⟩,⟨(R u63 Z3127 63),(R Z7034 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4580,(R Z7815 u116 116),(R u65 Z449 65)⟩,⟨Z1516,(R Z5360 u86 86),Z1516,Z1516⟩,⟨Z2358,(R Z6278 u83 83),Z2358,Z2358⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7146,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z711,(R Z4784 u86 86),Z711,Z711⟩,⟨Z1812,Z5614,Z1812,Z1812⟩,⟨(R u113 Z2575 113),Z6556,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3617,(R (R Z7254 u82 82) u116 116),Z3617,Z3617⟩⟩,⟨⟨Z1046,Z4892,Z1046,Z1046⟩,⟨(R Z2027 u104 104),(R Z5791 u102 102),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u40 Z2865 40),(R Z6913 u82 82),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3874,(R Z7573 u92 92),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4012,Z7625,(R u65 Z19 65)⟩,⟨Z1096,(R (R (R Z4945 u76 76) u86 86) u106 106),Z1096,Z1096⟩,⟨Z2083,Z5827,Z2083,Z2083⟩,⟨Z2977,Z6945,Z2977,Z2977⟩⟩,⟨⟨Z267,(R Z4334 u102 102),(R Z7727 u116 116),Z267⟩,⟨Z1366,Z5127,Z1366,Z1366⟩,⟨(R u48 Z2253 48),Z6164,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3208,Z7069,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z551 79),Z4644,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5384 u86 86) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6348,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3372,(R (R Z7179 u82 82) u83 83),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z743 79),Z4827,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5679 u102 102),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2719 49),Z6654,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3701,(R Z7322 u83 83),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4070 u76 76),(R Z7644 u92 92),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4989 u76 76),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2139,Z6030,Z2139,Z2139⟩,⟨(R u63 Z3025 63),(R Z6981 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4470,Z7747,(R u15 Z309 15)⟩,⟨Z1447,(R Z5159 u102 102),Z1447,Z1447⟩,⟨Z2295,(R Z6202 u82 82),Z2295,Z2295⟩,⟨Z3225,(R Z7108 u92 92),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z645 79),Z4724,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5415 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),Z6448,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3463,(R (R Z7215 u82 82) u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z760 15),Z4853,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1926 40),Z5731,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2774,Z6700,Z2774,Z2774⟩,⟨Z3762,Z7412,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4120 u76 76),(R Z7673 u92 92),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1282 u90 90),(R (R (R Z5022 u76 76) u102 102) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2155,Z6082,Z2155,Z2155⟩,⟨Z3091,Z7010,Z3091,Z3091⟩⟩,⟨⟨(R u88 Z393 88),Z4534,(R Z7788 u116 116),(R u88 Z393 88)⟩,⟨Z1504,(R Z5321 u86 86),Z1504,Z1504⟩,⟨Z2345,(R Z6242 u83 83),Z2345,Z2345⟩,⟨(R u127 Z3256 127),Z7126,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z695,(R Z4749 u76 76),Z695,Z695⟩,⟨Z1782,Z5498,Z1782,Z1782⟩,⟨(R u49 Z2542 49),Z6496,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3539,(R (R Z7236 u82 82) u92 92),Z3539,Z3539⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4873 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1942,Z5763,Z1942,Z1942⟩,⟨(R u63 Z2826 63),Z6899,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3817,Z7442,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4262 u86 86),Z7693,(R u1 Z212 1)⟩,⟨(R u26 Z1300 26),(R Z5044 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2235,Z6120,Z2235,Z2235⟩,⟨(R u127 Z3151 127),(R Z7040 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z459,(R (R Z4593 u102 102) u106 106),Z7835,Z459⟩,⟨Z1520,(R Z5365 u86 86),Z1520,Z1520⟩,⟨(R u48 Z2362 48),(R Z6288 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7151,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z715,(R (R Z4790 u86 86) u102 102),Z715,Z715⟩,⟨Z1817,(R (R Z5618 u102 102) u106 106),Z1817,Z1817⟩,⟨(R u49 Z2598 49),Z6566,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3632,(R (R Z7262 u82 82) u116 116),Z3632,Z3632⟩⟩,⟨⟨Z1065,Z4901,Z1065,Z1065⟩,⟨(R u40 Z2033 40),(R (R Z5796 u102 102) u106 106),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6917 u83 83),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3880,Z7578,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4020,(R Z7631 u116 116),(R u65 Z23 65)⟩,⟨Z1129,(R (R Z4950 u76 76) u86 86),Z1129,Z1129⟩,⟨Z2096,(R Z5841 u106 106),Z2096,Z2096⟩,⟨(R u26 Z2984 26),Z6966,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z272,Z4360,(R Z7731 u116 116),Z272⟩,⟨(R Z1390 u92 92),(R Z5139 u102 102),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2258,(R (R Z6172 u82 82) u83 83),Z2258,Z2258⟩,⟨Z3212,Z7081,Z3212,Z3212⟩⟩,⟨⟨(R Z562 u76 76),(R Z4654 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1628 u24 24),(R (R Z5389 u86 86) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u48 (R u40 Z2469 40) 48),Z6410,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨Z3393,(R (R (R Z7185 u82 82) u83 83) u116 116),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z747 79),Z4832,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1886,Z5714,Z1886,Z1886⟩,⟨(R u113 Z2733 113),Z6668,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3718,(R (R Z7333 u83 83) u92 92),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4086 u76 76) u102 102),(R (R Z7649 u92 92) u116 116),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5004 u76 76),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2143,(R Z6038 u83 83),Z2143,Z2143⟩,⟨(R u127 Z3051 127),(R Z6989 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4484,Z7758,(R u79 Z335 79)⟩,⟨Z1479,(R Z5164 u102 102),Z1479,Z1479⟩,⟨Z2312,(R Z6214 u82 82),Z2312,Z2312⟩,⟨Z3229,(R Z7113 u92 92),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z656 79),Z4732,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,Z5442,Z1712,Z1712⟩,⟨(R u113 Z2529 113),(R Z6456 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3489,(R Z7223 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z764 15),Z4858,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1930,(R Z5737 u106 106),Z1930,Z1930⟩,⟨Z2779,(R Z6708 u116 116),Z2779,Z2779⟩,⟨Z3767,(R Z7423 u92 92),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,(R Z7678 u92 92),(R u65 Z129 65)⟩,⟨Z1287,(R (R Z5027 u76 76) u102 102),Z1287,Z1287⟩,⟨Z2189,(R Z6092 u116 116),Z2189,Z2189⟩,⟨(R Z3118 u116 116),Z7014,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u1 Z415 1),Z4550,Z7807,(R u1 Z415 1)⟩,⟨Z1508,(R (R Z5343 u86 86) u102 102),Z1508,Z1508⟩,⟨(R u48 Z2350 48),(R Z6252 u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3260 127),Z7132,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z703,Z4755,Z703,Z703⟩,⟨Z1788,Z5592,Z1788,Z1788⟩,⟨(R u49 Z2546 49),(R Z6522 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3566,(R Z7244 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R Z887 u20 20),Z4877,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 Z1978 40),(R Z5771 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2841 127),(R Z6904 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3854,(R Z7458 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4278 u86 86) u102 102),Z7700,(R u65 Z226 65)⟩,⟨(R u26 Z1304 26),(R Z5054 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2240,Z6128,Z2240,Z2240⟩,⟨(R u127 Z3162 127),(R Z7047 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4602 u102 102),Z7845,(R u26 Z478 26)⟩,⟨Z1542,(R Z5371 u86 86),Z1542,Z1542⟩,⟨Z2366,Z6300,Z2366,Z2366⟩,⟨(R u127 Z3295 127),Z7162,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z719,(R Z4796 u86 86),Z719,Z719⟩,⟨Z1821,(R Z5624 u102 102),Z1821,Z1821⟩,⟨(R u113 Z2634 113),Z6584,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3639,(R Z7282 u82 82),Z3639,Z3639⟩⟩,⟨⟨(R Z1072 u86 86),(R Z4911 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R (R Z5801 u102 102) u106 106),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u49 Z2929 49),(R Z6923 u83 83),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨(R Z3974 u76 76),Z7587,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3988 u86 86),Z7596,(R u1 Z4 1)⟩,⟨Z1083,(R Z4918 u76 76),Z1083,Z1083⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z5814 u102 102),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u113 Z2947 113),Z6936,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4296 u86 86),Z7718,(R u65 Z238 65)⟩,⟨(R u26 Z1311 26),(R (R Z5081 u86 86) u106 106),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2245,Z6146,Z2245,Z2245⟩,⟨Z3175,(R Z7052 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4620 u102 102),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5376 u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6328,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3320,Z7169,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z726 15),(R Z4804 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 Z1830 40),Z5651,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R Z2671 u20 20),Z6612,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3649,(R Z7288 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4032,(R Z7637 u92 92),(R u65 Z28 65)⟩,⟨(R u88 Z1158 88),(R Z4979 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2130 u106 106),(R Z5852 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3013 u90 90),(R Z6973 u92 92),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4436 u102 102),Z7739,(R Z295 u102 102)⟩,⟨Z1400,(R Z5150 u106 106),Z1400,Z1400⟩,⟨Z2276,(R (R Z6186 u82 82) u92 92),Z2276,Z2276⟩,⟨Z3218,Z7101,Z3218,Z3218⟩⟩,⟨⟨(R Z590 u4 4),(R Z4670 u106 106),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u88 Z1647 88),(R (R Z5397 u86 86) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2514 49),Z6434,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3437,(R Z7193 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z752 79),Z4838,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1913,(R Z5720 u102 102),Z1913,Z1913⟩,⟨(R u113 Z2745 113),(R Z6680 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3741,(R Z7349 u83 83),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4098 u76 76),(R Z7658 u92 92),(R u65 Z66 65)⟩,⟨(R u26 Z1236 26),(R Z5011 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2148,(R Z6056 u92 92),Z2148,Z2148⟩,⟨(R u127 Z3063 127),Z6996,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4510,Z7764,(R u79 Z346 79)⟩,⟨Z1496,(R Z5176 u106 106),Z1496,Z1496⟩,⟨Z2327,(R (R Z6224 u82 82) u116 116),Z2327,Z2327⟩,⟨(R u127 Z3249 127),Z7118,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z671,(R Z4741 u76 76),Z671,Z671⟩,⟨Z1736,Z5470,Z1736,Z1736⟩,⟨(R u113 Z2534 113),(R Z6476 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3505,(R (R Z7228 u82 82) u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z786 79),Z4865,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 Z1935 40),(R (R Z5754 u102 102) u106 106),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6886,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3795,(R (R Z7431 u92 92) u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),(R Z4162 u106 106),(R Z7684 u92 92),(R u84 (R u68 Z186 68) 84)⟩,⟨(R u26 Z1293 26),(R Z5033 u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2217,(R Z6102 u82 82),Z2217,Z2217⟩,⟨(R (R Z3123 u92 92) u116 116),Z7030,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z441 65),Z4566,(R Z7812 u116 116),(R u65 Z441 65)⟩,⟨(R u26 Z1513 26),(R (R Z5354 u86 86) u102 102),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2355,(R Z6264 u83 83),Z2355,Z2355⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7140,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z708,Z4763,Z708,Z708⟩,⟨Z1799,Z5606,Z1799,Z1799⟩,⟨(R u49 Z2551 49),Z6540,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3614,(R Z7249 u82 82),Z3614,Z3614⟩⟩,⟨⟨Z1025,(R Z4886 u106 106),Z1025,Z1025⟩,⟨Z2019,Z5787,Z2019,Z2019⟩,⟨(R u127 Z2852 127),(R Z6909 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3864,Z7485,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4004,Z7622,(R u1 Z9 1)⟩,⟨Z1093,(R (R Z4942 u76 76) u86 86),Z1093,Z1093⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5820 u106 106),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u113 Z2956 113),Z6942,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z261,(R Z4312 u86 86),(R Z7724 u116 116),Z261⟩,⟨Z1355,Z5117,Z1355,Z1355⟩,⟨(R u48 Z2249 48),Z6156,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3200,(R Z7058 u83 83),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z519 15),Z4632,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5381 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6340 u116 116),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3326,(R (R Z7173 u82 82) u83 83),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z735 15),Z4810,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u68 Z1848 68),Z5660,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u49 Z2706 49),Z6624,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3665,(R Z7296 u83 83),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4046,(R Z7641 u92 92),(R u65 Z32 65)⟩,⟨(R Z1181 u83 83),(R (R Z4984 u76 76) u106 106),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2135,Z5922,Z2135,Z2135⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6978 u92 92),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4460,Z7744,(R (R Z299 u86 86) u102 102)⟩,⟨(R u26 Z1407 26),Z5156,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6194 u82 82),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3222,Z7105,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z622 15),Z4700,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5402 u86 86) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2521 49),Z6442,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3458,(R (R Z7199 u82 82) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z757 79),(R Z4850 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1922 u102 102),(R Z5725 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2768,Z6688,Z2768,Z2768⟩,⟨Z3759,(R Z7368 u83 83),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4114 u76 76),(R (R Z7664 u92 92) u116 116),(R u1 Z101 1)⟩,⟨Z1261,(R Z5018 u76 76),Z1261,Z1261⟩,⟨Z2152,Z6068,Z2152,Z2152⟩,⟨Z3085,Z7000,Z3085,Z3085⟩⟩,⟨⟨(R u88 Z382 88),Z4522,Z7768,(R u88 Z382 88)⟩,⟨(R u26 Z1501 26),Z5190,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2342,(R Z6232 u82 82),Z2342,Z2342⟩,⟨(R u127 Z3253 127),Z7123,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z691,(R Z4745 u76 76),Z691,Z691⟩,⟨(R Z1762 u106 106),(R Z5489 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2538 113),(R Z6488 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3528,(R (R Z7233 u82 82) u92 92),Z3528,Z3528⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4869 u102 102) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1939 40),(R Z5760 u102 102),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2806,Z6891,Z2806,Z2806⟩,⟨Z3811,Z7439,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4172,Z7689,(R u1 Z200 1)⟩,⟨(R u26 Z1297 26),(R (R Z5039 u76 76) u106 106),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2224,Z6110,Z2224,Z2224⟩,⟨(R u63 Z3128 63),(R Z7035 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4586,(R Z7816 u116 116),(R u65 Z450 65)⟩,⟨(R u26 Z1517 26),(R Z5362 u86 86),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u48 Z2359 48),(R Z6280 u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3271 63),Z7147,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z712,(R Z4786 u86 86),Z712,Z712⟩,⟨Z1813,Z5615,Z1813,Z1813⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6558 u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3618,(R Z7255 u82 82),Z3618,Z3618⟩⟩,⟨⟨Z1048,Z4893,Z1048,Z1048⟩,⟨(R Z2028 u104 104),(R Z5793 u102 102),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u40 Z2871 40),(R (R Z6914 u82 82) u116 116),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3875,(R (R Z7575 u92 92) u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4014 u102 102),Z7626,(R u65 Z20 65)⟩,⟨(R Z1097 u24 24),(R (R Z4946 u76 76) u86 86),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2084,Z5835,Z2084,Z2084⟩,⟨(R u26 Z2978 26),(R Z6959 u92 92),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z269,(R Z4336 u102 102),Z7728,Z269⟩,⟨Z1383,(R Z5131 u106 106),Z1383,Z1383⟩,⟨(R u48 Z2254 48),Z6166,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3209,(R Z7070 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z555 79),Z4648,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5385 u86 86) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6404 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3375,(R (R Z7182 u82 82) u83 83),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z744 79),Z4828,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,(R Z5688 u106 106),Z1871,Z1871⟩,⟨(R u113 Z2727 113),Z6656,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3703,(R Z7330 u83 83),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4078 u76 76),(R Z7646 u92 92),(R u1 Z41 1)⟩,⟨(R u88 Z1216 88),(R Z4990 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2140,Z6032,Z2140,Z2140⟩,⟨(R u127 Z3045 127),Z6982,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4474,Z7754,(R u15 Z315 15)⟩,⟨Z1465,(R Z5160 u102 102),Z1465,Z1465⟩,⟨Z2300,(R Z6204 u82 82),Z2300,Z2300⟩,⟨Z3226,(R Z7109 u92 92),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z646 79),Z4726,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5416 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),(R Z6450 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,(R Z7216 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z761 15),Z4854,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1927 40),(R Z5732 u106 106),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2776,(R Z6702 u116 116),Z2776,Z2776⟩,⟨Z3763,Z7419,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4126 u86 86),(R Z7674 u92 92),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1283 u90 90),(R (R Z5023 u76 76) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2156,Z6084,Z2156,Z2156⟩,⟨Z3094,Z7011,Z3094,Z3094⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),Z4542,Z7793,(R u88 (R u68 Z396 68) 88)⟩,⟨(R u26 Z1505 26),(R Z5322 u86 86),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2347,(R Z6244 u83 83),Z2347,Z2347⟩,⟨(R u127 Z3257 127),Z7127,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z696,(R Z4750 u76 76),Z696,Z696⟩,⟨Z1783,Z5506,Z1783,Z1783⟩,⟨(R u49 Z2543 49),Z6512,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3542,(R (R Z7237 u82 82) u92 92),Z3542,Z3542⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4874 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1943,Z5765,Z1943,Z1943⟩,⟨(R u127 Z2834 127),Z6900,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3823,Z7444,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4266 u86 86),(R Z7694 u116 116),(R u1 Z213 1)⟩,⟨(R u26 Z1301 26),(R Z5045 u76 76),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2236,(R Z6122 u92 92),Z2236,Z2236⟩,⟨(R u127 Z3152 127),(R (R Z7041 u82 82) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4594 u102 102) u106 106),Z7836,(R u26 Z471 26)⟩,⟨Z1529,(R (R Z5366 u86 86) u106 106),Z1529,Z1529⟩,⟨(R u48 Z2363 48),(R Z6290 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3291 127),Z7158,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z716,(R Z4791 u86 86),Z716,Z716⟩,⟨Z1818,(R Z5619 u102 102),Z1818,Z1818⟩,⟨(R u49 Z2606 49),Z6568,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3633,(R Z7263 u82 82),Z3633,Z3633⟩⟩,⟨⟨Z1069,Z4903,Z1069,Z1069⟩,⟨(R u40 Z2034 40),(R (R Z5797 u102 102) u106 106),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2912,(R (R Z6920 u83 83) u92 92),Z2912,Z2912⟩,⟨Z3881,Z7582,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4022 u106 106),Z7632,(R u65 Z24 65)⟩,⟨Z1141,(R (R Z4951 u76 76) u86 86),Z1141,Z1141⟩,⟨Z2105,(R Z5842 u106 106),Z2105,Z2105⟩,⟨Z2986,(R Z6968 u116 116),Z2986,Z2986⟩⟩,⟨⟨Z273,Z4368,Z7735,Z273⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5141 u106 106),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u48 Z2259 48),(R Z6174 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3213,(R Z7095 u92 92),Z3213,Z3213⟩⟩,⟨⟨Z581,(R Z4656 u106 106),Z581,Z581⟩,⟨Z1629,(R (R Z5390 u86 86) u106 106),Z1629,Z1629⟩,⟨(R u48 (R u40 Z2472 40) 48),Z6412,(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨Z3395,(R (R Z7186 u82 82) u83 83),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z748 79),Z4833,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1893,Z5715,Z1893,Z1893⟩,⟨(R u113 Z2738 113),Z6670,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3719,(R (R Z7338 u83 83) u92 92),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4088 u76 76) u102 102),(R Z7650 u92 92),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5005 u76 76) u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2144,(R Z6040 u83 83),Z2144,Z2144⟩,⟨(R u127 Z3056 127),Z6990,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4488 u106 106),Z7759,(R u79 Z340 79)⟩,⟨Z1481,Z5169,Z1481,Z1481⟩,⟨Z2313,(R Z6216 u82 82),Z2313,Z2313⟩,⟨(R u63 Z3232 63),(R Z7114 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4733 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1729,(R Z5447 u106 106),Z1729,Z1729⟩,⟨(R u113 Z2530 113),(R Z6460 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3491,(R (R Z7224 u82 82) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z4859 u102 102),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1931,Z5750,Z1931,Z1931⟩,⟨Z2781,Z6710,Z2781,Z2781⟩,⟨Z3769,(R Z7424 u92 92),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z4146,(R (R Z7679 u92 92) u116 116),(R u84 (R u68 Z173 68) 84)⟩,⟨(R u26 Z1289 26),(R (R Z5028 u76 76) u102 102),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2191,Z6094,Z2191,Z2191⟩,⟨(R (R Z3119 u92 92) u116 116),Z7015,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4554 u102 102),Z7808,(R u1 Z426 1)⟩,⟨Z1509,(R (R Z5345 u86 86) u106 106),Z1509,Z1509⟩,⟨(R u48 Z2351 48),(R Z6254 u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3261 127),Z7133,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z704,Z4757,Z704,Z704⟩,⟨Z1789,Z5598,Z1789,Z1789⟩,⟨(R u49 Z2547 49),(R Z6524 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3575,(R (R Z7245 u82 82) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z936,Z4878,Z936,Z936⟩,⟨(R u40 Z1981 40),(R Z5772 u106 106),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u127 Z2846 127),(R (R Z6905 u82 82) u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3858,Z7459,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4280 u86 86) u102 102),(R Z7702 u116 116),(R u65 Z227 65)⟩,⟨(R u26 Z1305 26),(R Z5056 u76 76),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2241,Z6130,Z2241,Z2241⟩,⟨(R u127 Z3163 127),(R Z7048 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4604 u102 102),(R Z7846 u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5372 u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2367,(R Z6302 u92 92),Z2367,Z2367⟩,⟨(R u127 Z3297 127),Z7163,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z720,(R Z4797 u86 86),Z720,Z720⟩,⟨(R u40 Z1823 40),(R Z5633 u106 106),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2645 u83 83) u116 116),Z6588,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3641,(R Z7283 u82 82),Z3641,Z3641⟩⟩,⟨⟨(R Z1074 u86 86),(R (R Z4912 u76 76) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5804 u102 102),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u49 Z2932 49),(R Z6924 u83 83),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨(R Z3976 u76 76),Z7592,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3990,Z7604,(R u1 Z6 1)⟩,⟨Z1084,(R Z4919 u76 76),Z1084,Z1084⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z5816 u102 102),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u113 Z2952 113),Z6937,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4302 u86 86),Z7721,(R u65 Z239 65)⟩,⟨(R u26 Z1313 26),(R Z5085 u86 86),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2246,Z6148,Z2246,Z2246⟩,⟨Z3177,(R Z7055 u83 83),Z3177,Z3177⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4621 u106 106),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5377 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6330,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3322,(R Z7170 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z727 15),Z4805,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1832,(R Z5654 u102 102),Z1832,Z1832⟩,⟨(R Z2672 u20 20),Z6616,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3651,(R (R Z7290 u82 82) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4038,(R Z7638 u92 92),(R u65 Z29 65)⟩,⟨(R u88 Z1159 88),(R Z4980 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2131 u106 106),Z5860,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6974 u92 92),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4440,Z7740,(R (R Z296 u86 86) u102 102)⟩,⟨Z1401,Z5152,Z1401,Z1401⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z6188 u82 82) u92 92),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3219,Z7102,Z3219,Z3219⟩⟩,⟨⟨(R Z591 u4 4),(R Z4672 u106 106),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R Z1655 u92 92),(R (R Z5398 u86 86) u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2515 49),Z6436,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3451,(R Z7196 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z753 79),Z4844,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1918 u102 102),(R Z5722 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2750,Z6682,Z2750,Z2750⟩,⟨Z3745,(R (R Z7350 u83 83) u116 116),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4100 u76 76),(R Z7659 u92 92),(R u65 Z68 65)⟩,⟨(R u26 Z1239 26),(R (R Z5012 u76 76) u102 102),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2149,Z6058,Z2149,Z2149⟩,⟨Z3068,Z6997,Z3068,Z3068⟩⟩,⟨⟨Z349,Z4512,Z7765,Z349⟩,⟨Z1497,(R Z5177 u106 106),Z1497,Z1497⟩,⟨Z2329,(R Z6226 u82 82),Z2329,Z2329⟩,⟨(R u127 Z3250 127),Z7119,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z688,(R (R Z4742 u76 76) u102 102),Z688,Z688⟩,⟨Z1737,(R Z5473 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2535 113),(R (R Z6482 u92 92) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3506,(R (R Z7229 u82 82) u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z787 79),Z4866,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 Z1936 40),(R Z5756 u102 102),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6888,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3799,(R Z7432 u92 92),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),(R Z4164 u106 106),(R (R Z7685 u92 92) u116 116),(R (R u68 Z189 68) u76 76)⟩,⟨(R u26 Z1294 26),(R Z5035 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2218,(R Z6104 u82 82),Z2218,Z2218⟩,⟨Z3124,(R Z7031 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z446 65),Z4568,Z7813,(R u65 Z446 65)⟩,⟨Z1514,(R (R Z5356 u86 86) u106 106),Z1514,Z1514⟩,⟨Z2356,(R Z6272 u83 83),Z2356,Z2356⟩,⟨(R u63 Z3268 63),(R Z7142 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z709,Z4765,Z709,Z709⟩,⟨Z1808,Z5607,Z1808,Z1808⟩,⟨(R u113 Z2572 113),Z6548,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3615,(R Z7252 u82 82),Z3615,Z3615⟩⟩,⟨⟨Z1027,Z4889,Z1027,Z1027⟩,⟨(R Z2024 u104 104),(R (R Z5789 u102 102) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2855,(R Z6911 u82 82),Z2855,Z2855⟩,⟨Z3866,(R Z7486 u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4006,Z7623,(R u1 Z12 1)⟩,⟨Z1094,(R (R (R Z4943 u76 76) u86 86) u102 102),Z1094,Z1094⟩,⟨(R u40 Z2049 40),(R Z5821 u106 106),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u113 Z2958 113),(R Z6943 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z262,Z4320,Z7725,Z262⟩,⟨Z1356,(R Z5118 u102 102),Z1356,Z1356⟩,⟨Z2251,(R Z6158 u116 116),Z2251,Z2251⟩,⟨Z3201,(R Z7066 u83 83),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z531 15),Z4638,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5382 u86 86) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6344,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨Z3327,(R (R (R Z7176 u82 82) u83 83) u92 92),Z3327,Z3327⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4811,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u68 Z1853 68),Z5662,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u49 Z2707 49),Z6626,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3668,(R Z7305 u83 83),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4048,(R Z7642 u92 92),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4985 u76 76),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2137,Z5930,Z2137,Z2137⟩,⟨Z3018,(R (R Z6979 u92 92) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z300,Z4466,(R Z7745 u116 116),Z300⟩,⟨(R u26 Z1410 26),(R Z5157 u102 102),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6196 u82 82),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3223,Z7106,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z633 15),Z4706,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5405 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2522 49),Z6444,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3460,(R Z7200 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z758,Z4851,Z758,Z758⟩,⟨Z1923,Z5726,Z1923,Z1923⟩,⟨Z2769,(R Z6692 u116 116),Z2769,Z2769⟩,⟨Z3760,(R Z7394 u83 83),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4116 u76 76),(R Z7665 u92 92),(R u1 Z103 1)⟩,⟨Z1273,(R Z5019 u76 76),Z1273,Z1273⟩,⟨Z2153,Z6072,Z2153,Z2153⟩,⟨Z3086,(R Z7006 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z4524,Z7770,(R u88 (R u68 Z385 68) 88)⟩,⟨Z1502,Z5191,Z1502,Z1502⟩,⟨Z2343,(R Z6234 u83 83),Z2343,Z2343⟩,⟨(R u127 Z3254 127),Z7124,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z692,(R Z4746 u76 76),Z692,Z692⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5491 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2540 113),(R Z6490 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3531,(R (R Z7234 u82 82) u92 92),Z3531,Z3531⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4870 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1940 40),(R Z5761 u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u63 Z2815 63),Z6896,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3813,Z7440,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4186,Z7691,(R u1 Z201 1)⟩,⟨(R u26 Z1298 26),(R (R Z5040 u76 76) u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2229,Z6112,Z2229,Z2229⟩,⟨(R u63 Z3138 63),Z7036,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4590 u102 102),Z7817,(R u65 Z452 65)⟩,⟨(R u26 Z1518 26),(R Z5363 u86 86),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u48 Z2360 48),(R (R Z6282 u83 83) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7148,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z713,(R Z4788 u86 86),Z713,Z713⟩,⟨Z1814,Z5616,Z1814,Z1814⟩,⟨Z2594,(R Z6560 u116 116),Z2594,Z2594⟩,⟨Z3619,(R Z7256 u82 82),Z3619,Z3619⟩⟩,⟨⟨Z1063,Z4895,Z1063,Z1063⟩,⟨Z2029,(R Z5794 u102 102),Z2029,Z2029⟩,⟨(R u88 Z2889 88),(R Z6915 u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3878,(R Z7576 u92 92),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4016 u102 102),Z7629,(R u65 Z21 65)⟩,⟨(R Z1098 u24 24),(R (R Z4947 u76 76) u86 86),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2089,(R Z5838 u106 106),Z2089,Z2089⟩,⟨Z2979,Z6960,Z2979,Z2979⟩⟩,⟨⟨Z270,(R Z4344 u106 106),Z7729,Z270⟩,⟨(R (R Z1388 u83 83) u92 92),Z5137,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u48 Z2255 48),Z6168,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3210,Z7071,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z556 79),(R Z4652 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1606,(R (R Z5387 u86 86) u102 102),Z1606,Z1606⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6406,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3378,(R (R Z7183 u82 82) u83 83),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z745 79),(R Z4829 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1873,(R Z5708 u102 102),Z1873,Z1873⟩,⟨(R u113 Z2731 113),Z6660,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3708,(R Z7331 u83 83),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4082 u76 76),(R Z7647 u92 92),(R u1 Z42 1)⟩,⟨(R u88 Z1218 88),(R Z5002 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2141,(R Z6034 u82 82),Z2141,Z2141⟩,⟨(R u127 Z3049 127),Z6987,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4478 u102 102),Z7755,(R u15 Z318 15)⟩,⟨Z1471,(R Z5162 u102 102),Z1471,Z1471⟩,⟨Z2302,(R Z6210 u82 82),Z2302,Z2302⟩,⟨Z3227,(R Z7110 u92 92),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z647 79),Z4728,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5436 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6452 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3467,(R Z7217 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4856,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u40 Z1928 40),(R Z5733 u106 106),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2777,(R Z6704 u116 116),Z2777,Z2777⟩,⟨Z3764,Z7421,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4138,(R Z7676 u92 92),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1285 u90 90),(R (R Z5024 u76 76) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2159,Z6088,Z2159,Z2159⟩,⟨Z3100,Z7012,Z3100,Z3100⟩⟩,⟨⟨Z406,Z4544,Z7803,Z406⟩,⟨(R u26 Z1506 26),(R Z5341 u86 86),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2348,(R (R Z6248 u83 83) u92 92),Z2348,Z2348⟩,⟨(R u127 Z3258 127),Z7128,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z697,(R Z4752 u86 86),Z697,Z697⟩,⟨Z1785,Z5507,Z1785,Z1785⟩,⟨(R u49 Z2544 49),Z6514,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3553,(R Z7238 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4875 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1944,(R Z5768 u106 106),Z1944,Z1944⟩,⟨(R u127 Z2837 127),(R (R Z6901 u82 82) u83 83),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3830,(R Z7450 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4270 u86 86),Z7695,(R u65 Z221 65)⟩,⟨(R u26 Z1302 26),(R Z5046 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2237,(R Z6124 u92 92),Z2237,Z2237⟩,⟨(R u127 Z3153 127),(R Z7042 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z472,(R (R Z4596 u102 102) u106 106),Z7839,Z472⟩,⟨Z1530,(R Z5368 u86 86),Z1530,Z1530⟩,⟨(R u48 Z2364 48),(R Z6292 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3292 127),Z7159,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z717,(R (R Z4792 u86 86) u106 106),Z717,Z717⟩,⟨(R u40 Z1819 40),(R Z5622 u102 102),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2610 49),Z6572,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3635,(R Z7267 u82 82),Z3635,Z3635⟩⟩,⟨⟨(R Z1070 u86 86),(R (R Z4905 u76 76) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R (R Z5799 u102 102) u106 106),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u49 Z2920 49),(R Z6921 u83 83),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3885,Z7583,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4024 u106 106),(R Z7633 u92 92),(R u65 Z25 65)⟩,⟨Z1142,(R Z4955 u76 76),Z1142,Z1142⟩,⟨Z2107,(R Z5844 u106 106),Z2107,Z2107⟩,⟨Z2992,Z6970,Z2992,Z2992⟩⟩,⟨⟨Z275,Z4422,Z7736,Z275⟩,⟨(R u26 Z1395 26),Z5146,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u48 Z2260 48),(R Z6176 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3214,Z7097,Z3214,Z3214⟩⟩,⟨⟨(R Z587 u4 4),(R Z4664 u106 106),(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R Z1630 u24 24),(R Z5394 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6428,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3397,(R (R Z7190 u82 82) u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z749 79),Z4835,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1894,Z5716,Z1894,Z1894⟩,⟨(R u113 Z2739 113),Z6672,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3733,(R (R (R Z7340 u83 83) u92 92) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4092 u76 76),(R Z7651 u92 92),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u88 Z1228 88),(R Z5006 u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2145,Z6050,Z2145,Z2145⟩,⟨(R u127 Z3057 127),Z6991,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4496,(R Z7760 u116 116),(R u79 Z341 79)⟩,⟨Z1482,(R Z5172 u106 106),Z1482,Z1482⟩,⟨(R Z2318 u47 47),(R Z6218 u82 82),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3237 63),(R (R Z7115 u92 92) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4735 u76 76) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1730,Z5451,Z1730,Z1730⟩,⟨(R u113 Z2531 113),(R Z6464 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,(R Z7225 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z766 15),Z4860,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1932,Z5751,Z1932,Z1932⟩,⟨Z2790,Z6712,Z2790,Z2790⟩,⟨Z3773,(R Z7425 u92 92),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),(R Z4154 u102 102),(R Z7680 u92 92),(R u84 (R u68 Z177 68) 84)⟩,⟨(R u26 Z1290 26),(R (R Z5029 u76 76) u106 106),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2203,Z6096,Z2203,Z2203⟩,⟨(R Z3120 u92 92),Z7027,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u65 Z434 65),Z4560,(R Z7809 u116 116),(R u65 Z434 65)⟩,⟨Z1510,(R Z5349 u86 86),Z1510,Z1510⟩,⟨(R u48 Z2352 48),(R Z6256 u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3262 127),(R Z7134 u116 116),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z705,(R Z4759 u102 102),Z705,Z705⟩,⟨Z1796,(R Z5599 u102 102),Z1796,Z1796⟩,⟨(R u49 Z2548 49),Z6526,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3589,(R Z7246 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R Z939 u20 20),Z4880,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u40 Z1983 40),Z5777,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z2847 127),(R Z6906 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3860,Z7479,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4288 u86 86) u106 106),Z7707,(R u65 Z232 65)⟩,⟨(R u26 Z1306 26),(R Z5076 u86 86),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2242,Z6132,Z2242,Z2242⟩,⟨(R u127 Z3164 127),(R Z7049 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4610 u102 102),Z7848,(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5373 u86 86) u102 102),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2368,(R Z6304 u92 92),Z2368,Z2368⟩,⟨(R u127 Z3299 127),(R Z7164 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z721,(R Z4798 u86 86),Z721,Z721⟩,⟨(R u40 Z1824 40),(R Z5636 u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2668,(R Z6592 u116 116),Z2668,Z2668⟩,⟨Z3642,(R (R Z7284 u82 82) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z1075,(R Z4913 u76 76),Z1075,Z1075⟩,⟨(R u40 Z2040 40),(R Z5805 u102 102),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2940 113),(R Z6930 u83 83),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3978,Z7593,Z3978,Z3978⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4000,Z7611,(R u1 Z7 1)⟩,⟨Z1085,(R (R Z4939 u76 76) u86 86),Z1085,Z1085⟩,⟨(R u40 Z2046 40),(R Z5817 u106 106),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u113 Z2953 113),Z6940,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z244,(R Z4306 u86 86),Z7722,Z244⟩,⟨Z1341,(R Z5087 u86 86),Z1341,Z1341⟩,⟨(R u48 Z2247 48),Z6150,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3194,(R (R Z7056 u83 83) u92 92),Z3194,Z3194⟩⟩,⟨⟨Z512,(R Z4624 u106 106),Z512,Z512⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5379 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6336,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3324,(R Z7171 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z731 15),(R Z4806 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1835 40),(R Z5656 u106 106),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2673 u20 20),(R Z6618 u116 116),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3661,(R (R Z7291 u82 82) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4040,(R Z7639 u92 92),(R u65 Z30 65)⟩,⟨(R u88 Z1165 88),(R Z4981 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2133 u106 106),Z5867,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6976 u92 92),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4444 u106 106),Z7742,(R (R Z297 u86 86) u102 102)⟩,⟨Z1404,Z5154,Z1404,Z1404⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6190 u82 82),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3220,Z7103,Z3220,Z3220⟩⟩,⟨⟨Z618,Z4684,Z618,Z618⟩,⟨Z1659,(R (R Z5400 u86 86) u106 106),Z1659,Z1659⟩,⟨(R u49 Z2518 49),(R Z6438 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3452,(R Z7197 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z754 79),Z4848,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1919 u102 102),(R Z5723 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2753,Z6684,Z2753,Z2753⟩,⟨Z3756,(R Z7351 u83 83),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4110 u76 76),(R Z7662 u92 92),(R u65 Z70 65)⟩,⟨(R u26 Z1241 26),(R (R Z5014 u76 76) u106 106),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2150,Z6060,Z2150,Z2150⟩,⟨Z3071,(R Z6998 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z353,Z4514,(R Z7766 u116 116),Z353⟩,⟨Z1499,Z5184,Z1499,Z1499⟩,⟨Z2338,(R Z6228 u82 82),Z2338,Z2338⟩,⟨(R u127 Z3251 127),Z7120,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z689,(R Z4743 u76 76),Z689,Z689⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5474 u102 102) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2536 113),(R (R Z6484 u92 92) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3517,(R (R Z7230 u82 82) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z792 79),Z4867,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u40 Z1937 40),(R Z5758 u102 102),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6889 u92 92),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3800,(R Z7433 u92 92),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z194,Z4168,(R Z7687 u92 92),Z194⟩,⟨(R u26 Z1295 26),(R (R Z5036 u76 76) u106 106),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2219,(R Z6106 u83 83),Z2219,Z2219⟩,⟨(R u63 Z3125 63),Z7032,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4578,Z7814,(R u65 Z447 65)⟩,⟨Z1515,(R Z5358 u86 86),Z1515,Z1515⟩,⟨Z2357,(R Z6276 u83 83),Z2357,Z2357⟩,⟨(R u63 Z3269 63),Z7144,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z710,Z4766,Z710,Z710⟩,⟨Z1810,(R Z5608 u102 102),Z1810,Z1810⟩,⟨(R u113 Z2573 113),Z6552,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3616,(R Z7253 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z1032,Z4891,Z1032,Z1032⟩,⟨(R Z2025 u104 104),(R Z5790 u102 102),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2859,(R Z6912 u82 82),Z2859,Z2859⟩,⟨Z3873,(R Z7567 u92 92),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4008,(R Z7624 u116 116),(R u1 Z18 1)⟩,⟨Z1095,(R (R Z4944 u76 76) u86 86),Z1095,Z1095⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5822 u106 106),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z2965,Z6944,Z2965,Z2965⟩⟩,⟨⟨Z263,Z4330,Z7726,Z263⟩,⟨Z1364,Z5124,Z1364,Z1364⟩,⟨Z2252,(R Z6160 u116 116),Z2252,Z2252⟩,⟨Z3203,(R Z7067 u83 83),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z550 79),Z4640,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5383 u86 86) u102 102) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6346,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3328,(R (R Z7178 u82 82) u83 83),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z742 79),Z4812,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u68 Z1859 68),Z5669,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u49 Z2713 49),Z6628,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3697,(R Z7321 u83 83),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4058 u76 76) u86 86),(R Z7643 u92 92),Z35⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4988 u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2138,(R Z5942 u116 116),Z2138,Z2138⟩,⟨(R u63 Z3024 63),(R Z6980 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4468,Z7746,(R u15 Z308 15)⟩,⟨Z1413,(R (R Z5158 u102 102) u106 106),Z1413,Z1413⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6200 u82 82),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3224,(R Z7107 u92 92),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z634 15),Z4708,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5406 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6446,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3462,(R Z7201 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z759 15),(R Z4852 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1925 40),Z5729,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2773,Z6696,Z2773,Z2773⟩,⟨Z3761,(R Z7411 u92 92),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4118 u76 76),(R Z7666 u92 92),(R u1 Z104 1)⟩,⟨Z1280,(R (R Z5021 u76 76) u102 102),Z1280,Z1280⟩,⟨Z2154,Z6080,Z2154,Z2154⟩,⟨Z3087,Z7007,Z3087,Z3087⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R Z4526 u106 106),Z7786,(R u88 (R u68 Z391 68) 88)⟩,⟨Z1503,Z5192,Z1503,Z1503⟩,⟨Z2344,(R Z6236 u83 83),Z2344,Z2344⟩,⟨(R u127 Z3255 127),(R Z7125 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z694,(R Z4748 u76 76),Z694,Z694⟩,⟨Z1765,Z5496,Z1765,Z1765⟩,⟨Z2541,(R Z6492 u92 92),Z2541,Z2541⟩,⟨Z3536,(R (R (R Z7235 u82 82) u92 92) u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4871 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1941,Z5762,Z1941,Z1941⟩,⟨(R u63 Z2820 63),(R Z6898 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3816,(R Z7441 u116 116),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4188,Z7692,(R u1 Z207 1)⟩,⟨(R u26 Z1299 26),(R Z5042 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2230,Z6118,Z2230,Z2230⟩,⟨(R u63 Z3140 63),(R Z7038 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z455,(R Z4592 u102 102),Z7833,Z455⟩,⟨(R u26 Z1519 26),(R (R Z5364 u86 86) u102 102),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u48 Z2361 48),(R Z6286 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3273 63),(R Z7149 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z714,(R Z4789 u86 86),Z714,Z714⟩,⟨Z1815,(R Z5617 u102 102),Z1815,Z1815⟩,⟨(R u49 Z2597 49),Z6564,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3620,(R Z7260 u82 82),Z3620,Z3620⟩⟩,⟨⟨Z1064,Z4896,Z1064,Z1064⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5795 u102 102),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u88 Z2900 88),(R Z6916 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3879,(R Z7577 u92 92),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4018,(R Z7630 u116 116),(R u65 Z22 65)⟩,⟨(R Z1102 u24 24),(R (R Z4949 u76 76) u86 86),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2095,(R Z5840 u106 106),Z2095,Z2095⟩,⟨(R u26 Z2981 26),Z6961,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z271,Z4358,(R Z7730 u116 116),Z271⟩,⟨(R (R Z1389 u83 83) u92 92),Z5138,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2257,(R (R Z6170 u82 82) u83 83),Z2257,Z2257⟩,⟨Z3211,Z7080,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z557 79),(R Z4653 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1627 u24 24),(R (R Z5388 u86 86) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u48 (R u40 Z2468 40) 48),Z6408,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨Z3380,(R (R Z7184 u82 82) u83 83),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z746 79),Z4830,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1885,(R Z5710 u106 106),Z1885,Z1885⟩,⟨(R u113 Z2732 113),(R Z6664 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3710,(R (R Z7332 u83 83) u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4084 u76 76),(R Z7648 u92 92),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5003 u76 76) u102 102),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2142,(R Z6036 u82 82),Z2142,Z2142⟩,⟨(R u127 Z3050 127),Z6988,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4480 u102 102),Z7757,(R u15 Z320 15)⟩,⟨Z1478,(R Z5163 u102 102),Z1478,Z1478⟩,⟨Z2304,(R Z6212 u82 82),Z2304,Z2304⟩,⟨Z3228,(R Z7112 u92 92),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z648 79),Z4730,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5440,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),(R Z6454 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,(R Z7222 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z763 15),Z4857,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1929,(R Z5736 u106 106),Z1929,Z1929⟩,⟨Z2778,(R Z6706 u116 116),Z2778,Z2778⟩,⟨Z3765,Z7422,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4140,(R Z7677 u92 92),(R u65 Z127 65)⟩,⟨(R Z1286 u90 90),(R (R Z5026 u76 76) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2162,(R Z6090 u116 116),Z2162,Z2162⟩,⟨Z3109,(R Z7013 u116 116),Z3109,Z3109⟩⟩,⟨⟨(R u1 Z414 1),Z4546,Z7804,(R u1 Z414 1)⟩,⟨(R u26 Z1507 26),(R Z5342 u86 86),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u48 Z2349 48),(R Z6250 u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3259 127),Z7131,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z702,Z4753,Z702,Z702⟩,⟨Z1786,(R Z5591 u106 106),Z1786,Z1786⟩,⟨(R u49 Z2545 49),Z6520,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3564,(R Z7243 u82 82),Z3564,Z3564⟩⟩,⟨⟨(R u26 Z881 26),(R Z4876 u106 106),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1977,(R Z5769 u106 106),Z1977,Z1977⟩,⟨(R u127 Z2840 127),(R Z6902 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3847,Z7451,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4274 u86 86),Z7696,(R u65 Z225 65)⟩,⟨(R u26 Z1303 26),(R Z5050 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2238,Z6126,Z2238,Z2238⟩,⟨(R u127 Z3154 127),(R Z7043 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4600 u102 102),Z7844,(R u26 Z475 26)⟩,⟨Z1536,(R Z5370 u86 86),Z1536,Z1536⟩,⟨Z2365,Z6298,Z2365,Z2365⟩,⟨(R u127 Z3294 127),Z7161,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z718,(R Z4794 u86 86),Z718,Z718⟩,⟨Z1820,(R Z5623 u102 102),Z1820,Z1820⟩,⟨(R u113 Z2632 113),Z6580,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3637,(R Z7278 u82 82),Z3637,Z3637⟩⟩,⟨⟨(R Z1071 u86 86),(R Z4910 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z2036 40),(R (R Z5800 u102 102) u106 106),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u49 Z2921 49),(R Z6922 u83 83),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3886,(R Z7585 u116 116),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4028,(R Z7634 u92 92),(R u65 Z26 65)⟩,⟨(R Z1153 u24 24),(R Z4963 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2108,(R Z5845 u106 106),Z2108,Z2108⟩,⟨Z3002,(R Z6971 u92 92),Z3002,Z3002⟩⟩,⟨⟨Z284,Z4426,Z7737,Z284⟩,⟨(R u26 Z1397 26),Z5147,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u48 Z2261 48),(R Z6182 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3216,Z7098,Z3216,Z3216⟩⟩,⟨⟨Z588,(R Z4666 u106 106),Z588,Z588⟩,⟨(R Z1631 u24 24),(R Z5395 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2509 49),Z6430,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3432,(R Z7191 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z750 79),Z4836,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1896,(R Z5717 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2743 113),Z6674,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3735,(R (R Z7341 u83 83) u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4094 u76 76) u106 106),(R Z7655 u92 92),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5009 u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2146,Z6052,Z2146,Z2146⟩,⟨(R u127 Z3061 127),Z6992,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4502,Z7761,(R u79 Z343 79)⟩,⟨Z1494,(R Z5173 u106 106),Z1494,Z1494⟩,⟨(R Z2319 u47 47),(R Z6220 u82 82),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7116 u92 92),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4738 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1733,Z5462,Z1733,Z1733⟩,⟨(R u113 Z2532 113),(R Z6472 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3496,(R Z7226 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4861 u106 106),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1933,Z5752,Z1933,Z1933⟩,⟨(R Z2800 u102 102),(R Z6884 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3793,(R Z7426 u92 92),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),(R Z4156 u102 102),(R Z7681 u92 92),(R u84 (R u68 Z179 68) 84)⟩,⟨(R u26 Z1291 26),(R Z5030 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2204,Z6098,Z2204,Z2204⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z7028 u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4562 u106 106),Z7810,(R u65 Z437 65)⟩,⟨(R u26 Z1511 26),(R Z5350 u86 86),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2353,(R Z6260 u83 83),Z2353,Z2353⟩,⟨(R u127 Z3263 127),Z7135,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z706,Z4760,Z706,Z706⟩,⟨Z1797,(R Z5601 u106 106),Z1797,Z1797⟩,⟨(R u49 Z2549 49),Z6528,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3591,(R Z7247 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R Z940 u20 20),Z4881,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2015,Z5780,Z2015,Z2015⟩,⟨(R u127 Z2849 127),(R Z6907 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3861,Z7481,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4290 u86 86),Z7708,(R u65 Z233 65)⟩,⟨(R u26 Z1307 26),(R Z5078 u86 86),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u48 Z2243 48),Z6136,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3165 127),(R (R Z7050 u82 82) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4612 u102 102),Z7851,(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R Z1549 u90 90),(R Z5374 u86 86),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2373,Z6306,Z2373,Z2373⟩,⟨Z3317,Z7165,Z3317,Z3317⟩⟩,⟨⟨Z722,Z4801,Z722,Z722⟩,⟨Z1826,Z5640,Z1826,Z1826⟩,⟨(R Z2669 u20 20),Z6608,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3644,(R Z7285 u82 82),Z3644,Z3644⟩⟩,⟨⟨Z1081,(R Z4915 u76 76),Z1081,Z1081⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z5808 u102 102),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u113 Z2943 113),(R Z6934 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3980,(R Z7594 u116 116),Z3980,Z3980⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26973 ok26973)
