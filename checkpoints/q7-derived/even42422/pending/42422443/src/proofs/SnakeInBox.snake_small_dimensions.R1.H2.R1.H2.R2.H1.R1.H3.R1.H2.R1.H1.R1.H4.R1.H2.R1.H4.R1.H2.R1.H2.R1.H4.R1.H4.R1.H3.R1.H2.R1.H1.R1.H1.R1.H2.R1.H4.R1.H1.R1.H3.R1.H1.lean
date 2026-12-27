import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s37315 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 8117513229723985657876) (lf 57349)) (node (lf 86441664369572614215221262) (lf 819747494782369816) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027664488512300269574) (lf 1116988373153349678) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788193594314408036) (lf 114362027737136) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9740061028098481635332) (lf 3375457) (lf 1062942977795948586) (lf 9740061028098481635332)) (node (lf 12416524455) (lf 16643981336) (lf 12416524455) (lf 12416524455)) (node (lf 16174948497) (lf 7896071256936496496698) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867109) (lf 108858631249990) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 26939175854089) (lf 11274616867) (lf 111058459639856) (lf 26939175854089)) (node (lf 1089973376620322962) (lf 864776896805077020) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8120885333) (lf 14630518874) (lf 8120885333) (lf 8120885333)) (node (lf 68727329235005) (lf 74774575710216) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838921751) (lf 954842291477315600) (lf 909835981346619452) (lf 5838921751)) (node (lf 1116998273120780456) (lf 136350717116456) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 942181) (lf 105012756185100) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 8117504218126684389388) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3547567) (lf 891803990382477350) (lf 1204359)) (node (lf 6509830173) (lf 963865983540641816) (lf 6509830173) (lf 6509830173)) (node (lf 13960265924) (lf 1080966172666970164) (lf 13960265924) (lf 13960265924)) (node (lf 7584211023) (lf 105015306321970) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885902347) (lf 3260777) (lf 936842187961401386) (lf 2885902347)) (node (lf 1053944579064422538) (lf 131948912312344) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133605092909203) (lf 9298122885732774887482) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986798647) (lf 115461539659858) (lf 7986798647) (lf 7986798647))) (node (node (lf 114909770817677) (lf 702640708586242064) (lf 828760191998033970) (lf 114909770817677)) (node (lf 31339772796967) (lf 9150539909450900865052) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825607806998102042) (lf 9150666037728258162766) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1056887) (lf 8117450172732132589576) (lf 1056887) (lf 1056887))) (node (node (lf 1269787) (lf 105562780467216) (lf 7674755369545411149892) (lf 1269787)) (node (lf 35738222026781) (lf 9150666016837537234984) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315726437) (lf 860285395295158292) (lf 7315726437) (lf 7315726437)) (node (lf 3522833) (lf 765693303735009300) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221568645) (lf 3260747) (lf 828753598686363686) (lf 13221568645)) (node (lf 1876101) (lf 138546787024920) (lf 1876101) (lf 1876101)) (node (lf 981897982089117834) (lf 113256140750900) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856946257) (lf 936849883938816056) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9887580933094851559428) (lf 3178869) (lf 936849882931986480) (lf 9887580933094851559428)) (node (lf 1071961176664260750) (lf 9150341751067296202780) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6241820741) (lf 7896161332227578953792) (lf 6241820741) (lf 6241820741)) (node (lf 66528306077753) (lf 630578718649188360) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013707411) (lf 7084252365015470014480) (lf 97864320352306) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 8043564134837543878696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398294557) (lf 1080983764853325914) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023647) (lf 8707529812508821061644) (lf 2023647) (lf 2023647))) (node (node (lf 8043618171440365453450) (lf 9150512881256066826256) (lf 8117513262709334491216) (lf 8043618171440365453450)) (node (lf 1564855) (lf 102266258800686) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 860285396503117862) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 81370840170516) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3277139) (lf 8707800042780114944038) (lf 10134560903)) (node (lf 819750800968704134) (lf 1135009369000722456) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8191291231262545068174) (lf 9298023804341949300790) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507124990160) (lf 909834889686761540) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 3154255887) (lf 3359103) (lf 909834881834975280) (lf 3154255887)) (node (lf 1466419) (lf 85768349843484) (lf 1466419) (lf 1466419)) (node (lf 120960574963860) (lf 117661569302606) (lf 120960574963860) (lf 120960574963860)) (node (lf 8255266875) (lf 747672311913824264) (lf 8255266875) (lf 8255266875))) (node (node (lf 83418980840616371454885892) (lf 9150341744470226436112) (lf 909828287583830072) (lf 83418980840616371454885892)) (node (lf 31339638497305) (lf 9297978760649094119464) (lf 31339638497305) (lf 31339638497305)) (node (lf 1135028616763703452) (lf 891787499385962504) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050873) (lf 990868890009862156) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506572230797) (lf 9298275985030361579536) (lf 121506572230797) (lf 121506572230797)) (node (lf 680003) (lf 131953073193006) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 882810541734133802) (lf 7315742763) (lf 7315742763)) (node (lf 3522863) (lf 945837291111677972) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 548869) (lf 3391803) (lf 990873289667346452) (lf 548869)) (node (lf 1564833) (lf 954855485616750616) (lf 1564833) (lf 1564833)) (node (lf 14430101703) (lf 9298276001523035996206) (lf 14430101703) (lf 14430101703)) (node (lf 1639378441600868452) (lf 120959097602096) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9731907719) (lf 3490145) (lf 7674674290458467172394) (lf 9731907719)) (node (lf 101166412513416) (lf 1080977167783411736) (lf 101166412513416) (lf 101166412513416)) (node (lf 102157552558725185994768402) (lf 9150449853951027707962) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727329300533) (lf 111063493050442) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 44531361882121) (lf 1080959575597277230) (lf 1062963868517138480) (lf 44531361882121)) (node (lf 33538661834773) (lf 113260167282716) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120885273) (lf 16107044960) (lf 8120885273) (lf 8120885273)) (node (lf 114852675792889672658288700) (lf 828737102253850632) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429642887) (lf 7084369458605781860368) (lf 990906273405468732) (lf 14429642887)) (node (lf 33539064422427) (lf 954855486422417448) (lf 33539064422427) (lf 33539064422427)) (node (lf 106994141370981130044981282) (lf 945860934504169484) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260681) (lf 990868891620835340) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3260741) (lf 990883183661023270) (lf 1597587)) (node (lf 4362346513) (lf 1135002771930857496) (lf 4362346513) (lf 4362346513)) (node (lf 13960249480) (lf 105559559241780) (lf 13960249480) (lf 13960249480)) (node (lf 16175194347) (lf 891810589130145842) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476770955) (lf 3195245) (lf 828760191729549360) (lf 11476770955)) (node (lf 15839084684) (lf 1135039055815114776) (lf 15839084684) (lf 15839084684)) (node (lf 8929206034056095482002) (lf 9298239979323086733370) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 1062970465587028060) (lf 16712130775) (lf 16712130775))) (node (node (lf 936828446616682632) (lf 819734300642705424) (lf 828760195756130354) (lf 936828446616682632)) (node (lf 93694038668630720082395158) (lf 9150548916650155622428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003542139083) (lf 1080980466318442580) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007711) (lf 936823496263729160) (lf 1007711) (lf 1007711))) (node (node (lf 3959644179) (lf 8855301925681393827856) (lf 8707800059272789360708) (lf 3959644179)) (node (lf 68723570860061) (lf 864786790262145070) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 882786897200971796) (lf 7315693637) (lf 7315693637)) (node (lf 3326229) (lf 765693307493105684) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1220741) (lf 3457359) (lf 990883183661121574) (lf 1220741)) (node (lf 56628540203047) (lf 100062001020952) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 117654187327540) (lf 1695823) (lf 1695823)) (node (lf 62129722695729) (lf 105015709433912) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1206980094371930116) (lf 3309941) (lf 1062950674377408560) (lf 1206980094371930116)) (node (lf 62125695688745) (lf 7084333436405832597532) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704818709) (lf 9298113881832055013440) (lf 5704818709) (lf 5704818709)) (node (lf 113643749955258445950943288) (lf 666607514862911496) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013756563) (lf 702640713149677584) (lf 936849882932019256) (lf 12013756563)) (node (lf 35737953558581) (lf 9297942731852075089960) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057693) (lf 9298276037806919712880) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445859000902036996286) (lf 7674593209172499939340) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 33537319477261) (lf 9298113855443775946768) (lf 990906275016179792) (lf 33537319477261)) (node (lf 96716463925156082222497824) (lf 105564793733166) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1108016365720617126) (lf 882796792805621798) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3227943) (lf 801722101559345172) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355835527) (lf 3227993) (lf 8707854085975643488294) (lf 13355835527)) (node (lf 1035927981531652230) (lf 963875879145439256) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1712209) (lf 131953610063926) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 945863686705791044) (lf 1990771) (lf 1990771))) (node (node (lf 9731956871) (lf 3506559) (lf 107759119401008) (lf 9731956871)) (node (lf 63225878470707) (lf 100066027552796) (lf 63225878470707) (lf 63225878470707)) (node (lf 1761367) (lf 136353267253326) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 765686707470549000) (lf 16980599003) (lf 16980599003))) (node (node (lf 85771907383428) (lf 6862972500923845558288) (lf 945857083797553208) (lf 85771907383428)) (node (lf 66524816023593) (lf 105564391079976) (lf 66524816023593) (lf 66524816023593)) (node (lf 794719) (lf 990866691188293640) (lf 794719) (lf 794719)) (node (lf 17249018049) (lf 801717707270930444) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506572181645) (lf 819740897712504856) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 9150512897748741242926) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 105014769811498) (lf 16846266603) (lf 16846266603)) (node (lf 3309873) (lf 81371645575188) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155659) (lf 3178813) (lf 765703199339659302) (lf 155659)) (node (lf 1237135) (lf 1116985074618007576) (lf 1237135) (lf 1237135)) (node (lf 14430036103) (lf 100062001020980) (lf 14430036103) (lf 14430036103)) (node (lf 139104396091621) (lf 14966128688) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11342520453) (lf 3195235) (lf 7453367404769078444074) (lf 11342520453)) (node (lf 10994736881380117200906) (lf 1117009263874179096) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120410953392339) (lf 12483035194) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582258228) (lf 990906280049344592) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 82209907429036952849072140) (lf 14227767331) (lf 1062964968028782640) (lf 82209907429036952849072140)) (node (lf 64325524332597) (lf 10469769244) (lf 64325524332597) (lf 64325524332597)) (node (lf 8120967193) (lf 138554572243056) (lf 8120967193) (lf 8120967193)) (node (lf 141304224653533) (lf 828737106011947016) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1677910025) (lf 8855256889685120040976) (lf 990907372917112892) (lf 1677910025)) (node (lf 94905178124558541550665754) (lf 8855401018067335692328) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 76972794044428) (lf 1925351) (lf 1925351)) (node (lf 3195149) (lf 747678905225494548) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 7231925408891845099558) (lf 1409359877)) (node (lf 12953329821) (lf 426008) (lf 12953329821) (lf 12953329821)) (node (lf 12175328513094792527882) (lf 13825065012) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943823) (lf 97864320016434) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 3342701) (lf 990889780730806320) (lf 11476885643)) (node (lf 61026184060967) (lf 6715371533333206204444) (lf 61026184060967) (lf 61026184060967)) (node (lf 7852433491) (lf 117660629778496) (lf 7852433491) (lf 7852433491)) (node (lf 16577781975) (lf 129749620686943) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 954842291477086224) (lf 97863514685490) (lf 1204243)) (node (lf 101717107957927) (lf 9150666010240467468316) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 9298276022413756923988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105591) (lf 945830696323792904) (lf 2105591) (lf 2105591))) (node (node (lf 10537361547) (lf 116557896908816) (lf 990899677141106756) (lf 10537361547)) (node (lf 68723570810909) (lf 1080959575597154350) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876165) (lf 105013293416468) (lf 1876165) (lf 1876165)) (node (lf 3375389) (lf 828743699055116308) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 7453367402570055188518) (lf 2617319431)) (node (lf 88859811120685952352403462) (lf 864793387331960856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912858300615) (lf 1080983764853276724) (lf 114912858300615) (lf 114912858300615)) (node (lf 111225344864161882050265136) (lf 114355585286204) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 86321394720901) (lf 3539321) (lf 111055640952880) (lf 86321394720901)) (node (lf 35737416572945) (lf 8855220867485170778140) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327672045589) (lf 9298122889031309770816) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712122552) (lf 8117233999950018412552) (lf 16712122552) (lf 16712122552))) (node (node (lf 1220629) (lf 6420223621556246741008) (lf 1062950674377441336) (lf 1220629)) (node (lf 35737953558553) (lf 11274715176) (lf 35737953558553) (lf 35737953558553)) (node (lf 12839492372788973043740) (lf 860278797419986952) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658067553) (lf 7231889365801174908940) (lf 8658067553) (lf 8658067553))) (node (node (lf 51131384569869) (lf 9298122862643030704144) (lf 990907374527807570) (lf 51131384569869)) (node (lf 106115624272032) (lf 8855301942174068244526) (lf 106115624272032) (lf 106115624272032)) (node (lf 13282160193960349040680) (lf 1062954526560845862) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195179) (lf 7231952420594004721684) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7305658333200028598407) (lf 3359067) (lf 828755793683021866) (lf 7305658333200028598407)) (node (lf 57727649128487) (lf 1116998268757737496) (lf 57727649128487) (lf 57727649128487)) (node (lf 62128917192721) (lf 981884780768084022) (lf 62128917192721) (lf 62128917192721)) (node (lf 7718199347) (lf 107759119622212) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 4496719896) (lf 945864778902454320) (lf 13892706443)) (node (lf 102816619585683) (lf 7822257242551085383708) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164807) (lf 131955623329876) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 74770817613832) (lf 16846250203) (lf 16846250203))) (node (node (lf 954848892909928580) (lf 7895990169053459496976) (lf 1062950674377801784) (lf 954848892909928580)) (node (lf 106115288719529) (lf 9150449844055423057960) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827035) (lf 105012488208392) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 828739305035202572) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084556) (lf 954848888546885656) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1459221259480481796) (lf 8855392014166615818286) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943787) (lf 105015306240048) (lf 16040943787) (lf 16040943787)) (node (lf 3309875) (lf 8707745989688981749780) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 801731996492890150) (lf 1138821)) (node (lf 1318945) (lf 864786790262095896) (lf 1318945) (lf 1318945)) (node (lf 14027382981) (lf 864793387331960884) (lf 14027382981) (lf 14027382981)) (node (lf 1135039063399416036) (lf 12818743344) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1006739467) (lf 3342691) (lf 7748542331546732412970) (lf 1006739467)) (node (lf 12550758539) (lf 1117010363385823256) (lf 12550758539) (lf 12550758539)) (node (lf 120410819158163) (lf 954865382027067450) (lf 120410819158163) (lf 120410819158163)) (node (lf 2023543) (lf 1062963868517261392) (lf 2023543) (lf 2023543))) (node (node (lf 114908697059469) (lf 16643981347) (lf 120954064437296) (lf 114908697059469)) (node (lf 11363716799950966136882) (lf 927827291588378652) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1794139) (lf 963883576398102606) (lf 1794139) (lf 1794139)) (node (lf 1153060609606910172) (lf 74773770502152) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3825410069) (lf 837748701971038224) (lf 120954064437308) (lf 3825410069)) (node (lf 1126004372998078618) (lf 9298140890235679752232) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925315) (lf 76973599350796) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 7674593213570546450452) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 7231952430489609371686) (lf 4630683653)) (node (lf 352291) (lf 119852807651352) (lf 352291) (lf 352291)) (node (lf 120410416439435) (lf 786484) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040714415) (lf 101161445589048) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 3457393) (lf 101159096746032) (lf 1155085)) (node (lf 96218744414351) (lf 7822176177757792567324) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995624981) (lf 136352327729216) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 129750157590623) (lf 2039929) (lf 2039929))) (node (node (lf 5570256915) (lf 1116971880478343184) (lf 8117504239017405317170) (lf 5570256915)) (node (lf 135802102669479) (lf 7084333443002902364200) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555817045) (lf 1135024762163822678) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056439) (lf 666609713886167052) (lf 2056439) (lf 2056439))) (node (node (lf 14698111123) (lf 131951059927056) (lf 107759925002308) (lf 14698111123)) (node (lf 516151) (lf 819750796135940142) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 105013293514772) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 909808493555744788) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617434119) (lf 3342673) (lf 8707745999584586399782) (lf 2617434119)) (node (lf 100616656707719) (lf 963872580610506776) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912858267791) (lf 102266795671606) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192107217) (lf 129755190755388) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 702640716170477700) (lf 3391869) (lf 6979813424) (lf 702640716170477700)) (node (lf 11215908654132681310224) (lf 837755296490618908) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 117112149942421) (lf 9150666030031676768320) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615731) (lf 747672308155727880) (lf 8389615731) (lf 8389615731))) (node (node (lf 46732801187861) (lf 7822176171160722800656) (lf 882806689014251576) (lf 46732801187861)) (node (lf 66524279136281) (lf 1134999473396023336) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766813) (lf 105012487749640) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034753) (lf 882782497342357516) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736280076) (lf 1116971880478933008) (lf 120954064535644) (lf 85837127663781805736280076)) (node (lf 1153027620231119008) (lf 116559910174766) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925227) (lf 860285396771553322) (lf 1925227) (lf 1925227)) (node (lf 3326251) (lf 882786895388966932) (lf 3326251) (lf 3326251)))) (node (node (node (lf 22541129293829) (lf 3244381) (lf 909820588183650346) (lf 22541129293829)) (node (lf 31339370061833) (lf 14362001432) (lf 31339370061833) (lf 31339370061833)) (node (lf 12396716473473078771728) (lf 9298276005921082507318) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16846315699) (lf 107759924928580) (lf 16846315699) (lf 16846315699))) (node (node (lf 7600842263877932630150) (lf 756690501989851164) (lf 108859436351536) (lf 7600842263877932630150)) (node (lf 102266796662930) (lf 9297996768450533867548) (lf 102266796662930) (lf 102266796662930)) (node (lf 1108007568553951382) (lf 14362083414) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072701) (lf 945830694041813000) (lf 2072701) (lf 2072701))) (node (node (lf 1677910023) (lf 819734300642934800) (lf 990899676335603772) (lf 1677910023)) (node (lf 105565532897448) (lf 117659019165736) (lf 105565532897448) (lf 105565532897448)) (node (lf 8657838161) (lf 860278797688422412) (lf 8657838161) (lf 8657838161)) (node (lf 3252619) (lf 76973599064076) (lf 3252619) (lf 3252619))) (node (node (lf 778273) (lf 1116978477548142616) (lf 778273) (lf 778273)) (node (lf 14295801989) (lf 8855401021365870575662) (lf 14295801989) (lf 14295801989)) (node (lf 9224444023324234301610) (lf 12818284592) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506485) (lf 909808496374530068) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 90117) (lf 3522871) (lf 945837293393559572) (lf 90117)) (node (lf 1319067) (lf 837761893560287256) (lf 1319067) (lf 1319067)) (node (lf 12027736546106338197510) (lf 1135002771931267118) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1639371844329750628) (lf 114355585286192) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9740061028098951421958) (lf 3408225) (lf 93466273382442) (lf 9740061028098951421958)) (node (lf 11342766217) (lf 16912449560) (lf 11342766217) (lf 11342766217)) (node (lf 131955422773392) (lf 8043645209526441345082) (lf 131955422773392) (lf 131955422773392)) (node (lf 68727597867093) (lf 1062958370959122502) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44531361898505) (lf 11274838056) (lf 945870276460675120) (lf 44531361898505)) (node (lf 33538930286643) (lf 8855301932278463594524) (lf 33538930286643) (lf 33538930286643)) (node (lf 5839167513) (lf 131956025983066) (lf 5839167513) (lf 5839167513)) (node (lf 68726792364093) (lf 801715504489578504) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282159251) (lf 79171280076816) (lf 990900775847247932) (lf 12282159251)) (node (lf 136352328261800) (lf 138549740404776) (lf 136352328261800) (lf 136352328261800)) (node (lf 876647) (lf 882810539720867852) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 936825695286984716) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3178821) (lf 909818389160394790) (lf 1597575)) (node (lf 2214797329) (lf 95663954444312) (lf 2214797329) (lf 2214797329)) (node (lf 114362498449544) (lf 1135009369000722484) (lf 114362498449544) (lf 114362498449544)) (node (lf 7584210991) (lf 97862910705714) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033517067) (lf 3309929) (lf 8707800044979138199594) (lf 5033517067)) (node (lf 1400973) (lf 136347495694360) (lf 1400973) (lf 1400973)) (node (lf 133605361344659) (lf 981886979791339578) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986667575) (lf 115456506323026) (lf 7986667575) (lf 7986667575))) (node (node (lf 114909770817673) (lf 756683904919994384) (lf 7231952437086679138354) (lf 114909770817673)) (node (lf 31339772698647) (lf 9298113862040845713436) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733439179) (lf 963886874932985940) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056879) (lf 882780300735184904) (lf 1056879) (lf 1056879))) (node (node (lf 1946378259) (lf 7822284257551779889168) (lf 8707773037675025088580) (lf 1946378259)) (node (lf 68723839311931) (lf 9298239969427482083368) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852597349) (lf 860288693830090772) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 765693304540315668) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3293515) (lf 882796790993616934) (lf 10000375941)) (node (lf 15302197380) (lf 864791188308672536) (lf 15302197380) (lf 15302197380)) (node (lf 1053955576127045770) (lf 116554675683380) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856946225) (lf 990896933730746424) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1206973497100812292) (lf 3195253) (lf 945857082320945200) (lf 1206973497100812292)) (node (lf 1071961176664227982) (lf 9297915703657241051164) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852499029) (lf 954868680561950784) (lf 7852499029) (lf 7852499029)) (node (lf 8121131065) (lf 8117197971152999383048) (lf 8121131065) (lf 8121131065))) (node (node (lf 14161191059) (lf 85771570872336) (lf 1062947376379822130) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 783718700582027304) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 1117024657037197408) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 666609718449569804) (lf 2023615) (lf 2023615))) (node (node (lf 1286173) (lf 954842292282884112) (lf 945870277937086544) (lf 1286173)) (node (lf 1564847) (lf 837765194645454894) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 860288695038050342) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 1062930883168043028) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 936839989743452198) (lf 11208302727)) (node (lf 1035927981531660455) (lf 12885426200) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8781650092566125297806) (lf 116560447045686) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011731837136) (lf 909834883244310596) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5301739535) (lf 3383707) (lf 936856480001851440) (lf 5301739535)) (node (lf 32439284441139) (lf 1080949679992504348) (lf 32439284441139) (lf 32439284441139)) (node (lf 117112082825364) (lf 119860592590926) (lf 117112082825364) (lf 117112082825364)) (node (lf 8255135803) (lf 8707610875103090622472) (lf 8255135803) (lf 8255135803))) (node (node (lf 83418980840616371656237060) (lf 9297915697060171284496) (lf 936849884542795832) (lf 83418980840616371656237060)) (node (lf 66524279119913) (lf 7084387486198430908456) (lf 66524279119913) (lf 66524279119913)) (node (lf 138553297944732) (lf 936823495659749384) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050865) (lf 76972793659404) (lf 17249050865) (lf 17249050865))) (node (node (lf 88521223348365) (lf 756690501989793816) (lf 88521223348365) (lf 88521223348365)) (node (lf 1614019) (lf 136351119769646) (lf 1614019) (lf 1614019)) (node (lf 7449960491) (lf 882798991828877354) (lf 7449960491) (lf 7449960491)) (node (lf 3178801) (lf 990873288056471572) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 90119) (lf 3440955) (lf 1062930883168501780) (lf 90119)) (node (lf 1269911) (lf 963862685005709336) (lf 1269911) (lf 1269911)) (node (lf 15503843527) (lf 837769590141796404) (lf 15503843527) (lf 15503843527)) (node (lf 139104396091627) (lf 120952655151152) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11342520455) (lf 3514795) (lf 882798990016872490) (lf 11342520455)) (node (lf 1400875) (lf 1117005965339246616) (lf 1400875) (lf 1400875)) (node (lf 102158438002440724053245970) (lf 9298023806540972556346) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329169461) (lf 111057654505546) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44533509398541) (lf 138546787147828) (lf 114356994572336) (lf 44533509398541)) (node (lf 64325524299827) (lf 116558702215196) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120967253) (lf 16643981408) (lf 8120967253) (lf 8120967253)) (node (lf 114852675792889672121417788) (lf 7231952413996934955016) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429905047) (lf 100065222246416) (lf 114356189265980) (lf 14429905047)) (node (lf 67624059232299) (lf 8855392010868080934952) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892581) (lf 945832893937762316) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 1062926485121990668) (lf 3293449) (lf 3293449)))) (node (node (node (lf 873778601320824964) (lf 3293509) (lf 91266444820518) (lf 873778601320824964)) (node (lf 6509830161) (lf 100059182432280) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 1080969471201902644) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 990896933328093234) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624254603) (lf 3244397) (lf 97860561813552) (lf 13624254603)) (node (lf 1433647) (lf 1135043453861691416) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 9298276008120105762874) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 120959097798748) (lf 16712130743) (lf 16712130743))) (node (node (lf 936836693155233932) (lf 837748699420622864) (lf 882803388063383602) (lf 936836693155233932)) (node (lf 93696104730989123407855654) (lf 1080949679992864796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410684874907) (lf 1135023662652194900) (lf 120410684874907) (lf 120410684874907)) (node (lf 974959) (lf 8707800026287440527368) (lf 974959) (lf 974959))) (node (node (lf 3959644171) (lf 9150449830861283524624) (lf 8117513256112264724548) (lf 3959644171)) (node (lf 35738221977629) (lf 11677368366) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852564549) (lf 891794096455729172) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 8707628896098669903892) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221666949) (lf 3490127) (lf 91266444918822) (lf 13221666949)) (node (lf 88859811120685952419553314) (lf 1080963973643681816) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 100949364644900102929465358) (lf 1080981565829988404) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722499121) (lf 101162855161912) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 86321394720907) (lf 3252619) (lf 101162854842416) (lf 86321394720907)) (node (lf 35737416622097) (lf 95667980976156) (lf 35737416622097) (lf 35737416622097)) (node (lf 7852433429) (lf 963875879816708160) (lf 7852433429) (lf 7852433429)) (node (lf 17181909238) (lf 6789068426640514777096) (lf 17181909238) (lf 17181909238))) (node (node (lf 14161240211) (lf 8855139796094808195088) (lf 945857082320977976) (lf 14161240211)) (node (lf 31339772813337) (lf 819747494782468136) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718556701) (lf 860264503768612872) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105473) (lf 747674510937079820) (lf 2105473) (lf 2105473))) (node (node (lf 33537050976269) (lf 963849491537641488) (lf 1062963868517335120) (lf 33537050976269)) (node (lf 96718788228421268288241696) (lf 7822284274044454305838) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642281) (lf 891803992060379174) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309863) (lf 7674647256766074994708) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3277145) (lf 1062940778773151782) (lf 11208417415)) (node (lf 1384489) (lf 981890277923356696) (lf 1384489) (lf 1384489)) (node (lf 62128917192783) (lf 136351656640566) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852679251) (lf 945863680263340100) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745239183) (lf 3539327) (lf 1062957271447273520) (lf 11745239183)) (node (lf 92487031319406406334308386) (lf 819740900531290140) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5839151175) (lf 117661971955796) (lf 5839151175) (lf 5839151175)) (node (lf 16980598971) (lf 765686710423339016) (lf 16980598971) (lf 16980598971))) (node (node (lf 954848892909928580) (lf 7084333429808762830864) (lf 945857084602859576) (lf 954848892909928580)) (node (lf 66524816023577) (lf 7822284270745919422504) (lf 66524816023577) (lf 66524816023577)) (node (lf 778331) (lf 74773770788872) (lf 778331) (lf 778331)) (node (lf 17248952513) (lf 828739301277106188) (lf 17248952513) (lf 17248952513))) (node (node (lf 720662262378037388) (lf 837755296490422296) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 9298086850338686091310) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 1062954526829281322) (lf 15906726091) (lf 15906726091)) (node (lf 3326257) (lf 7748515297854340235284) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 7231889380094826070054) (lf 286739)) (node (lf 1564823) (lf 1134999473395925016) (lf 1564823) (lf 1564823)) (node (lf 127008023109831) (lf 1080963973643681844) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177957) (lf 129749620351024) (lf 16175177957) (lf 16175177957))) (node (node (lf 11342585993) (lf 3228003) (lf 7674728333653995716650) (lf 11342585993)) (node (lf 12550791339) (lf 1135023662652096536) (lf 12550791339) (lf 12550791339)) (node (lf 133605092925651) (lf 131953878499386) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434528969722038816768052) (lf 990906273606893648) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 82209907429036952849072136) (lf 14227767363) (lf 115456506216496) (lf 82209907429036952849072136)) (node (lf 64325255864341) (lf 131951865233436) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549304248956272724) (lf 138555109113976) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1153060609606910172) (lf 882780298319200264) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 18143619751945) (lf 9150404794865009737744) (lf 115455700910140) (lf 18143619751945)) (node (lf 94905178124558541550600218) (lf 9150548923247225389096) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 1062954524816015372) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 6789149498030877360148) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 801732000116785190) (lf 4630585349)) (node (lf 12953329809) (lf 113254932578328) (lf 12953329809) (lf 12953329809)) (node (lf 12175328519691862294538) (lf 14227767348) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943791) (lf 105015306780722) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 3285391) (lf 97863514603568) (lf 13624369291)) (node (lf 91276186993368266130636814) (lf 6862945485923151052828) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5704933397) (lf 119859653066816) (lf 5704933397) (lf 5704933397)) (node (lf 16577781943) (lf 12818743400) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 963849490866044944) (lf 97864319991858) (lf 3422724115)) (node (lf 101717107957911) (lf 9298239962830412316700) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 981902372954128470) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105583) (lf 990866692597579784) (lf 2105583) (lf 2105583))) (node (node (lf 12550643867) (lf 117657408552976) (lf 8707854102468317904964) (lf 12550643867)) (node (lf 11658900734477227950108) (lf 1135002771930906670) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1892455) (lf 81370840555540) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 81367887380500) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3244369) (lf 7674728331454972461094) (lf 4764803079)) (node (lf 100617059377319) (lf 12482723864) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405666967755) (lf 131948912312372) (lf 131405666967755) (lf 131405666967755)) (node (lf 111225898279995991998988336) (lf 115461539381308) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9731940485) (lf 3187075) (lf 114354578489392) (lf 9731940485)) (node (lf 62126769446953) (lf 9150368772665060474908) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327135043605) (lf 1080969471202164800) (lf 64327135043605) (lf 64327135043605)) (node (lf 140754200477880) (lf 666607518621007880) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 29139004497941) (lf 756683905725431824) (lf 101162854875192) (lf 29139004497941)) (node (lf 66524816023607) (lf 954855485616848936) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839492374438441811996) (lf 105012487651336) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8658067521) (lf 801717702841729036) (lf 8658067521) (lf 8658067521))) (node (node (lf 85835946946058649289785356) (lf 981863890047156240) (lf 1062964968028962898) (lf 85835946946058649289785356)) (node (lf 140750441922744) (lf 9150449847353957941294) (lf 140750441922744) (lf 140750441922744)) (node (lf 13282196222757368004648) (lf 105014501474342) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3244331) (lf 7674674278363839266836) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3391835) (lf 93462515286058) (lf 1122313)) (node (lf 31338833174537) (lf 1135012667535654936) (lf 31338833174537) (lf 31338833174537)) (node (lf 1513271053890756686) (lf 1080963973644025910) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16577880275) (lf 1062957277017636932) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 286744) (lf 990900775847247920) (lf 11745222791)) (node (lf 133603213631667) (lf 837755299040804892) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 136353669906516) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 882780298319101960) (lf 16846250171) (lf 16846250171))) (node (node (lf 116558702747780) (lf 783705506442493968) (lf 101162855235640) (lf 116558702747780)) (node (lf 136902151184567) (lf 9298023796645367906344) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827031) (lf 74774576095240) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 936825693676208140) (lf 3195139) (lf 3195139))) (node (node (lf 990878240020267148) (lf 963856087935844376) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940565910645915652) (lf 9150539919346505515054) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250187) (lf 101159298072624) (lf 16846250187) (lf 16846250187)) (node (lf 3375413) (lf 882786898610257940) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 828753594659766310) (lf 1204357)) (node (lf 2214830105) (lf 11677319192) (lf 2214830105) (lf 2214830105)) (node (lf 13356277897) (lf 12482723892) (lf 13356277897) (lf 13356277897)) (node (lf 1957999) (lf 7785406512) (lf 1957999) (lf 1957999))) (node (node (lf 1812045835) (lf 3178857) (lf 8117477213021594533930) (lf 1812045835)) (node (lf 15772115115) (lf 1135024762163740696) (lf 15772115115) (lf 15772115115)) (node (lf 133604958691475) (lf 9298113878533520130106) (lf 133604958691475) (lf 133604958691475)) (node (lf 8121147479) (lf 990907373118521426) (lf 8121147479) (lf 8121147479))) (node (node (lf 114908697059465) (lf 16643981379) (lf 129749620686896) (lf 114908697059465)) (node (lf 93091568025198314593337364) (lf 8855364982673246896156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133398278219) (lf 981897974907617358) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105000063196) (lf 1062924286098374664) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 2214797321) (lf 8855274904083629555728) (lf 129749620686908) (lf 2214797321)) (node (lf 1126004372998013082) (lf 1080956277062631464) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990851) (lf 860278798225293332) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 747678908983590932) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9463472261) (lf 3162443) (lf 7674674288259443916838) (lf 9463472261)) (node (lf 417827) (lf 6442876952) (lf 417827) (lf 417827)) (node (lf 129206509461643) (lf 16107044916) (lf 129206509461643) (lf 129206509461643)) (node (lf 8855513644349823500462) (lf 882810542673657912) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944059559947) (lf 3482023) (lf 882806686598234160) (lf 15944059559947)) (node (lf 131403384971431) (lf 8043537106642709839900) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158341) (lf 138551351017536) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147497) (lf 6124949611188743929864) (lf 8121147497) (lf 8121147497))) (node (node (lf 5570453523) (lf 1134986279256260624) (lf 936846586007912498) (lf 5570453523)) (node (lf 135801968418983) (lf 95668786282536) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 9150666042126304673878) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 6789068428839538032652) (lf 2056431) (lf 2056431))) (node (node (lf 12550627467) (lf 136349106503696) (lf 1062957271984472132) (lf 12550627467)) (node (lf 516143) (lf 8855256906177794457646) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 81371645861908) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 936830091722620948) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764917767) (lf 3162451) (lf 882796794214907942) (lf 4764917767)) (node (lf 127005875314855) (lf 102261024309272) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405666967695) (lf 105565330604086) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419347153) (lf 12818743356) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1171471) (lf 3416479) (lf 129749620326448) (lf 1171471)) (node (lf 11216124826914795094032) (lf 864776894657495068) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510330671253) (lf 9298239982621621616704) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615723) (lf 6789149491433807593480) (lf 8389615723) (lf 8389615723))) (node (node (lf 83418980732527781374738436) (lf 7895963147455695224848) (lf 8707746009480191049784) (lf 83418980732527781374738436)) (node (lf 35737953542185) (lf 7084369471799921393704) (lf 35737953542185) (lf 35737953542185)) (node (lf 139103053717661) (lf 74773166522376) (lf 139103053717661) (lf 139103053717661)) (node (lf 8657969249) (lf 891789696731316236) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663781805736230924) (lf 1134986279256850448) (lf 1062970466124005468) (lf 85837127663781805736230924)) (node (lf 565315) (lf 117659421818926) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 860288695306485802) (lf 7449976939) (lf 7449976939)) (node (lf 3359023) (lf 891794094777925652) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541666230281) (lf 3277149) (lf 936842186350526506) (lf 22541666230281)) (node (lf 57728186064937) (lf 14630469656) (lf 57728186064937) (lf 57728186064937)) (node (lf 1513271053890756624) (lf 105565599039546) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16309182643) (lf 909835982755938374) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 756690503801831452) (lf 936859778536783920) (lf 1187857)) (node (lf 133053390700723) (lf 105563585773596) (lf 133053390700723) (lf 133053390700723)) (node (lf 1108007568553853078) (lf 131955757547606) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727732019293) (lf 990866690986606600) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3691192343) (lf 837748699420852240) (lf 107759119401020) (lf 3691192343)) (node (lf 1116998273120780456) (lf 119858042454056) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 106390194929471084095471648) (lf 860280996711710732) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3285391) (lf 7453367388276404027404) (lf 3285391) (lf 3285391))) (node (node (lf 221207) (lf 1134992876326060056) (lf 221207) (lf 221207)) (node (lf 1026937276495052932) (lf 9150548926545760272430) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941613) (lf 107764957872176) (lf 1941613) (lf 1941613)) (node (lf 3359031) (lf 936830093333495828) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3178809) (lf 990873288862040084) (lf 155653)) (node (lf 1319063) (lf 864783491727163416) (lf 1319063) (lf 1319063)) (node (lf 12027736550504384708614) (lf 9150666020136072118318) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1639378441600868458) (lf 115461539381296) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9740061028098951421956) (lf 3440993) (lf 801734199945347114) (lf 9740061028098951421956)) (node (lf 101716168335497) (lf 981897974504865816) (lf 101716168335497) (lf 101716168335497)) (node (lf 1728595) (lf 864793389479493690) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 108859436556358) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 18143082815497) (lf 107214061436974) (lf 990906273405468720) (lf 18143082815497)) (node (lf 31339638579221) (lf 9150449837458353291292) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120967255) (lf 136354072559706) (lf 8120967255) (lf 8120967255)) (node (lf 114852675792889672658419804) (lf 801715507442368520) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429642899) (lf 1080943082922737680) (lf 990902974870536252) (lf 14429642899)) (node (lf 1531963) (lf 9150512894450206359592) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 882782499154460684) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 8707800028486463782924) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3195205) (lf 936839987327270950) (lf 1204363)) (node (lf 4362346521) (lf 1080959575597105176) (lf 4362346521) (lf 4362346521)) (node (lf 13289160840) (lf 12885426228) (lf 13289160840) (lf 13289160840)) (node (lf 7449927727) (lf 882810542271004722) (lf 7449927727) (lf 7449927727))) (node (node (lf 9597722763) (lf 3342697) (lf 1062942977796407338) (lf 9597722763)) (node (lf 1941675) (lf 138546787385368) (lf 1941675) (lf 1941675)) (node (lf 8929188018558074372242) (lf 1080966172667281466) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130803) (lf 120959097700444) (lf 16712130803) (lf 16712130803))) (node (node (lf 720655664502898824) (lf 783705503086870544) (lf 7674674294856513683506) (lf 720655664502898824)) (node (lf 65424767508519) (lf 963856088607408156) (lf 65424767508519) (lf 65424767508519)) (node (lf 138003542139091) (lf 8855401042256591503444) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007735) (lf 882780301540491272) (lf 1007735) (lf 1007735))) (node (node (lf 3959660571) (lf 7896071233846752313360) (lf 8117504248913009967172) (lf 3959660571)) (node (lf 33539064504349) (lf 819750793317351470) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047258181) (lf 105013293056020) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 7231889370199221420052) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1155205) (lf 3342667) (lf 891803990382575654) (lf 1155205)) (node (lf 1368103) (lf 12214255640) (lf 1368103) (lf 1368103)) (node (lf 1053962173196812426) (lf 1080980466318344244) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 70926084186217) (lf 101162049855544) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1206980094371930122) (lf 3228021) (lf 990893079265738800) (lf 1206980094371930122)) (node (lf 35737416622121) (lf 783712100559470620) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241820693) (lf 8855392024062220468288) (lf 6241820693) (lf 6241820693)) (node (lf 70926621024313) (lf 630578721601978376) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12013723795) (lf 7600761199080276983824) (lf 882806686598266936) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 8855220874082240544808) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057749) (lf 1135039055815114848) (lf 68725987057749) (lf 68725987057749)) (node (lf 1958111) (lf 747674507178983436) (lf 1958111) (lf 1958111))) (node (node (lf 15944730714125) (lf 8855391997673941401616) (lf 990906274210873424) (lf 15944730714125)) (node (lf 1581121) (lf 8855274920576303972398) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 105014501015590) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 81371645476884) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3178841) (lf 8707809049979369701414) (lf 13355786375)) (node (lf 1035923583082487942) (lf 927847081589604376) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8781650092566125265038) (lf 117659958689846) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140753663541456) (lf 936856487451033668) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5301985295) (lf 3408255) (lf 945863679390810160) (lf 5301985295)) (node (lf 32439150206995) (lf 1134992876326256668) (lf 32439150206995) (lf 32439150206995)) (node (lf 990909030104334484) (lf 13825212494) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980599027) (lf 747672312719130632) (lf 16980599027) (lf 16980599027))) (node (node (lf 117108525670547) (lf 783705503489703952) (lf 8707800052675719594040) (lf 117108525670547)) (node (lf 66524279119897) (lf 102265856147496) (lf 66524279119897) (lf 66524279119897)) (node (lf 138553297895580) (lf 945830694914506760) (lf 138553297895580) (lf 138553297895580)) (node (lf 17249050817) (lf 1062926485121531916) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506840682645) (lf 783712100156669976) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630403) (lf 138550143057966) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 945860936517435434) (lf 7181262891) (lf 7181262891)) (node (lf 3211569) (lf 81370840268820) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 155655) (lf 3506491) (lf 81371645935636) (lf 155655)) (node (lf 1269903) (lf 92365419511832) (lf 1269903) (lf 1269903)) (node (lf 13893165191) (lf 864791188308672564) (lf 13893165191) (lf 13893165191)) (node (lf 16175177963) (lf 12818645040) (lf 16175177963) (lf 16175177963))) (node (node (lf 92918464454789) (lf 3539297) (lf 990885382684377130) (lf 92918464454789)) (node (lf 10994520702000933650442) (lf 116554675683352) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 102158438020455122562727954) (lf 116560715481146) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187077582389332) (lf 111058459811914) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 44533509398537) (lf 12885426211) (lf 990907372917112880) (lf 44533509398537)) (node (lf 64324987412501) (lf 117658213859356) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510256153) (lf 16912449632) (lf 6510256153) (lf 6510256153)) (node (lf 114852675792886373586534460) (lf 7674674271766769500168) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 963870385950048390) (lf 7822239221555506102288) (lf 1062963868517138492) (lf 963870385950048390)) (node (lf 94902964506261946789871642) (lf 9150539916047970631720) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925349) (lf 990868890211549196) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 76973599424524) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3342661) (lf 1062940778772693030) (lf 1089541)) (node (lf 6510092321) (lf 102258474123288) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519692063694914) (lf 1116998268757737524) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194319) (lf 105015306682418) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476787339) (lf 3260781) (lf 882803388063301680) (lf 11476787339)) (node (lf 26941189349415) (lf 6420223628153316507676) (lf 26941189349415) (lf 26941189349415)) (node (lf 6241820755) (lf 113262583201856) (lf 6241820755) (lf 6241820755)) (node (lf 16577880279) (lf 120954064461916) (lf 16577880279) (lf 16577880279))) (node (node (lf 936836693155233928) (lf 864770297587499024) (lf 936846584397135922) (lf 936836693155233928)) (node (lf 93696104730989123407855638) (lf 1116978477548699676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 9150666041026793046100) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138689183988937637950) (lf 936823497069035528) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107389979) (lf 9298023783451228373008) (lf 945863680867319876) (lf 6107389979)) (node (lf 68723839311925) (lf 954858784151732270) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906676933) (lf 936830092729516052) (lf 15906676933) (lf 15906676933)) (node (lf 3424537) (lf 765693308298412052) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1613957) (lf 3539279) (lf 1062940778772791334) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 1116992771199516696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929432590) (lf 1135024762163740724) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129454063665) (lf 107764957872188) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731940491) (lf 3424633) (lf 107756703416368) (lf 9731940491)) (node (lf 62126769446959) (lf 7600842270470639566876) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327672045637) (lf 8855401031261475225664) (lf 64327672045637) (lf 64327672045637)) (node (lf 140754200477880) (lf 666607515668217864) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14161436819) (lf 9150287701274697891856) (lf 990893079265771576) (lf 14161436819)) (node (lf 66524279136309) (lf 837761893560385576) (lf 66524279136309) (lf 66524279136309)) (node (lf 12839492374438441861204) (lf 630578720997998600) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658067577) (lf 8707610877302113878028) (lf 8658067577) (lf 8658067577))) (node (node (lf 51129237020685) (lf 8855401004873196158992) (lf 114356994768976) (lf 51129237020685)) (node (lf 96718788228421268288176160) (lf 7896071250339426730030) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 13282196226605860044900) (lf 105014501376038) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326247) (lf 8117369114535909539860) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355901063) (lf 3293529) (lf 91267250585638) (lf 13355901063)) (node (lf 31339370061863) (lf 105559559241752) (lf 31339370061863) (lf 31339370061863)) (node (lf 53331750412305) (lf 138550679928886) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679219) (lf 990899676537126980) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892722831) (lf 107212048171024) (lf 107759924707376) (lf 13892722831)) (node (lf 92487031301390908245950482) (lf 7084387479601361141788) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7986667591) (lf 119860995244116) (lf 7986667591) (lf 7986667591)) (node (lf 16846315739) (lf 801715503818473480) (lf 16846315739) (lf 16846315739))) (node (node (lf 116558702747794) (lf 95667175669776) (lf 8707854095871248138296) (lf 116558702747794)) (node (lf 66524279021593) (lf 864783493874843688) (lf 66524279021593) (lf 66524279021593)) (node (lf 778327) (lf 1062954524547579912) (lf 778327) (lf 778327)) (node (lf 1157563659344281792) (lf 7674674273965792755724) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 8117288054694580748428) (lf 864776894657298456) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1459221260487139394) (lf 7896161322331974303790) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15906726059) (lf 105014769909802) (lf 15906726059) (lf 15906726059)) (node (lf 3162419) (lf 8117450179329202356244) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 765703203097755686) (lf 77978150488493595035746308)) (node (lf 1564815) (lf 95661001654296) (lf 1564815) (lf 1564815)) (node (lf 127008023044231) (lf 1116992771199516724) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980517101) (lf 129755190755376) (lf 16980517101) (lf 16980517101))) (node (node (lf 756683911430455428) (lf 3260771) (lf 882798992432857130) (lf 756683911430455428)) (node (lf 11745452171) (lf 117654187327512) (lf 11745452171) (lf 11745452171)) (node (lf 118211795902611) (lf 136351925076026) (lf 118211795902611) (lf 118211795902611)) (node (lf 112434676543674628493180980) (lf 114362027933776) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 82209907429036952849055752) (lf 14362894422) (lf 120953259130928) (lf 82209907429036952849055752)) (node (lf 64325524299797) (lf 136349911810076) (lf 64325524299797) (lf 64325524299797)) (node (lf 1549291054145634328) (lf 954876377143345230) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 140754468946156) (lf 936823494652952584) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 31337759285257) (lf 102264245534736) (lf 120953259130940) (lf 31337759285257)) (node (lf 855786745484361882) (lf 9298122875837170237480) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892547) (lf 1062926485121916940) (lf 1892547) (lf 1892547)) (node (lf 3260685) (lf 747678906030800916) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 801732000922091558) (lf 1409392645)) (node (lf 105563922071696) (lf 116553870114840) (lf 105563922071696) (lf 105563922071696)) (node (lf 99740291233317385788735498) (lf 14362001460) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 97864320278578) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 3375473) (lf 1062947375842476080) (lf 13624500363)) (node (lf 91277957943850287122169870) (lf 7084306414808068325404) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132995625029) (lf 12885688384) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 7785480287) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 79171279847440) (lf 882803391284674610) (lf 5570207763)) (node (lf 135802102669491) (lf 9298275991627431346204) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 1080981565830070358) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 1062924286098735112) (lf 2105567) (lf 2105567))) (node (node (lf 14698127515) (lf 119856431841296) (lf 990899677946413124) (lf 14698127515)) (node (lf 532543) (lf 6863008546213539004462) (lf 532543) (lf 532543)) (node (lf 7449944167) (lf 1062954525352886292) (lf 7449944167) (lf 7449944167)) (node (lf 3440925) (lf 882786895388868628) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617368583) (lf 3260753) (lf 7748515307749944885286) (lf 2617368583)) (node (lf 96218610196615) (lf 927843783054671896) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912858300559) (lf 138546787385396) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225898279995991730552880) (lf 120959097602108) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10537279629) (lf 3219847) (lf 115454224334896) (lf 10537279629)) (node (lf 62125695639569) (lf 9297942725255005323292) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510330785989) (lf 1116998268757999680) (lf 121510330785989) (lf 121510330785989)) (node (lf 17181909176) (lf 666607519426314248) (lf 17181909176) (lf 17181909176))) (node (node (lf 46731190542357) (lf 7084306408210998558736) (lf 7674728341350577111096) (lf 46731190542357)) (node (lf 31339772715033) (lf 92365419610152) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103053766869) (lf 74773166424072) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034801) (lf 828739301008605196) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127537679366701088780) (lf 8855419019271705673744) (lf 115456506396754) (lf 85837127537679366701088780)) (node (lf 1153027620231119008) (lf 9298023799943902789678) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196226605860044840) (lf 91267250511910) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3260715) (lf 828743702276407316) (lf 3260715) (lf 3260715)))) (node (node (node (lf 22541129293831) (lf 3490139) (lf 882798990016774186) (lf 22541129293831)) (node (lf 57728185999399) (lf 13825064984) (lf 57728185999399) (lf 57728185999399)) (node (lf 1513262256791076880) (lf 1135007169977778230) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577880243) (lf 1062957271447494724) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706439) (lf 548888) (lf 108858631045168) (lf 13892706439)) (node (lf 133602945163411) (lf 8855274910680699322396) (lf 133602945163411) (lf 133602945163411)) (node (lf 1108007568553951430) (lf 138552693194836) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846119099) (lf 909801896485978120) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237015) (lf 8855220860888101011472) (lf 1062950674914705464) (lf 1237015)) (node (lf 136901614297257) (lf 113260972589096) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827023) (lf 860268902083624972) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 990868890009960460) (lf 3219847) (lf 3219847))) (node (node (lf 990879889489035404) (lf 85768349646872) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953940565910645915652) (lf 9298113871936450363438) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250155) (lf 105015708942384) (lf 16846250155) (lf 16846250155)) (node (lf 3391797) (lf 891794097865015316) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 91263492030502) (lf 1597573)) (node (lf 2214830097) (lf 927837185984806936) (lf 2214830097) (lf 2214830097)) (node (lf 14027382921) (lf 954865381221548084) (lf 14027382921) (lf 14027382921)) (node (lf 7584211051) (lf 14966226992) (lf 7584211051) (lf 7584211051))) (node (node (lf 2885787659) (lf 3211625) (lf 909820591002435626) (lf 2885787659)) (node (lf 15771984011) (lf 119853210615832) (lf 15771984011) (lf 15771984011)) (node (lf 133605361377491) (lf 963872581281824826) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 115455701016658) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520417976457) (lf 16644595832) (lf 7785480240) (lf 88520417976457)) (node (lf 11363716799950966136852) (lf 954848889352650780) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 104576584825608357357961242) (lf 1117005965339394126) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754468831452) (lf 74774575808520) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 3825410057) (lf 9150422809263519252496) (lf 7785480252) (lf 3825410057)) (node (lf 9224227823600260169882) (lf 1116985074618466344) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1089999768121016514) (lf 860280997248581652) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3457297) (lf 8707610881700160389140) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000343173) (lf 3195211) (lf 828753597881057318) (lf 10000343173)) (node (lf 1384581) (lf 131948911951896) (lf 1384581) (lf 1384581)) (node (lf 129207314768011) (lf 16643981364) (lf 129207314768011) (lf 129207314768011)) (node (lf 1974385) (lf 882806688410271800) (lf 1974385) (lf 1974385))) (node (node (lf 15944059559941) (lf 3506545) (lf 891813885987192880) (lf 15944059559941)) (node (lf 855780147877691534) (lf 756690505747988508) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 46734814781461) (lf 9150512907644345892928) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440295481) (lf 630578717843881992) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10134659219) (lf 6198808649475800924176) (lf 8707800049377184710706) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 7600842277067709333544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 9298239994716249522262) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056383) (lf 666609714691473420) (lf 2056383) (lf 2056383))) (node (node (lf 14698111115) (lf 138548129792016) (lf 1062958371496099910) (lf 14698111115)) (node (lf 1581247) (lf 9150404811357684154414) (lf 1581247) (lf 1581247)) (node (lf 6912794663) (lf 860280998456541222) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 945837291111579668) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3195219) (lf 8117504232420335550502) (lf 4765048839)) (node (lf 100617059360903) (lf 1080966172666970136) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813078204559) (lf 8855301946572114755638) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731837136) (lf 891820491177246788) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1140973579) (lf 3441021) (lf 7785119792) (lf 1140973579)) (node (lf 91882494649641645491159056) (lf 10469408796) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 120960574963908) (lf 9298276011418640646208) (lf 120960574963908) (lf 120960574963908)) (node (lf 8389615707) (lf 747672308961034248) (lf 8389615707) (lf 8389615707))) (node (node (lf 83418980840616371656237074) (lf 756683908678221840) (lf 882806689819557944) (lf 83418980840616371656237074)) (node (lf 35737953542169) (lf 100066832859176) (lf 35737953542169) (lf 35737953542169)) (node (lf 138553297944788) (lf 882810539452432392) (lf 138553297944788) (lf 138553297944788)) (node (lf 8657969217) (lf 936825693676109836) (lf 8657969217) (lf 8657969217))) (node (node (lf 86322065875085) (lf 9150666003643397701648) (lf 129750157590632) (lf 86322065875085)) (node (lf 581699) (lf 119858445107246) (lf 581699) (lf 581699)) (node (lf 8255283307) (lf 105014769451050) (lf 8255283307) (lf 8255283307)) (node (lf 3440943) (lf 909808493555843092) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9739988966106397196292) (lf 3293533) (lf 990885382684278826) (lf 9739988966106397196292)) (node (lf 57727649128457) (lf 786456) (lf 57727649128457) (lf 57727649128457)) (node (lf 16174948559) (lf 7600923351756606799930) (lf 16174948559) (lf 16174948559)) (node (lf 1126035163082014898) (lf 945864779774967878) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 9346855575561) (lf 92362466721827) (lf 990902974870536240) (lf 9346855575561)) (node (lf 133053122240658) (lf 7600923335263932383260) (lf 133053122240658) (lf 133053122240658)) (node (lf 9076798001593970114710) (lf 136353804124246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 74773770403848) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838675991) (lf 864770297587728400) (lf 1062957271447273532) (lf 5838675991)) (node (lf 136352328261814) (lf 11275075624) (lf 136352328261814) (lf 136352328261814)) (node (lf 843877) (lf 105012756086796) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 7674728317161321299980) (lf 3293443) (lf 3293443))) (node (node (lf 221199) (lf 783718697226534936) (lf 221199) (lf 221199)) (node (lf 1630279) (lf 981880382721572910) (lf 1630279) (lf 1630279)) (node (lf 68727060930667) (lf 107758515421232) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408183) (lf 8707800032884510294036) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 8707854076080038838292) (lf 286725)) (node (lf 1319055) (lf 11274616856) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768159698950) (lf 9298239972726016966702) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639378441399517284) (lf 115455096930352) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 92918464454791) (lf 3473761) (lf 828755793951522858) (lf 92918464454791)) (node (lf 12416524425) (lf 113256140750872) (lf 12416524425) (lf 12416524425)) (node (lf 102158438020456222141603906) (lf 8855301948771138011194) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528305913909) (lf 936859779543466058) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 26939175837705) (lf 1080959575597105187) (lf 114356189265968) (lf 26939175837705)) (node (lf 64325255864371) (lf 9298023790048298139676) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510272537) (lf 138553095848026) (lf 6510272537) (lf 6510272537)) (node (lf 114852675792889672658419772) (lf 801715508247674888) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282159239) (lf 1134986279256490000) (lf 111057654333500) (lf 12282159239)) (node (lf 33539064487979) (lf 7896161319033439420456) (lf 33539064487979) (lf 33539064487979)) (node (lf 942187) (lf 891789698409218060) (lf 942187) (lf 942187)) (node (lf 3227913) (lf 936825696092291084) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3227973) (lf 945847186716229670) (lf 1597579)) (node (lf 6509830169) (lf 1116988373152940056) (lf 6509830169) (lf 6509830169)) (node (lf 13960265864) (lf 954868679756480564) (lf 13960265864) (lf 13960265864)) (node (lf 7449731119) (lf 882803389875388466) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 3178861) (lf 93466273841194) (lf 10403029131)) (node (lf 1941645) (lf 1117024657037197336) (lf 1941645) (lf 1941645)) (node (lf 8929206032956583854226) (lf 1135009369001033786) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130791) (lf 120953259155548) (lf 16712130791) (lf 16712130791))) (node (node (lf 7674566190327676371080) (lf 79168327057424) (lf 828760194950823986) (lf 7674566190327676371080)) (node (lf 65424767508503) (lf 8855401011470265925660) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510733439131) (lf 981901273442500692) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007727) (lf 8117504215927661133832) (lf 1007727) (lf 1007727))) (node (node (lf 6107144219) (lf 864770299735310352) (lf 936856481612562500) (lf 6107144219)) (node (lf 68723570860085) (lf 837765192095268910) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852630117) (lf 882810540257738772) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 7674611227969055965204) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221601413) (lf 3359055) (lf 936839987327369254) (lf 13221601413)) (node (lf 30239724216359) (lf 954863182198259736) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 1135023662652096564) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722695761) (lf 1062954527768805432) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1206980094170578948) (lf 3277173) (lf 101162049536048) (lf 1206980094170578948)) (node (lf 26941189333009) (lf 6862972507520915324956) (lf 26941189333009) (lf 26941189333009)) (node (lf 7852433477) (lf 9150539929242110165056) (lf 7852433477) (lf 7852433477)) (node (lf 8121032761) (lf 6124985639985762959368) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161207443) (lf 7822122127965194256400) (lf 909828284765143096) (lf 14161207443)) (node (lf 1515577) (lf 9150368779262130241576) (lf 1515577) (lf 1515577)) (node (lf 53332555767837) (lf 1135043453861691488) (lf 53332555767837) (lf 53332555767837)) (node (lf 1958079) (lf 6789149493632830849036) (lf 1958079) (lf 1958079))) (node (node (lf 33537051025421) (lf 9150539902853831098384) (lf 8707854109065387671632) (lf 33537051025421)) (node (lf 35738222010417) (lf 9297996778346138517550) (lf 35738222010417) (lf 35738222010417)) (node (lf 15503777959) (lf 882810541465698342) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 6789203541226405904404) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3211609) (lf 945847188998209574) (lf 11208351879)) (node (lf 1035927981128999046) (lf 954868679756480536) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8781650092016033906830) (lf 12214599734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663525072) (lf 936856481008582724) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 9731956875) (lf 3473791) (lf 990899676335603760) (lf 9731956875)) (node (lf 63225878454323) (lf 7084369465202851627036) (lf 63225878454323) (lf 63225878454323)) (node (lf 120960574849172) (lf 131955220676686) (lf 120960574849172) (lf 120960574849172)) (node (lf 16980599019) (lf 765686706665242632) (lf 16980599019) (lf 16980599019))) (node (node (lf 117108525670533) (lf 6715398548333900709904) (lf 936849885348102200) (lf 117108525670533)) (node (lf 35737953443865) (lf 9297996775047603634216) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826911) (lf 990896930509520904) (lf 1826911) (lf 1826911)) (node (lf 17249018097) (lf 76973598965772) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506840682637) (lf 85765396856856) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663171) (lf 927837187193028654) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 990896932791222314) (lf 16040960235) (lf 16040960235)) (node (lf 3244337) (lf 1062930883168141332) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286727) (lf 3522875) (lf 1062930883705405460) (lf 286727)) (node (lf 1564827) (lf 1080956277062172696) (lf 1564827) (lf 1564827)) (node (lf 15503909063) (lf 12214255668) (lf 15503909063) (lf 15503909063)) (node (lf 16980484331) (lf 6980100144) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731907717) (lf 3162467) (lf 93465468174378) (lf 9731907717)) (node (lf 10994736874783047434250) (lf 1080980466318344216) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438020456222074355730) (lf 117660227125306) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434676557187077582389300) (lf 945870277333106768) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 82209907429028706310520840) (lf 12885450816) (lf 115455700910128) (lf 82209907429028706310520840)) (node (lf 33538930286613) (lf 119857237147676) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120868889) (lf 136355548954736) (lf 8120868889) (lf 8120868889)) (node (lf 139105067180253) (lf 828737105206640648) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 31337759301641) (lf 819734303461523472) (lf 114356994572348) (lf 31337759301641)) (node (lf 94905178124558541550665770) (lf 963862685677174824) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990885) (lf 105012756545548) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 1062926485658894348) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3162439) (lf 91267250126886) (lf 872488965)) (node (lf 10805813393) (lf 105557411659800) (lf 10805813393) (lf 10805813393)) (node (lf 12175256455500754599946) (lf 1135012667535654964) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194287) (lf 1062954527366152242) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624270987) (lf 3309933) (lf 936846584397054000) (lf 13624270987)) (node (lf 26941189316623) (lf 756690502795198492) (lf 26941189316623) (lf 26941189316623)) (node (lf 5704933445) (lf 116561118134336) (lf 5704933445) (lf 5704933445)) (node (lf 16577880247) (lf 129755190755432) (lf 16577880247) (lf 16577880247))) (node (node (lf 936836693155217544) (lf 9663873040) (lf 990889780730888242) (lf 936836693155217544)) (node (lf 93696104730989123407757334) (lf 1134992876326617116) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 9298239993616737894484) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105595) (lf 8117513223126915891208) (lf 2105595) (lf 2105595))) (node (node (lf 10537361555) (lf 113259361976336) (lf 945863681672626244) (lf 10537361555)) (node (lf 68723839311901) (lf 95663954493486) (lf 68723839311901) (lf 68723839311901)) (node (lf 1941733) (lf 990873288258060308) (lf 1941733) (lf 1941733)) (node (lf 3490073) (lf 801722100888240148) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1105927) (lf 3178833) (lf 91267250225190) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 1135007169977434136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644899552838074382) (lf 119853210615860) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 111225898279995991999184976) (lf 107758515421244) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10537246859) (lf 3449251) (lf 108856349261872) (lf 10537246859)) (node (lf 62125695688721) (lf 783712103512260636) (lf 62125695688721) (lf 62125695688721)) (node (lf 51132995510293) (lf 9150548936441364922432) (lf 51132995510293) (lf 51132995510293)) (node (lf 140754200477880) (lf 7231790284410349322248) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 7748434236364146507923) (lf 9297861653864642740240) (lf 101162049568824) (lf 7748434236364146507923)) (node (lf 35737953558569) (lf 864783491727261736) (lf 35737953558569) (lf 35737953558569)) (node (lf 105181121531399715726983196) (lf 666607518017028104) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8658067569) (lf 747674511742386188) (lf 8658067569) (lf 8658067569))) (node (node (lf 51131384569877) (lf 9150548910053085855760) (lf 1062963869054238800) (lf 51131384569877)) (node (lf 96718788228421268019740704) (lf 864786792409727022) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 108807751488355205487820840) (lf 91266445205542) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162411) (lf 828743699323617300) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3342681) (lf 1062940779310055462) (lf 13356032135)) (node (lf 26940786663433) (lf 1080969471201902616) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843434513) (lf 963870382258569270) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255332403) (lf 107764958167108) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745222795) (lf 3489947672) (lf 909835981346619440) (lf 11745222795)) (node (lf 92487031319405306755432466) (lf 102265050841116) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103367511432038389123694614) (lf 14227865684) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846315707) (lf 828737101985349640) (lf 16846315707) (lf 16846315707))) (node (node (lf 116558232961156) (lf 7822203192758487072784) (lf 990893080876646456) (lf 116558232961156)) (node (lf 94300641405253634983526424) (lf 8855301938875533361192) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 778319) (lf 1062924286098661384) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 828739304229896204) (lf 3162371) (lf 3162371))) (node (node (lf 990879889489084564) (lf 10469212184) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1459212463387459588) (lf 954858784957300782) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040943819) (lf 93466273767466) (lf 16040943819) (lf 16040943819)) (node (lf 3227955) (lf 882786897804951572) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 765703203903062054) (lf 1106053)) (node (lf 8191210140627507527822) (lf 819750793317302296) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 1135007169977434164) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484325) (lf 129749620613168) (lf 16980484325) (lf 16980484325))) (node (node (lf 1138699) (lf 3309923) (lf 8707746001783609655338) (lf 1138699)) (node (lf 15772016811) (lf 1080981565829988376) (lf 15772016811) (lf 15772016811)) (node (lf 133605361361107) (lf 138550948364346) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434676557187076642734132) (lf 114356189388880) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 79724190736521) (lf 1597536) (lf 1062970465587003440) (lf 79724190736521)) (node (lf 11363464596172608782356) (lf 138548935098396) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1549304248956272664) (lf 8855392031758801862734) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 140754468946140) (lf 990866690986704904) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1677893641) (lf 7822257235954015617040) (lf 1062970465587003452) (lf 1677893641)) (node (lf 1126004372998078634) (lf 981877084186689576) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990891) (lf 105012756643852) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 7231871355800711905300) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 828753594928267302) (lf 4630618117)) (node (lf 319523) (lf 117653515960344) (lf 319523) (lf 319523)) (node (lf 129207314800843) (lf 14630469684) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 105015708975160) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 97864319909936) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 92369446043676) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327672045651) (lf 131954281152576) (lf 64327672045651) (lf 64327672045651)) (node (lf 9150697582724241866934) (lf 129755190820972) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422773267) (lf 1080943082922508304) (lf 891810590539431986) (lf 3422773267)) (node (lf 101717107859607) (lf 783718697629237288) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 1117010363385905238) (lf 1810525) (lf 1810525)) (node (lf 2105535) (lf 74774576168968) (lf 2105535) (lf 2105535))) (node (node (lf 12550627475) (lf 9664462864) (lf 1062957271447568452) (lf 12550627475)) (node (lf 516155) (lf 7084369475098456277038) (lf 516155) (lf 516155)) (node (lf 7986815079) (lf 1062930883168428052) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 891794094777827348) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764852231) (lf 3293521) (lf 882796793409601574) (lf 4764852231)) (node (lf 127005338443943) (lf 954865381221548056) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405666967751) (lf 1135039055815114804) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279994892218925104) (lf 12818645052) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10537246853) (lf 3375485) (lf 120952453562416) (lf 10537246853)) (node (lf 62126769446929) (lf 819740897712701468) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510330785941) (lf 1135012667535917120) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056315) (lf 6272640657369000624136) (lf 2056315) (lf 2056315))) (node (node (lf 46732801155093) (lf 92368640737296) (lf 7748515317645549535288) (lf 46732801155093)) (node (lf 66524279136297) (lf 1080956277062271016) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733455517) (lf 860285394489851912) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658034785) (lf 76969840869388) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280084) (lf 1080943082923098128) (lf 1062970465587101788) (lf 85837127663781805736280084)) (node (lf 140750441922720) (lf 113261375242286) (lf 140750441922720) (lf 140750441922720)) (node (lf 13282196226605860028456) (lf 105014769352746) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3309867) (lf 828743703081713684) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13745036271621) (lf 3178845) (lf 891806189405732906) (lf 13745036271621)) (node (lf 57727112241161) (lf 14227767320) (lf 57727112241161) (lf 57727112241161)) (node (lf 1513271052884099088) (lf 9150666024534118629430) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16846315731) (lf 107764958265412) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892968591) (lf 1597464) (lf 1062958370958917680) (lf 13892968591)) (node (lf 133603213598867) (lf 9150422815860589019164) (lf 133603213598867) (lf 133603213598867)) (node (lf 999917328870719638) (lf 119861129461846) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298289549712696230074) (lf 936823494652854280) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1677910035) (lf 9150368766067990708240) (lf 936856480001851452) (lf 1677910035)) (node (lf 136902151184553) (lf 116559507521576) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510321745) (lf 666609717040283660) (lf 6510321745) (lf 6510321745)) (node (lf 3227907) (lf 76972793757708) (lf 3227907) (lf 3227907))) (node (node (lf 270351) (lf 1080949679992307736) (lf 270351) (lf 270351)) (node (lf 15369674949) (lf 963865984212058158) (lf 15369674949) (lf 15369674949)) (node (lf 15772246187) (lf 101161445556272) (lf 15772246187) (lf 15772246187)) (node (lf 3424565) (lf 8117477200926966628372) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 882796790993518630) (lf 1138823)) (node (lf 4362346525) (lf 954858784151683096) (lf 4362346525) (lf 4362346525)) (node (lf 14027366537) (lf 102261024309300) (lf 14027366537) (lf 14027366537)) (node (lf 7584211047) (lf 860288695843356722) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033271307) (lf 3228009) (lf 8117504234619358806058) (lf 5033271307)) (node (lf 102816082649227) (lf 1117012562409111576) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410953375891) (lf 8855401027962940342330) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986896951) (lf 1062964968028889170) (lf 7986896951) (lf 7986896951))) (node (node (lf 114908697043081) (lf 131954482479200) (lf 129750157590576) (lf 114908697043081)) (node (lf 1499191) (lf 8855392004271011168284) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 1135020364117311566) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056891) (lf 7748515291257270468616) (lf 1056891) (lf 1056891))) (node (node (lf 84626873552489231146975240) (lf 9297996761853464100880) (lf 129750157590588) (lf 84626873552489231146975240)) (node (lf 35738222026805) (lf 1134999473396383784) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876069) (lf 105013292957716) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 747678909788897300) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122437) (lf 3244363) (lf 8707691956389057855526) (lf 1122437)) (node (lf 1876137) (lf 136347495333912) (lf 1876137) (lf 1876137)) (node (lf 1053962173398212802) (lf 16912449588) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856946281) (lf 891813887665029176) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887580933094851559428) (lf 3539313) (lf 909828284765110320) (lf 9887580933094851559428)) (node (lf 1071961176664260774) (lf 8855193845887406506012) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158293) (lf 9298086860234290741312) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121131113) (lf 6789032397843495747592) (lf 8121131113) (lf 8121131113))) (node (node (lf 10403094675) (lf 702640710196887568) (lf 936846586813218866) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 7895990182247599030312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605909) (lf 9298276023513268551766) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023663) (lf 7674512144379207122956) (lf 2023663) (lf 2023663))) (node (node (lf 14698373275) (lf 7822347307946563190800) (lf 8707800062571324244042) (lf 14698373275)) (node (lf 1564859) (lf 7084387489496965791790) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 105014500917286) (lf 16040911047) (lf 16040911047)) (node (lf 3473695) (lf 990873288056373268) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3227987) (lf 936839988938145830) (lf 9597689991)) (node (lf 127005875364007) (lf 1116994970222805016) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092566125297862) (lf 9150449851752004452406) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140753663541484) (lf 891820484734795844) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1140973575) (lf 3539325) (lf 891820483057057840) (lf 1140973575)) (node (lf 11216124835161333628944) (lf 954848888547082268) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 990909030104334484) (lf 116562057658446) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389615675) (lf 7231871349203642138632) (lf 8389615675) (lf 8389615675))) (node (node (lf 83418980840614172431630340) (lf 8855193839290336739344) (lf 891813889074315320) (lf 83418980840614172431630340)) (node (lf 66524816023605) (lf 9150404808059149271080) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510666338460) (lf 882780300131205128) (lf 121510666338460) (lf 121510666338460)) (node (lf 8657838145) (lf 945832893065068556) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506572230805) (lf 9298239956233342550032) (lf 121506572230805) (lf 121506572230805)) (node (lf 614467) (lf 11677728814) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 882798990016897066) (lf 7315742795) (lf 7315742795)) (node (lf 3506479) (lf 936830091722719252) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9740061023700435124228) (lf 3318163) (lf 93465468076074) (lf 9740061023700435124228)) (node (lf 57728185999369) (lf 16107044888) (lf 57728185999369) (lf 57728185999369)) (node (lf 14027448465) (lf 7822284280641524072506) (lf 14027448465) (lf 14027448465)) (node (lf 68727329415221) (lf 990900776048754758) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 26939175854093) (lf 92363473453096) (lf 111057654333488) (lf 26939175854093)) (node (lf 133053390676114) (lf 7822284264148849655836) (lf 133053390676114) (lf 133053390676114)) (node (lf 6510272597) (lf 138552827412566) (lf 6510272597) (lf 6510272597)) (node (lf 68727329366077) (lf 1062924286098276360) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691175955) (lf 9664102416) (lf 107759924707388) (lf 3691175955)) (node (lf 136351858475176) (lf 131952670539816) (lf 136351858475176) (lf 136351858475176)) (node (lf 876645) (lf 860288693293219852) (lf 876645) (lf 876645)) (node (lf 3318163) (lf 8707745985290935238668) (lf 3318163) (lf 3318163))) (node (node (lf 188431) (lf 92362466721816) (lf 188431) (lf 188431)) (node (lf 12027736550504854511682) (lf 1080959575597514798) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727060930661) (lf 122608700391472) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424567) (lf 936830094138802196) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p37315 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x132c0af47ed81460a3a097c8d30fd904a6097820702514aa60cb8fb4a54f0124121496b85920b4c4b552a5829a12a2196c3b906594a8e3c28824a54313fc94fc50714ed49be1da926ea53b00cc1f8529b87ca01a407b8416a5330cc490652978056484417a8340a52b02ac220529388e211ac4d75291902a4a3e47187da83ab15a42bd81d5251b220c945c8db0f654a2637386e50b394a1e11980eb02594a162f7863aa50702ac22143d9877a1da41b983d8a50317cc21f86ed0b3949fe1de83d88ab31ba42ac8718a4fb188c1648654a4f7188c12382b688c715d407b8462a4f302ac22252778dda125c298527581d604a2939c569045a49bc2bd9271903a22264458888a4df08b41e7526d8dc606b41c8526b877e1bcc3148748a4d315c41df86f50e91499e121804d0092139a932c67b029a0bf2931c0eb03eb08cc09241f383e6080c0fa523b8b1248ec3035261861a134c92fc13302c149761b3835518b5496e2de805d08091e1646a87848dab010c0b446d18daa1cc4368524f8dfa181a923d257104549162c4923b914e234c44752398dfa134434a52358bbe180a918c5e10c0548be37f857ea45b181c910c8271157232c45550798dfe1a523e7d0790f9d1dee3bd88c70d29479e35a818b068120ee41d907991a6208a70ec5ab0072134c1fa4dff8cf21bd417f4843897e04d40b047cd8d6a062c27c47a591661e923bcc62d0cc51dc6103820505861cfc1a146098c5e0b0a0b9c6e90a6105b60b9801b02d918161f387708aff18242bf86048ccf00b40b446618cc21ccc33347758bbe181a3b8c5f7016a110a081c6f3072d01e632485a10dfe0b6c3f287e70eea1de4454889f0c02160c2e84007800e00146ff402d827e04f410b400981c601e408181010ee2002401887cd0b620f8c01683fb0956210c15390db22123f0c20c84db21ee447c88b92472485210e153911a8f9b00cc3e648318fda234c460482f8ba61f1692787c48f9b0a9c8754009805e3d74917922d005e00c420c8f5b248620c43ba885d1e7200b42d883e307f612ac26c8009000a3d9c7af866b24751dc608080e1020601e407180fb01b61dc492244638c72118a3e3c3c305811dfe2ba863908cd1c760ee81e3019e085c09e877e8e371c6c397871c8eff036401581dd03c6479a3b8c0310f9a1dfc3b882a31f763e8492587d108321dd47db883124851dc62d882a310860f8c2fd802d07f612ac3e3907903ba078c0678165005620bc3b89221205e386470e91e6a443168437f9230905f1f3c417924b248648d23e3c5a10b7649543e287c70ee21dd444d87d10ba6492c35f90828eff00cc018877f1f6937fe33682ec8eff00cc01682a31bf637fc83a924b0fa21dd43e3883124aa490c80f877f21be07740f180cf07ca01bc10b813d005538462ba84628f9b00c47e08e11006643a23c0c7810f9938462d883e30bf600cc018802d07f64364910925b07c648e47068e11205607740f180cf02ca085c035802aa4b7002400380010b7a093420187cb106f21fc41b52458202040c0719244a44f489c3e7525991c622d2929c8d3107549160178f6700f200b491783e30b620fec91692530956169c01780090002136c7ae86bf1ec2106437e8f5b248a16e420192578ee220ba92ac007000216ec1265253805e00c479c5251905e493e469889aa49b234c3e750798b620f8c0168009000241e486d910907f6106425584db21ee445c88f85b90806491e35f87010b46491c41750798b621684421924d07c600b406c83fb0156136c88c907921061c0c3b8922aa49b1bfc926522b8bc248aa926c5a10b620f8c01680d907f602ac25590790ee248c635f9244a0f3002400187cf1076492c9189078a497001c00185e1051d210e00480070006000483990d30bc20a3c3e884190eea433c41892408eff00cc016800700060a9c15190eb20ea178414787d70efe210c06c8009000602ac21890e0a49317842ef9090a48f1dc4922c89b118248f2430c77b10c1490e0048001248316e4201523f8ba622763ba889ca47b174c2c2868ca47713ac245523987c603641fd8fc11c22446c05380ab09b6136487f9115221e14bc381851b17ba341c902871ca46f1dd44185235a0f6106483b52338d7e3d9a918c5df086148be019802f1eb148b60178f62a457229c3035229a43e1f5a913c8d3114d488691090e8a44b181c301874f0ca9488e46a87c6a44343d420c9106857b0f0c15e521f8efe210a90ec8d30f8920163e288d310091fbe3f7921b91961f4a90cc5bb0ba5485e443921591761e72909c185031200aa908c187030600aa1ebc3bd07ad483e07082cb022548360378266a417201c47188d6879b0ed41e6520982820bf2043c087011a00aa902c7370e660a541605203a4064814903c365069a290a902d20318be0d2c538520386be0d241ae8a4c9533143428584ff15314806326864b22e147fe102820b03e147f654091fb9a16141c67e51f98e6e1cd40ef81e5042d47de8fb91f9224a0c2c8b351f986220c0c89f51f7a25a4524183918ea3eb081c10681f0a3e70cc41be51f18e6e1cbc14c839aa3df1cdc39781b3073147b60a0802b0b360bfa4b4c2d712d147ae8f5864b0c8e43628f5d0db0c9a466a8f4c06723cf01ac10b51e5859a0b5c4bb51e3808605c28f0c3db09920fba8efc22d0795) (ReplayFast.packedGroup 6 0x207a407c821101d200e41088028fc320843f047a190421e82100c88b04011ede44587b69097222c4254813911621d23cfc88b0f3d1ebe44587ae8fd7204c3f5479990261e623c6c8130f19005643f801490fb21fc43e486d90fe21b242bc87f10ad1e5e43f8796917322ec45c4849917621223fbc8cf0fed218e4678862918f236c46c487391b621ca404c8db10111fd646d87f49127238c449477d91c61df2438c8e310e1211e4718846900f238c40347fb91c61fea459c8b3118d21ee459887a90d722cc4354879919621e2429c8cb10a520fe465883e8fcf232c3f3479391961e4a433c8d510cd214646a88508fcb23543f247c391a61f0a3b7c8d30edd216e469885a8e5b239c39648e191d61cb244bc8e50e592256474872c912723843964589912a1622448c8930b11223e44885888f87223c2c447c1912e1622100c7c104011efe3df82008f7b1f0c10047bb8f7a08023bec7bb040100563be80148eef1ddc00a47738ee600523b7c76f00291ece11085690af6220c46d87b3034a075c46c86df0e1222044718807061a0e429b4c04b09b60fea1c6c3b707190e461db839087270edc1c945218ad6148228ec56b0a3913be2b684ee889f15bc227444d8ade1132217c3df085d10ce1ef8432885b0f7c216448d87c212329a1c3e326854cae1df932a82e715c40b94c5f8506317a1eac3bd07a94c2e1f1930aa5f70efc97d530987d24c2294cc5c725314ade11592b6a4df1d7c93752c38bca4b0a95ec23325794a561f39294a54b19ec952527987ce49e270ec3db1c3949b61db926ca5070f9c941525b87ba496a93bc57124ed18261e1860882070efc08153678b6246e215fc3c3057d119e2ba84668a5b15c429643fb87c60fea223c3e7088d11061f38440887f0f9c21f44618aea118222fc57508bd11962ba8464867f0f0419f434387820d0a1a2c3c106890e761df839c872f0efc1cb4395877e0e52254c3e9095113f62b984fc89f715cc27d44f98ae613e219ec3c106790d061e08340a40b03bc902441787ca105a221c3e7088511161f38444894f0fa425344f58ae613d227bc57309ed0f4e1de83d287a30ef41e845358ae214d2298c5710a6114be2b8852e8a6715c4299533f87ca4cfa9b2c23125751f362b987cca3cf0f048f35363807a4c140b45361825a019c13247ad919e1eb2160c26104ce1704160535fa41a10929aec14302e14d6e15e80f301d602529acc03907e54d5e79783f28fff233c3ff483190620bb29aac62f0cbd4d4e1498394a6a306cc0f5534f8d264d361f9934b905623229a4c13316bd4d1e11883d6a68b1e9c46446cd8b8a1b329a1c5ad07f5182e30586110b394d06031806f08494cfe03785c7082d4cf607980ef00550fce1ed83f2a6773efc86b81cb1ec147c60dd91f0a67312c426584c71fd54cde26584c71f2d4cd610f83a1266706940eb5331897e46aa997c1bd01ce085a996c221111a075c3dcc8210f714cae37583968a03143c285850115292d6e31586290b39290e44288cd919e2332500ca4316b628141a98a0096b70dac1ac8b5a94870db41ab836914854ca606a81f2a64f3c6476281cb1da54c96031803d01294c8e0978822a6433fcc25991aea63f40248da84bd23a14c7639887390e252d7e1ed803902be3cbc1f94a4d96be293298dc1b1019e07aa98cd04f1f3e072c7a753178ec6185438a53158ae61ac420784faa62743b47e284bd22254c4658a85471a154c3e212842908a2105a1ccc3bf0731317e01f8063012922662f0809d0b120a3c44c87d990261f625afcc5f06ce0d445af4c5f96e20d5462f530d9dba3b1c0e58ebaa61701341fd4a4d949a28441a78a70a613050c2535307a6024c0a0b5c03d02d64c160108094a607018c13353018b8a17043a452ff85260e5a176c23b05d94bf61678bd2894b0fa40a184a4a5f71bac1cc43d58eca0f5297cc3e909494bde2dc80530ba64bd604092f391461e2e43f878aa4b319543edd2590fb54bc607082b687370efc1cd52ef877e1bac1cd52ed8e9a1a1438452eb845e035409542c387860b0a974c3bd04620f42973c5a50ba54b9611c809d05194b8e15f92e18c6e18cc2ce43ef87b60fba96fc239013a0a4296ec34b25b70d3454052d98b4a0fca96bc281068209a296ad2d51dde04247aa52d58216043475f4c159f62065c7774a3fa40628fc6168c0d06d63052616c35106b230b251fd203147e28ac1a98a2ea5a701240b452d18e724b3e39786d2a59b340c688853b1a113d2e13e826f1e954b2e7718eff04e23cd2964c74f0e114b1e80f827721d14b1601b83f4a58708e4051829087eb16a41fa482b90fe20aa960c5b1009a090a3d3c87f0f4d3cbe41687a990261ea2790cf2f1e6612ec790520d8b8e48323e9c15903ad1e763b2871882ff11c4115875b0ad2188c1dd80e1070a220444388e311761eec3ed88e10f3a22e495f82b70222044c3298655051616ec028809d005e17842d082910fae1f4c43f88cb0efa224c3e480150b12093c0bf869f04021cb40d086d707354afe31183bb059e038415a52bd81d604aa95dc76507ad4ae63a983caa56f15a43ad84710af54ad611983d68e3b0354067871d00ce00aa959c3db0b520fc2958c5a70dfe181a3d1c66d099604cc0af82ed025e1e8a957d2890ec21d22956c3e50aea15cc20b52ab832e)) (q (ReplayFast.packedGroup 6 0x8ac23892b7265e220444188870bfe17f440388c711720f5c1e894390e66190c912921501c2195c5f14643a56e220c46394391102201c36f932f0bfa17fc2b483b7123624643a782d5059e190c5c0889306e250ec63554838b624da2a3accb928ea26eaa40c1d728ff07ec0cf547b82a6086c0eb54759a1e51d4a3d8b14a8fb0b3c329547ba8ee0874a3cc74f1232246c6858471256e50445f1927d02fd51d6687947518795136a2681d6a8ef342c2a48b14a8eb342c2388c950e9e1ecc58a4dff85fe37fc33d8530a8e71ce435786b5094a14c2a38c183067951be4248886a8db0b8c936546583025192a35c14105f151a60c584faa8cf4c8438454658ada0edc35182e3065a200e40188e097d3038c0708be8a7271d449c954638586095412e837ea8c34cf4161545f8c36195aa2ec0f70585516e351832ca8b300840b454578d16056480454558372085aa29c20d1c2151461b8927f289f1cc43999440a89b1edc40647b38a921ecaa25c2950f8d51261c9851f10262032a23c24505160afaa22c20d0a6550ee17186a1071e224490d943b0721510e44e888ea87f094c15f82bd0e7e50fa321c7270c864cbaa20c253058650fe1088342a87b12443e6543b83560a3a90ac887242a22044038113022200bc06381ab013a0e4a912c78f0f2e1f0c457861f244a16dc449536f81ee4dbaa1cc67f0db24b22a1bc0c3286b1e64416543385220144a18c0150fad50be2e9942d913a2092a15c1f323ea07c4093803d01125012a14c0472685509e379829b07354fc61df93f0a84b00f4978802aa8474bc404a5421841a04b29bec22d26f9507e0a0816ea8170a64a05541d881a1192a0dd21106fd50664398882a82f0f340ec94158f6e2072a09c0e3022150469ea829307ae080c10393d0a81f1cec46f540d840e0f5aa05c2f1005550260d781b1010d4f3611780d52799501e14992eea79b024c0924a4d834a4f323edc623149a1f6c3295405835e06c40155403848a0a229e6c3a92799500611992baa7ff06d40f847bfa42a1efa9fec1b325dd4fee0d7816503dd4fe63cc88b0a7ef1d8c30a865ea7eb1ab43a453f38c4e112a9f8c6ef07324fbe33a8748a7db08c49f5c76b07ad4fa631382b4a7cf1ccc16153d383664f4a9f2c037018d17d62fa82a0a7c71bcc1cd52d981c2188c96c53e18526237c10692eea7bf0ebc3a983cca7bb08749eb93ab87524eaa9edc7630c2a4d529ecc2970b394f5e2a487510af54f56149872f0e660e6c10688dea4fb221c45c921511024a3c16a80e10c4649f44738277022505fe167817ea7a70a4c9e8c8df279f1cec1cd53cd8dbe0e4a9e5c53524ca0e629e4c76b0cc94f1e38593c5918e205a9e1c2530686084430453c181da4baa9dfc0c70ba622743c8465781b607f432b532f8eb64cbc95b53bd913a22a23cdd28f0f354eee04680d302514ee69088342a76f039422653b58dea14d29d9c6130b394ec606980cd00554ebe908833ca75b14d429984910ac94eae36f81a5076e15243a882210ad2220444188072516231c1c9839103ae0764385870924c202742f0866d0266180c453924d025e1f0c14782ed0d42189444953a988e20b5c9be537b8c424dea9d3c2cb01c24e8a9d2c04301b14e8e1e6938502214e865ad8664a73f1bbc0db82f707394e7607588df85261f1a3dcc7b911bd4e6e0498128a73306b43718392a72f03ac975539580c609929c9d32f0af54e460da8532a71f1b7428f538d837e1bd4299538b881211829c4c40908ca1c8e39f84fa8caf0e4c14587c68ca3195c3918650a70f1d741e653858f3e20729c1c0eb0f8d4e063af83cca6ff00fc121537d8ebe0f34938d2710af54dee071844aa6f322e432a48bf903e22fa9bbc7af10394dd62bd9373911222f29b8c62f0f8d4dbe31c87c6a6db189c15b5313a6724c4a9b5cef3098e3c0296bc11325ae19529a9c86110514d3e36e851ca65f1c2c990c8c711054c3e95b921702254bfe41587c0a5e3017c0308216a5c7080444a52d98222194c96bc7a1117d4ae600f8094a55716ac9a7529d881213ea94bc4810cc14a0631782be901f203c446527b829a19ec17f527388d202e409452618e12169c385417f877e05fa38ec0430e390f9e1f3930e913308e444c524fa5ae0992920c3c1252d48f62d1923ca4730f0c97147a384761e8a0eac22103a9483e99c9320a3c300c495551df8b4e48e2616c5a7249d2936164927a94030ed4939496b877e4d4a475c571265d23a601992d891cf0eec97848e587864bfa471c34b1859236e5008a4c91b30b544b548d5876a4ae21fac3db07e9234e1ed929c8fdb17943f6477184121dc2467c3dd2481232e1f39280917700e4930488b8d4e1b2a1e7c3b5079d0ad61dd82b4852308e4148428f84720a3a21ac3df086921fe114920e8af715a42bd43ff87ba0ffa202c3dd08090cbe1dc832e849f08dc127424b846e092a126c2370499094611b8250856f0eec15b42b387760aca218c3df08610cae1dc832a86530ee4194438f876e0e3a146c23905190bbe11d82ee85d708ec1754875876a477a1e5c3b507950f261da83c887e30f6c1f84821807247821f6c3db07d9122e1f0848a88030f74200440387ba100a203c3dd080d121e1f08486891f0f84247448987c2122228fc56b0a3d112e2b7844a8f7b20843de481f9042) (q (ReplayFast.packedGroup 6 0x55be3608692aadb146c219556b8c8e1742ab4c07f2acf4bcc2e855658d8e174aa9fc5e10bbe37a4a9f8e88aac7558c019802f1b05558e6ae80371a9555862dc85d0aabf4fe43ba555d8fae1e5ca82555b859e0b5c50c555980660fcc951807eaaaf20dc3e05555877e0f044c2899b05c62642aa9c02f2a911eee3ff87baaaa3164430c4bcb85ae0b3c5e5554f8bd64a0a9a4c4d3269155360298080aa971b0461e5549820e01faaa3c017004205baaa2c02104d1550e05482a0aa830274061553f877e0f0ca9ec5f7016a0a82a9dc6490ba154e6a2185d2aa6f17843e155358d72544ea898cf9293629e2a99c10b137154c63d38160aa531794218437baa520deaa97c2d7059e2f22a96c281254d54ae4718c6aaa531cdc3a195278d96544aa92c9a112da0b344dc551389d247f4282850914f90dee3a1837b2a26084c27d8a790e6e54943658cfcaa4b1d0c1bd9513042613ec9a2c51119f14786099830d1b9a4d148f055238916174c44e885c9b9b168c1868dccaa43122ca8fc8611069547628485111395273e4e789390a0e2762a8dd4f90ba554663698a3eaa2f15bc0728200aa2b065c0404dcd8cda3732a89c3c1078654462e3806f04d1543e00f80d8aa1b114430254fd8b720ffa6e9c52324f1374605185e50865373635f84cb0d2537161df83c11b87053433d83009b8317ac30c4dbf915618026cdc6f90c3135e666c835918b930661a9835102be4d14349437b877e1d1c39b83bd1832366c6e08dd11b8a374c6df837b1b9a197c6bc86491856308406a83a115c535e66df8c191b3637146e98dc11ba21d1c39b83c3077a373432f94fc9aa330ac1658bb086f737041bd8dc31b7e37443a3873707820ef46e6865f0c92304c615835114790dee6bc8dbf1ba20dec3a382150e6e08241438d51024a373432f81070c922612a85c5a12a0f19243014dc19b820a9c6bc8d9b077e082410783bd1b8a07ac0e58dd315b137066cd8dc51b82374e18a8dd29b830a9c6bc8d9b1b8a072c104820f03d60ef456d82a71b36082410783c31b8a37040f58ac50c2a36fc1668ae29b83072c1538d789b7b0e846114c199ba60f041df946b1b820dec10a820907860ef4a838dbd2a1637441538dc51b7e0c2c1c38c19174e0f1c1658dc312f60a1c092550b87820efca358dc12a0e36f42fd8dd30e7a0efc39b8dc50e2a0c2c37f9509870e308aa83cdd30e7a1d1c39b83c3077a0a946df8dd10e2a371418586ff185e2ecc166865f18ad541604e80c6aa0700940b752df8bc24b7aa80c3c1077a0df2a7fc1e923c553f63248c2b17620b2c4c254fb8b5a53d256ccadb15b20e8c57254f98d720df2a7bc5b929e3014c20254eb8d8630f2a74c6710276122a6e3c14302dd1fc639b87430d9d0deea738dc12582371ca7b94eb07820ef46e9837b1b3653c401c84d329f2303433682ed0fe204bc3d388c102be1a4c1b594e8a9f3539c1868dc086f7374c1df83c1077a51ac1bd8dc1060e53a2a7bcdcd0b4a4b046e354eb87820ef41bc94eaa9eb01041fd54f38cda1a4aa78c3bf078204c409982f91b8153aea7583bd1b8653c41a78355145d53c64ff8351169d53be1e083bd06f10dee6e983c1077a3734a768c3d06f61b046e154ed8e6e1d0c36554eb8e6e0f043a183bd29ce37046e983071b861b2c1bd54e986f2370aa73c3bf07820bec17c858f0036090aa72c3c10786538e0318260a8fb188ca3e54e1875a2352a6fc3b70dbe224a0c0c3a303021a8c1718349065a2354a6ec7fb1029536e3ae822905ae4e8aa6cc4a109f9535e3b3865ea7df19e49f754d58d3a0b8c1a6832aa9a71b7c385544b80564cf4a2554d18f8e0b0c14b82570b394fce07293f2a99f120c21454cd8e621cfc32f54cb88fa1982640c5071901532601f802aa8cf14ec36e875104424f5c1d89466a98f01440198081298b4a8c1f754c3837e1bd429854c18ec21b3aa5fc0e701d200aa9c2d385079d52f60d294bb8dbe0e42a5cc6b3068952de3a8853b0af5504e115846d282552d63518181065d52ce11994b186ee52b2a57c54903b14c863ff880a8e1b4c8438654ad8ed249faa55d21309f552a62a185411a55529e1ac817b0d3a0cbaa52d4a522e21b0c8ee54a58d7e1b1c8ba5479834a0ea436f9478a9470edc36f8621112552860c584fca93f1b749c9549d835e07aaa4dc51123f9051e0a58147042d526624c8562a92f124427a5495950615244f7549382f605f46325491844a0eb43a9835d0795523e1df81b3042d507607a862d283952360d9839aa9171cbc3324d21935611b465e4d1d88d633a24e0c9c11a8627742368d2093832704238846f1a3927064ec846b1381522631c80f708c9521e9a5868ca8b70604a2d54859012205aa17d42f07e14e061169380a8f3201c1c9545da8ba26eaa3ac1b325f5517668584711a1d50ee11492bf0eba4a3c40a83ce8fa7069c2a087d2a873485c08854078366501a997c1810d460804400832c8f6b03cc12e82c28203124427c40ff834a0edc10e810103a603fc08387b18f761eb40cf41018f6a1ec43d6877d0202067a321d4751a1e190c65c522580a2093a90ac63928b9195e10883448c87190c685822b28f214dc32b4643992a190c29b8d0b0caf14ec2a28d0519e606d41eb872f0a6212448fe4643987a342c36f83b7123624643a781c30ad2) (ReplayFast.packedGroup 6 0x1fb243ac75f10e9507623e941cac7b4284156905eac77080c106812aac731694469563796ea11b45be5635813a1784147563389920fcab18c5ab07e558be2918444ac5b166c909802b082213ea0b8c02d02e150ae117942aa8d31ad4a3456258aae5892b15c69d065958a614995a2ac4f15eca37844cac4b1244b105623804a006c09081e701b158860da8530ac3f1cfc39d867d16b55876105820503d901a60348216ac3709641a1444f81ca189c227561985960f2494888e6ac2f08bc0748216ac2b13342699004ac2716ec1265611a7de0bfa2bac57501da085ab07c21f04520894490560d90f2217a590c9f902ae2c82b05d60b2c1a309c0a98a66ac1b05640aa8a2eac1727b456d815715fd58261cf83a115c12a6654c8aa31532140c69b560785c60c6ab02c6310b3950e616780e108e250e495b4a018ebe2802b01c0e308de188422656018e661cec38954558ec21b2a2b8c57128a957fe118927eabfb069c11081d89a2f345c694846d138920c6099866d10623732985c5b109564c2aafdc28326fd552e189954aabf34b0421255f785024b026dfcdbf104d57d690e8782abe708e415687ecabe31e3441c558f896a563aad5d5ef2b5628eaaf7c5050a2228daaf6c6bf0d1954de11c85a12a6d57ae13592c0abd350b497355e78dfa1a326f2c2ad1bc957960128170abc700940b455078bc2541aaf0c14102d1577e2d8930aabbb0fccaedd435018d573eae78824abb300f4982816eabaf16ec028827704995756a1a83f08f7f1efc089556d962a14f4685484189d633f23e0c07b0181004e28d83df2ada210490f88610f82004c24655d3a67e1092ae8c0fb0c7a120a9a1c04b2685573e44e85ccab9b0e1c96155cb82820bfaa93c28726fd47f60e181688e8301742de84028e6b1cd4a93857326891cd639a85730e821b2c8fe53458a124d123bdc77b1051572661c8add0a7a30daae3c5ad26d157162cb84a89d673acc4164bf5999234bc1668bf4ab8702d42fb8446ab6711ac53f5527ab661cd43a09526a78b4f1438355c1868a0df2adfcaa514761a1455153e981ca4fa29b9d3730af556f6797815aab77219c41255b98f261e1a9bcd379079d56de3ad8471256e4dce9b98654ab6b50d4ac247778f261dda9bcd379103556ce2b98a78ab630ab412655af91662282ad6c5af254d56ae2848c48ab5305049694da58cda04cc1f98823105a20a409787a91b494a961f492a4ab4f16bc9bf55a58bd610faad1c6f5037e0e6a003c5ab11822324097882b000e0fcaabcc5df0b5255e2ad0c7670da5567ea1685d0ab3b1b1c13a85d2ab3709f4a9d551daa3a273aaccc05d0499366e31e8d9aaadb027cab65597912e56564048390ab271e943ca55918d7e144aac7c51b19d956362f58442ab1729dc2888ceeab13164413255878bee1112ac2c09f0185560e04d876eab0315740da8564aaff15742b281b50a6955f62ef95718c8e180aaa1c09f0bbe10c2a98c5b900a6100a421c31520f2072c46487a71085545e1988266a9cf1bac38a54a18b764892a0bc5b90ba54bfe19882fc9d671ea40af4ea18d6a5282729c41700ca10a2702c29903760e526f2c24d05b637163f387c89b6b148c9844da591660bbc45d83a90d29365e10f94169b1304ec338848c9b03545c44a4d7b80220bba468c81f11a135d641583ec9ae30dec11b873d0e6e0f041e186ff0e2a2ecc91d8249182d204609788109a971cdc1e08743077a1b2c1be4c0d877e0f041de8c0b181a0e8456b47818f0220b260cc26d2ae11a3eabe8dc506f608dc1df83c1078655cc6a582f905f6539c01286690b2e0a843478e771b723a846f683db097a178472d8e19055a242c72482871ae235ec759490b87860ef418795808d1f55cc6a583c1077e0bec2cb83c305f200941508d811b1219a409885fb2afa371439e87370e2a1a3c6f08de51aea3772347c31306f6178434786ff1c9a242c1568df89217134c01c831307820f0c1de8ba518322ea2347c37b046e0f041e183bd176630bc60b890b04920d4c3e188c10d1d36262fd837b0e7a1cdc1e18d9d0e2a36946cf83111b2d36061df83c105f20bec2cb83c3004a0a846a585fb2ae60dec39e87470e6e36046ce87151b4a367c6d8865f0dfe0ab43248c069b030efc1e082f905f6165c1e18025054219a409894e71a9617ecabe8dc506f61cf439b8d811bc21c547268d891bf5365e37f82ad176536062fd837b0e7a1cdc1e187151b0238147298de51b130ab418a86ff1765360626983db0bf60dec11b873d0e6e1c546ba8e371bba0a1c2f08d591cae35ee47485bb25fd35d62698039077e0ef418a86ff20f2308c61788c9074254c26a5cd972ae655fc6a58db51b26134c6ba8e4706260dec1df83c107860ef417d85972a8637ac72c95831c2935d61ed837b077e0f0417d94e70b2e09ac14395431ada3abc70a8d811bd5352e1ed95731b8a0dec15282a71b1235ec25d8d751afe539c13582871a96363c6be8d8180a223a42dd82ad104648741264d759aea0c4c1528d7b06f60f0c1de8d811afa560e1569581878e2ea2abed57d0b56169cabfcd83054e39caabece770b52365e6cb82a71d6d55ee00d802501b155e61f992210c0555de0289558aaeb0f041de83791be941e625f866b20f155ce1df83c128d555c615683c705b1550e1df83c32a85)))) (q (q (ReplayFast.packedGroup 6 0x321aba7d1531f9e0c34890574d94e20b345134a91ad56056454856d38d0e5b4c549574b859a286aba4caa114da0b345115747ac364902a55d6ef29552be61cf83ab075a2be2b85c2052e155d16b048ca715e60ec460f574394da086c580574186fa0a041a25721ae420df2b9fc2a702515cf639d87330e33155438c573b97f60b34667572fae5e2fda0edc3ab2d8250540ed573985520e641505737996e32d42358caca51b088494657358b1a18ea57ac5431a01074e10f83ab2d8250540e9459b87560eb459a449b8e761cfc2cd867d093600aa563c3ab073e2b1a2ccc59915c60e84610459987560e7c57a45958b2a1662599cb33059a2b561d583ad15a92cce1d583ad16655ca63a3873b0e8a1cccb9457338bde110ab98cd4319aa0b34600572f9a6a0b34665572d814e029410b5637ac6e255ab95c2e328b55ca69808268ae4f17041445725882e109a46bc69d11ad5c8e17f8344a843080ca10568d87d25a32b90d45106895c562889714ae3f054c3dc5709840a5c22b8ec73b0e661c52905d20b29a5597607680932cb91ee636e8543034e1ee2b8dc50f19dd5c6629d8c36ae2f0d645d257158a1e330ab89c06103195c462828a96ade7155cb79570f9ca61082b60c21f07560f2ab03c17b2c0e0b8cb6087f29023164c2cb863a8f73075c3dc92ec876720441d9570d86820cfc0c38264ae1708440965709842204aab83c3a501fd5c1624984f8ae07080c1eb4173841605ca2ccc5990c755c0620484f4a4e701cc93956ff81260a22b7ec3452df749ec3e648d7a9be1b7c1d488d70e115be6a5e83a9034a5132b7bc4092dc9581631a9604adeb1a1c7eb56f183165bc475056f3892e5882b78c67b06895bbe1f483e509e95bb60c583450f9a51461f4867b0b391dc61b8945104a61dc2b75c41700da0d12b74c41708495b9e170867cadcb124c27a56e38b3a5b8624987ccadbf03e410b56dd86be2852b6dc35d18795b666898687187d5b5e29a820b09f95b565bb815716a15b4e341868514695b463dc81d6ad9f1a2c61e56cd8dbe0e3ab65c51117015b262158534a6c34e549b056c7a4f6138a3bbc777018d5b164db96c38a2224bab5ec1532d795b063fd880706520ab41c756bf83160d12b5ec3b125195aee2888922ad731d5c342870d8a924f5c1d8870cad6f5ae4b5b8ae2ad73054c0aa8c44ad6f055c58f56b58a12256a996d32d0af55ace113822312b95ac62888b1c9727141c5c956af80a653dcaf8807ead5b0ee4351880329695aae0a98b2098ef0dac1a88c76ad5308bc2ba56a782f658aab52c07f0ee71e143b952718ebe49c443a4d258a0e3492b51d6652ac15a86204863aad3f052410b563dac7a192c83582ad21495a7638186ff22dd101e2de8406ad3706fc0db84a6ad33062c1a155998b7a5662b4bc21f075e2352b4ac153033d290e34293d714861b22a40c21d0a924f5c94688851106041c3d6928b29014a362a493d7251a076ab49c7510f655a465ab8ba3157e515c5c55165a67e4a6c15e4d3b9a862a9c4c9c5071a75021e0db808692f3264c4bc8927069a24a24bcc35906ca25e24c9c993187a0d2c49c503da07a30f46098359147940f681e8365069a292a81ecc7706962a9a787d20122ca19248b14edb80d6099a6e2cdc51e1e09c476d4dc584fa09bc81e42ddac26371416e568fa4f60d12b46c495005534b6b418aa71a5a14346a14cc794e233542868cc6ad1706fc1ce568980de0992b37c06b2cdd5a1e0289656acdb03bcb3647c58b76575c3e285d0a9bb1d6411294dcad0b334c537850719995a0eb418aa10a162a3ab41c5110a1e34a2321c6431a915a066298b2b1a52515c6a2567f8dbe5192b3dc51118793ff6b3d8ffcacfb3fbcb0a900cacf71934325900a9ffb3ff43248ffaacf3055c343900d0c92403ab3bc7330e7e1b4ab3ac2e1063159ce20e84faace3018c0308344906f1f2c41b925aacdf0cdc13354dda94e53741e5566d81520af2b35c5bb0ba159a692687ecaccf08440925665a5e601fab31c23324fd59860299656acbf18e4241565d88fe04b2b2dc7330e7e1b2a965c27d2595596636583828193094c1a140c58192000c06256578066595aadac0372b6a4b12b2bc07f25474a8c4694f37a0da09bc79b488781d60af2327c8871172193ab2ad6552cae0d7c1ae8aa6acaf30f41b58a3cacab3364615836514dd594e15d863aaca3080c1068124abeb00cc02895d72bea01fab27c22f03d5593633692aaac97160ca8552558b76174444d88a3243a20ac92a83f0ac9319b409982eeac8f499427c5645ab3e0fc2a68c22f024950be2d2942ea9174b84a68532f8ada4cbaa31c73b291503ce0799462a5b30b3c96c53a384524e8a920c59b248158b6356962caadf168cab7561984525862af3c5a72bcd55ae2d0956aac8700dc1f85079862a41e2421c5a7108555c62d09570ab371684acd549f8a76527aa57c221295d4e9e11493a6a8af152ca2b47b3874e1eca983d4e5260d1e8e18687a29533131cb1845018a022a62a1cc22b287157f629e95fca6b316949ac4831861a20c2b20c03707e51dd62d48774aafb1684abe54a98a7a52a2a1dc2d728754ea611593a8ac7f1dac93f561b830e586aa50c2772941536635694d8a97b0ea4a5e53df843e4f7a9ebc22127ad4b161ed92c491d30f6c47447ed8472) (ReplayFast.packedGroup 6 0x235c9a3977891af190c2ca873311ae5e5cbc283d7040a275cbcc97752af61b54684850f0e7e0b3c5fb8905159e2fbc27c81531515275e39983d7040a5dd439f898313ae23b44a481530a1e270cabd86d5139e13e4545c4fb092616fc2048a8b09063ff25f8d315253a18ea5e5cbcb17e23312bcbd7970b2a190cbba57978c86165446b8b2904461cec39f97992f2e2cacb418d4514b2054c1d887b91a820404a4b820b0b7e102494293acaf2f0b3c5ef4c07af0e0b2c60357858b2a5de632189cc97e30b2c5f84b298b2a190c4db4aab8436054cb8f4a47948e268a52bd1630d7e459a523c9c5059a25ba51ac5e70c31235eb0389d88c87190c594862d1556235c23689f18a2229d246bc7332ef20f4c3999779268e2ca431586290c861d5c2b4873b0c361cfc1b8823f05460f5c6a48203040a0e6c288850b13e65bbc27c94950b3a124c5238a352da62a4c52b88d713e12f565ea8ba9074e2efabbcc6430a222aacb5eca630596286aafec73b0e660a9c38a4b2995562ca49e5ca7f059e286a594c5110c852aae2ca96c30c852a7e1d38c869517179c52fc6170b3927e6bc282d72ef1190e05c85950c8624e4bbb8a272eca18b45988a8b13f2352455549f98e664d1c4fc8c3d0e761d441d887b327ae297c4408883108e4a2c1e983d727e657f41b8820308564f2c54f46438e665e7432193472f35190e399979f0c8635245949647868e0f4a6a4c6152e392ca6bce86430c5a2cc4bcf873316522fee1b883d2966311b46744b2981722c541138c3d0ad21cec399873f02a65af463c817b2e0e32ac59483d704060814b2383988c875e7cbce80b9078a165439f86430e660f5c102873f0a0e270498a929d0c76179cb8e49c19a760b3c5fd4643844e30f4bcb8d4916620ec4b5e86431382081494e8d3aaf3f5e74bcdd79b19712b4e58282cb15a55e762ca89baaf370b2c5f14c0998120b2c66e5799975e0b3c6295797859e11c456996bd18115e561b2955aaf2755ec36a5791881251a2bc7c50912e15b761b582cb2db95e360a684a6af175e2cbc689ab06ca24b2bc6c35d06be24e2bc5cc3d12fa0dac4935785af0a3172bc4cb03059e2b22bc3ccdb059e2f524c4c471196d101e02e840692cf26244b38990af0b0b3c5db57838d0e55e2bc0c7512c4d253e4a783ad075e24fa4a7c94f0756261abbfc2cb04521d144f283af14515de61658bba92cf0b344b35773aee625926a8cd5105ae0b3c5d45773930a0b344be560798020b3c6a152fd97c20b2c65b4ccd8d0a581a4e7d51d139e5dd4282893297f347944e689a58a22556a4b8cbcd134a25c24e6cbf913992f365e682cf059633325fcd2fd05ae5de25e6cbcd05ae2fe24e6d77313ad26964d282cd13995df653682cb14455dee60082cb19a95d9653882cb144d4bf666982cb17fd4796bb291e519b20b2c60251e5a3ca4bf2bb2d76513b95dde5538a27059e24e2aadd7772ab624b41668924aef30b3c5e7577794de24dc1658a24aeeb288c55082cf12692b56bba82cb15aa2ebabbac98307562522bb9c973059a269abb2d1e513555bde39f96f72c095d7e2488562aeab2fdc600850717f52fde288850917ed5d360a184dcae9310340385741a4fe08141a1550f802e543ab6bc73b0e7e5b5ab9dd1671fa60c548a457358c261982b8fc2e32df131c65758c1118ea5c7c63857318e9a335ab03c1530dbe581a2cac0930b2936065708baf18aa31046088d81183d5c7e10d971eae5f0a6405b40878376021ab94d1510c92453aa3cd47910295c9e3ae83caae230a1c1418342abdf0d0414283449b03086c1dd81a50dbe1a742b78d809e53192c8eb47458eb20f2a2cac733256a1d142ca86592e7d34fe5808c850752335a54dd4771a2516563a2973f0e8a179c39d873f08fe165431d85bf2e4e5d9415296512cce0e6cba0927b09fa264a194c17b06511d1639992b50e8a04a4b8593bb252e1cfc4c996ef09f613e420484112e6a4ec424a83fb08511d1639992970e7e11fc2ca8a9b2cc6264c3a2966709f608f4b9482888e8b1d1c3a2873f01a6033408c8121242652ac10b84f90822052c9d84a9b88fe1ccc11e8281256a2a6a69dcd3b14b25c445504a9ba52e1654408873f13260df4a3487cd031616fc2089755250a3ca493d814d2ebe4ec40159651016d296628885091a6927ce28295ef153629643d989f29653141c59496bd1a7d264eb9d89932e5e5c44ba44993ae765cc44c9974cae775cecb9797490a0a29a41668a20ae5f1444284972eae775cc4ba685072e755dc62df8416aedf4634324918aaec30b345f15759859a300a795d76f0a693ca6a0597592ec12c86590864d0c923caa590cf290c963cd22ccc5991856321c1d28b0295232a44590576f8a6612642b2576d81d201c2b94c06f2e5216fc1f2863b250a4cfc2f887cd23ce053493d93b1297e00ac0dd80b6aecb046409097649af3292c1a98a6e98ef31dc6bc57518b325d42bb5c14d09f15da61168221044e27b2bb3c5650ac6135429a5765819a034c3a387450e7e0df4140818724220d14b4f93b0aec70ec466e57618be20a82bafd755047a0bc4a5f575d845e0354092575b85425d6601282feaccf0814b33418781d2061c038574dae9a2a9ab9ac58b2e695d5e00f801704b248440385755ab820a22ba9c30922515d4666d8b030752)) (q (ReplayFast.packedGroup 6 0x142c5334ad5832e3f3a569c2050422049a54fd769044a087c4fa4a87829a138a542c293291929ae36e81a70a861472385d6d10e15299607593cc94b7050c33e480fa7ae203c5264a55873e32aa524c1010ac5290ea3b93111a6128de0dc8f2a943b347468749e593ca0e8c1d78af693cb2cd41d08caa93a7158c27349cf892e15924e5c5bf2d412696bcd89ba923f3c440838f7088a717bc229843e91df1ee459983b12f1123b6b1587f983f60e423dccc0705ae5e1a2cac3a718f5003e0078733268e1652007c8ed1a92003a2cac5950f725af449747b98f725e6c3fc88d78a2232d23fcc2cb0a222f7a3dcc595137614444db47b382f65c1a36dc36518491b667b681071e19190e4d683b112f9003e476862d0c861654399891f001e1b645518a3b126a27d45438aa52b7e288c46b821d07620f4c3d983470db51ece0858f788db70eec2b78a3b07621d3439d87330c360f4c1eb837104060814524869d0db62a543d992650732296c0d286df05c6565a3d9c73f09f11b6e5248a3b0e76186c36d83992cfe296a36dca490e76186c170926528b64cbc40081a710962a74b64844a8db3003c58888ed0f661b6c085891f001e1b643218d0b18721a141d88f788f67003c588891f0e66591c48f873317f623b448f800f0db61b6431688d71a16088c3d988ef02a61a1428483b10e661cec39f83d7040608143fc83990f7231c4637810102da3fa23dcc22302a60ec43dc85090a1e1ca464c8c9d0202328a3fcc61b0e7e0b84932831b0ff21fcc42587fb089a5a9c1fe84fd18dd23be3a6873317f62ebc1dd856f0e761ccc30d8c1102f636041eb820307320b8493296a71002212c100844b034e10ac29a8c4e8f673104111815307621ee468d85091a321ccc39f850f1a2a5e5c08046d98c5a351c5978d1f0ade1b6462a815306ca1cec399873f18ea05ecb838ca707ae080c102839924ca142427c8d388db7003c48f88ed0c5a165439d89d913b6260c4a4836502a60ec410d87b90a12274c4e586d9131e26940df95a30c0a4eb236cc73317f5003e48f88ed0c5a273c4f28a831502003c2368a74801f18b431e89ef0ea208ac399826b0c3615249eb88850fee23bc34283b10f66519c50e80e32c4e591c1ee854907624f5c44188c725da1b6c36c87252d721d442828a430b721684ab0889b24ae1f0c0078404943b1cec3998a55150a06fc1e98399068e59d2477d3d7110a1ffc2a4875104561ccc39d861b0e7e28cc47788f12756038cb138a2d07fa0f4c1eb834706e2080c1028a2b07320b84932945b09fa28da4f2c595125d273e28889cf123e23b43168c3d1a262cc458a815307621cccb239480939f1444bce491f8b2a247c4f2977d0b2a23b4316891f13ca273c695977b1a4e32d41b2822311ae0b2c56a8ff729222b3c5f38819103a143c0a987ad10962fbc3dc8bfd09222874085810d28fe074a50ec61b089a112c1fe842b2dad279639d859511da18b448f861b153e1d5c569973113ca29944f68a2f01c611b434287b327ae519c528888114d6211c0df844b085628725f8c05d049d287628293ad14d12796b6e82cb2efe279450e881d08da22249eb4ad38c361654476862d123e144454fd769187a5d945698c0917d2054c1d887510a922a7c65e8d212c4e52041fe8a3f0a0e51a46674a9f8a921d441d8815306ba076c0859480923f5e2c4fc89a713b224d44ed89831292583c4a787450d0a247a4fcc92f0a2226ea4e7ccd70596300a4e0c3ad153d1ca60a9817b06b20b8c0d297072d4e1ca4aca87fc934b276c4cc894912e633344c1491f9032054c3fb831c920b482c52648ed934a23b411f86430b2a1ccc4e089cd2eea0f5c1028bf10e660f5c10282a90be2241448f8d3b2d064c54b7b863a920b1cfc16789050a1e2fbc5fb84fb2dee16fc31d49c191da4f2c28889a591da190c2ca87330e7e4794bbb960707ae0814bc282a90be22702476c23d0c861654399873f2f4626944e6977511da0f5c1018205040e143c4e189cf09f213ec24a85bf081210444fc802b250a17c405b49a58e661654bd189a507ae0814bcf873307ae081432185952f415e8e2ca86430e6647941eb82052f0a5e8615485f113f12fc6bba85e70e7e5e841678bf11a755e862f3873f17e22fdabc2c5e70b2a1cfcbbb979f2c0e270628397a12f0a2702bd0d6070a0e4a744e0579f8bce27e639f89cf13f25e1698a863aaf07144453f49f9a53a273a4b3c9f912cd2c1e1d283a7160d5cc651482cb14e52ca61d683a71911190e3998643268e2ca27fbc2cb17ed34ae61482cb175d349e3ac973091af038c0708be68c87235c3218a7c91af190c5888b290e66235c14383d291af1ccc59485952af61b541e98371054e235c2ca86430c5a18a49418d492f0a30e40a9873b0e6626dc10d950f0c5618f439f823d047e0a8c1eb80d904060814013839b16b63fdc20b9705275a143c6958d2729530ec43dc4ff78a12054c10d873b29525e7c7fb93ad00ee158c76854a98e761cfc29b85332f065b94a548d00af0734cc2a18d389fef054c10d873b0e7e1424bcf93ad2dca158caef90071fee3fb4bc19008af3f31bc64e971f1a715e661d88ca6af2f08141eb57858c86342a0edc15303b52ca6594864319692ca63218b292ef30b2c5ef4a8b8546568a4ebc64d0c96477246bc5950e66) (q (ReplayFast.packedGroup 6 0x15a40cb84b30a2a12246b9c85b10c9104e75a84131bde35ca5bac86b1069104e2b785691d462dd472584131b76065442c878d1c36043413c808296f302940558e1096eb39e46b98eb51b32213c6ea92571d1a3a14afa856f0ada2dd42048b78885b15bc2b585df08593ab60cb85149bab09ac75682811ba93ab642c878d082636ec73c8d7300620144a8a4ea3af6a11d273cceb51bdf366442792571bde39e4746841b1d093a362b7856d29f936666cc8eb49b3721ac28a442f813e10ba244c56b0ada04d4244448fa4a621da209ceb51bde39e42098e8d091e213c6ccc56f0ad211cc3268e1a891f15bc2b5856d24a6216c216842f0b0e177c008809f1d72123c6cc8ea309b250a2209cdef1cf2520c6f78e7900960f8c2b58ead08263ae46cd83fb0b1e3ad4323941d19da4c242568ea2a83b3ab42b7856919de339468484ad283a10e475197bb828600aa6cdcdef1cf213646cd94c32f7315ac2b48d009b37104c6f78e7909b23ae4bdc885d1b355ee62b7856910a211cc3238eb499ef014c20044139d5a37bc73c804b07c615ac2b685ad0bd60fec25584d91d46217c24386690b3a104ca618d9a882715ac2b6843f19ee104c35884f49b3712acbdc8ea290bf15bc2b5856910ba217c428887908e6366c2a657b98ad615b424484871b1204c433482ff1c695ede429889eabeb09f470d4defaf6e366470d856f0ad20a8c1538def1d72178432585a90c0657d423957b79c36042c01b856f0ad211d442c88510f3220949598eb9054a55046f757b5821a386a176c67105d95ece36385d6af631d941e957af870e0ab497244338bbe10cabd6c02f00fd5eae90e9224af5315241d793a8af4f1d6c2bd57a58dfe169c30057a3a6fe162c9ca5271845a49c2bd0c2332cb95e7e1e086ab0e915e7634c873f065e091416153b38c1a4ecaac3c0b52b0d47a68f48268af371ac427d5797a7de0beaa26c1a5289a2932b67c6832d9d19ce33b86730e915e3635687490cee13f2bc4ccf518661a14679578781de1f1abc2c7e50f215e0e10d821d125d5dfe4298826aefb49e437985f707355dee0b2816726794db6072936caeef1a9c352859caee718bc30a94d694bf183c52f5769854a50fa9c2c22927095d9635a968eae8b1aa436557438d525cc6204929d042211929c2d38502255c6e16b8b32ae2b102421357078ed2598ab82c73928a91c4e3b08712ade71024a444b6f8d5213ea042c4a30a69020e0428001010525464a88b4512be0b2c5b74bcba23213048764a479796291ab78c5c30e915b9614392c0802719ac00956dda18a432437e90ca92ab3544bb9495192aa0b5c166895092ab2ce41678954adaf00ac99e806305855b465b8896105ae2e82b64c2291b015af61d383ad18fd5ae611483cca65f4cbc873911909a63efaa6dc46f29b55a9e2f9843e8ff3206440a87ff100e1fe419656a38ab61c6ab50d6fb23cd5a3e0c594690f9a591cb4756998e5e1ce43655689a3d6434a9f9c73b0e5e197a9f4d3e927e6058e42587de82bb058c002815c957f014c32485a104fa5a8a55acaad157e0b3455a55818416084405b503984f609c481c4cbfab02593c2b241d1839a07447d94c7d8b5a186257ecafd18fa0ea465f4b63956a2dcc1d48b629a7f5d1469f4cd38576334a6a0cd411a8a150c5954bcf973e150c55e4b43979e2d0ab19c0312c6541e62d496429087169c83c45f1806a210a2e0c5f10b81328e0f48ca29a4f1d5c69356838d5a5c12b3fc3592d4d59d635a96f0a76f1ab4b7246278c4e4eda54cc0331531594e37696f2ac9b1ad4b4c56478b8e5a22a6cc18529b135c62d38d708fb70eec3ed560785a60b3459d5597ab2e343a68ecd1d2a53581ca948cb8ac0f0da41b68a62abeb214445455bf823e1082acbd7831a1155b6ab68d04ab2b1b0c363911caa530d9c5404cbd997a131c2648fc4a9032adc5b283a116d151be2f7843ea6731afc9a64b8f973a2e3c2848a0ca41f483c99c84c9095e400a692cd251a514f3688a9119216220c47df53cb858a2f829bbd3770791334e0318cd2a70f082c29853758a9a4dce43c8826a69b16ac01c84d3269a1a5a9aec0372c9918ee31d8b7ea65f4cbc7e284cd1f694cbe26884cf21d912062408128a62b21443c8531181d60492942ca632417141c6584d259a4a2a3c800c4ff152d34962868d24979f2f3c16282d317fd194e3ad93750ca52db626a95de96872d0c5b64ff7941e281416689fc97272e4c508850514152e4e2888b92917f22fc5994b918a0e2e427bcc503171d193e3ad864f0af517062e096529e633bbc863827720353cae5038b6906a22d72786cb6914022df231dcb7d08d62dd222bc5bf08ae18ea6c0c8bf270d2cc635f964c917f22fc5984d49814654a2698c4cd096a3cc2695ccf119de11ac66f4d21855a331a68fcb790a0e281a68eca0717020dac5b44cd38b820992667d11f09a63f0a666c0332555331e13b95f4997b43b42658fb49947010c26b935c9933065c7df4c758cd61a52638c2c914312f3e66982c9179d2d0e5cd82cd168530261d08c0898df1d6c9b94c4f8072134c9554c078cf65e3254fca9f180d3106a3793f2982314f46764c09834a365a5fecbfd1a15299e663971514cd301ebb4974297fb5c6c53e4be7a00212ec7f64b338eba0f3a533ca6714d92cc63ae865294cf) (ReplayFast.packedGroup 6 0x1fec40388ec9a6f010ca0f4d33840a49fa691c6a909e9327611780d503e106f60de8e9e989300ec6f74b258ed21b4a468c23307a1214e0a98c428b670dccaff45678de2167421b85328a57081cb1f4497837e1bd41cc41db86ba076a22ec6a9253910e621094f5084d104e46886c887d3102470543e3893a13e2175c7330e625cc20fcc2eb08260f8c6da83e31c965ee46cc84130ada15a423483e9092e0f94204840d0816348c37884dd09c6117429b85550aae054469c8b2503f210dc21c859d0a5619f4bbb8c491a6d14ae0a0802b007a0f9a0fcc56d0ad207e468d8e11193a1cfcb0296e72df1125e23483e308410fa61f18e4b2f7236642b3856d0ad211a41f48461084634cc6918499092e581422f8465087214ac2918207042a509427344619c9615b42b4840919f10f8e72597b91b3215b42b4846907c64b942d98461081210346918499092e0fe40159605087203c4708446187c615b42b48d331a46126424b83f909aa581423084650872214a699c49d1c2d16ce2348e4b1b320bacbdc92e5082616cc6994c498d0a3122699c3e30ada15a42138d6b1d3a1224204840d081636cc69186f109b6012c699853108723a7a2d9c56f0ada15a420d94891d023a74243885d246e219c1ff925b0a2616cc6e786c3272a0a1472252e58826366417592e4a613132c6d952e58986132c75393691b653a7e0dc802a9d3711a42144e798032578a725c56f0ad2339221ec491276e525c27b87390d62082c909859d087a14d270bd60508be119421b82112f36167222ec20d08ba14d2705c4f709ea084439f84649c0f4f1c1e54dd5a82a0f2a6dac4c71ce1118622f84610e765112699c52d0a5e1ceca294d1b837e4ed2378c6ed0de2167268cd7611a1d217e076846490b316ac73c484f80325792239c04701560362175c41305d6191c2d1856f0ad21afc239885110ae22a445188338b9a160c3014479808a090a23ac4c31cd90bae175883308ea577c20984ab08f21354707886510b6121c1538d8a88f3104c255884f1b32106c02083e30ade15ac2348e0f10ca219c92b8e9b11863a3426c8d871b563734714814d0cf6217c42c847890bf581422f84650156214e07a802a909f12ac1f18d990826383c432885b090e213c2708d8b1d36012c68d8e1710a61034205859d0dda49dc296813f016600aa429c479250614b42978739041613e2427c4130956383c43292571d1a366423484d9109e34cc6c3484f87c6011c2138d1b0932125c2488479081a58145bc802a88f315bc2b685691a3111d617588330826577c2558e0f10be11a442784272bbe12ac209886910a611e423a84d91b6a382a23ac86510b6121c43488530ade15a423a8d6490bf577c255841309aa383c432886910b6214c24384791c0d213e6cc841300820fec20d84ab109e217c72584d51baa3a6e92b885b1d1a121c73e4e4b96ea39fa42fc56b0ad214dc2708d010ada15a42488cf8909f366402083fb0956106c209936909b2213cbdc8e1710be121c73e8b759d1a2dd47074e178bd217ac296484f909e3a6a6b9cd73090d36d6209856f0ada11a429b8d33098633acb8a8cde9a6715b42b484e119f215bc2b5840910b312446714475821211d2419c8331d520bac209856d0ad21afc261851310ca495c7468e8310b2106c6b74859882615b42b488331d52130c35f851305d6219442d84871d3e21bcaef84d91b6e1e340cb95eb1c2e020a419c2eb1b32104c2b6856926d236dc35f84cb0a26219442d8db52bbd0bae41982ea90ab12ec427c48710ba219c707442f806e10bc41d83f09067104c2d1930885d739d41538d8505d6397c746883310a637f423cc56f0ad21934085847885d70a9c6c284130b4636642b7856905d6357c0848dfd0c9a09f472584790d8221649728e3d0f1a36a4a9697ad00a23722175cdfd0ade15a4326810b08f20a94972803f109e21546f18e4f1b524934097886b05d6383c71384ab283d10d62b7856b0146179421a4d1b8ade15ac2b685691a66102468d52e5806a15bc2b482a51bfa378c727864d021602740e58479262a02fa175c66d06165ebc1c382eb1b924b9418f948385565442a14c011017d123e216848f0a29197631687670cb950763b397449c9715bc2b4810d04fa11e4bdb85d69c1f15b42b495909bab15b42b488652b2136d625584d5090e3a7a6ccc5b10b5e507470784130ade15a473a8db51baa213c6cc84729bab1634929885b085a398c6e98dd51cd536d67078d851c1e39d420985690ade392c23a884f24a610b4731885510d650742c78e710ada15a435f85130956132c2588da91b6a39aa725ce0f1c9550767078e711c1e104c736856f0ada15a435f84c30a2621a442984730c9a37f29a9c82907d9383e2098e0f0b3e4c262b68569098e1afc1f695bb0a2510be2b7856b085d385e0868e169d0b20a44358eac9c1f104c2cf8e85098e15bc2b483ed104a2144239864b1c1d3ae603284209d6b135c9844ea389ae36d228ac56b0ad2145273cc4bb1cf13a162d78eb09cf30fcc9a984878ad615b433584869bab19ac2b5856d1ba9392e0858dfc8a9b15ac2b6866b096e1534b0684868a9b15ac2b486fd096e15326f7c0ab0055375625884869b7702a40154d998c9637f2259c56b0ada12ec33584b307e9145637e854c89674d4c24344898ada))))) (q (q (q (ReplayFast.packedGroup 6 0x192c1f68823104a209c42d88511156180c2c3953f012a3ddc0a190669eef4dfc2c5803f083a01941f2809501f6419c23b8131027e04f40a0844910e6105cbed916898a309ac9bf858b007e5fb420e806507ca5f5c7578095118b419c0a1813f027a0504439d1ad06fe0e0cb5f82330aea105a245c26b26fe167c290841b20aa5fb4032803f0b161634245900b00720fcc416879923ba466c18a88731f160a8c85282ad26b62eaa245c64b07da208c4168825104e216c3cc8851115648c42bf86030b0e177c46283e5211e461c15180b51eee00ac085813108ee112420b844709d2127c2459192918b1bfc80690a705463e34439c10b03960312290c26b26fe106c20e97ed0cc21f448ea852104da09c48ac91a7236e192c99b8fef22f60c5461d4521883609ac9bf91d50fa2163c2cf9055007e1074bf6866100ca0f94829905720b2192c35f9039266e3e5c290802b10e60bfc8188dcd1186231444e88ab0b9a160cab84873812e0e1414c90130bc20a4492688a72ae114867cb827b0c9614842718cf08a4304c4242814d20623734418866d061a23044628c45025e22ac24a849905de55f46258c51296a06b4371852110e61ff299bd37f0b1600fc20e806507ca02548338143027e04f40a091ad06fe5afc69d51adaf86105c2ba823306f21aac1a25067a5a652fc9755055807e09ac255937f20ce47548d693370962371c82a51ad895609c425884cb235a371c7f751d5a6ce09c482d50678956131c8ea84af0992419c6e38f9ea3ab12ac13897ef095e05bc0a191d4afdf132480657ed84d6569abf5c5650ac65fa629184e2a93352642b257e1946e158abdfc10b2a813d3e35f82711e9d5b8e2cb97be97a30f9420796e291b32364bf08bd0afcf0b5465b57e585a20b144b657e3840e0b0abf0c2c7058a26a25e8c97505a22f42befc03907e15f7607680e7088512861f2840f030a13e4250859cafb713a424556bb8b4a16ecb22495dad762572becc7630cc95f5e8b88271207d5f56067884eafa718bc007564b904a209c44e88ab2c9617426fdc5a5021637eabe8c7310e7e19926bdc3871af60a42be7c06507ca5014b278094a62b00dc98a80c2af9b441c35f910aaee318b4bb857cb8d521b4abe4c7612e0a1c52be3d10b098e438abe2c0eb05855f0e35484f8af83088429e857aa6af4d5c0ae56bf8d6a5afaaf4d5e92c715576aae92de90bf102423f885eaf7f0a5c91c559d8b7656726f0cde1267d5ef61568b44ab131114bdd95889c9700bc72545298be614a422257bbab0e4dbc2204d9b9b3620d222ac0af08aa1102aa6d5f12a995ee629184a6af6f094c16157b58a8e28023ddc17b0f7659fa92cd259257d5e261a882cd117d5d860d283a903b15cc65a9809313015c5616b898092c75c544b182d716e55c5616982d513595b9e156963495db072c56ccad915f22c1c5765641899a5902b6cc051020e595a9fac2e3224115ce2b993f4a95f29340d2880f101a11a43db812b017252bab06d3ef0601581e255816d265d57fe2c786188d431a7c3508898abeb0a2c1c755e5834a0e32af1c4e72c5e138aaeac18b0d6a479c1a28253070556ce0dc84990a5d566683890a9070e42e20fbcc77154d045601e97ba821f043c0fb8114ab230ee40bd87bcaadf29f4382d5b314e91a0634085ff0e09365e3a981a70a86365aa6dc0e329b5506635783830685147e2bd94190a3d55263928390a9fb13c421254f58ed60f4aa44c5a52ab1514e3b493468fe70e9c3f945b38ed216caa1ac2d5048e038431188e70f36044a5b3cba316e62b0c16683a116920a4c5b353cb86e61aac3694e778b22165c17f970c9ce739cc61e836d16a139ce1b08365170139bebc496cf2db123de47b802a9cd339a4b6d8a809cd30d7c1b58a3085db04ec1764e658bd61112730ca6318b60d2c61240c1a86a030272ece5d16d22f241648cb69cbb581c9e58b7e9c9b5bbc27c8217028652fa71dc5a90b4a16ac8ee4e258a1e29fa6fdd5d5018914062808a7719d614246794de18f9a48326e1d4692c8e59326d3c35f075a1a1418d4d718782060cb4f8d5d8d560d025ddd40503d52ed65ad865e8fa31f443478e251bf635c4a298bb51ce60efc3a3873707820f0c737865f0c922f145dd82e317611f466fd837b1b4e35c46f08bb51ce637eca2996350fae1e2c05c837b0fa23574ab180512a911f466b88de1176a39cc6fd94532c6a1f44911837b2b3239743f28e6f0c92399416d4da784e239ba6c1c0350396031a6b8cbb51ce60a8c6c18e4d1b4e35c47124da7877e0f046e195731cd239dc2f88da69ae339341e183bf2a7a39845da8e730bbe0f7c73b830b0cda35c25dace4d1bf6082410783c3054a0a9c6f094531b062ed471295731cee369c0f5831503962b125dacd8306f60efc1e083c3070e5ebc5da87d10642488c71d94ef06f60a1c6ae95d71cdd3996085841d1cc9514e1bd82ad1bc15116016803d02dd5056112822912694f1e2f0860683a3074479c81cf1ead4ed65858cf50a9233ba9cac3ed269655ba98ad43507dd4b9611c809d0edd49fe1a589669d3f564c0af4e4b820e2afa722c2a70cbd385ea1b88d29bdf13aca7b4dcfa48e233a25fc135097e1236335848c9b6b16b46e04d99808e0362476c1b9029d1fce1a682e30dbe1a1447687f3063134e63b5865e91db) (ReplayFast.packedGroup 6 0x169420e866109161b1c2bc82870e5a592cb2183ed10423d1c25597d51f251cb62d285bb0ba2228c4158e2507d915e621d847b05b619242d2841d0cc2122c2bc85bb0ba2228c41583ed0a1e283a2bcc48b0d7e1b1c32485a506f6410499b8f9f2c962082290c43b083a15e429086bf20c514862bc843b08f6192416d85a5083a198424585bb0ba238942904579887611ec324848b05b616942eb85210956226c90e924d07ca019401f802b083a1324260857901521cb42278fa729fe427a396cf9929fe41722bcc6490b4a175c451882b0af2590c7a445798b7600fca17803702de3cfa290c8a3105610ec16d851f8b4a0fb223dc3e500ca00fc015843b05b61694245841d08f641842dd85790ba6226c451924d1056147c29045798d7e473a290c5a52c863e1228fcc49015246fcaf990a288f710ec16d85a50916193423d85210bae228c41596430a3e3d32290c6bf20dd147e1f68821095e13047ce9065194641a223dc43b0c9a0f94032803f00560b6c2d2848b0b761744451882b2c8611ec05483ed24aa0fc425582ad007205bc7d5447b8b4a16ec2e888a3105600fc1f68821095605bc7a042db88761074330848b08360b6c8d4864d0a3e425c23d8f7f02162dfc04989b88a3f106c16d9059055a10ec20e91a90c9a1984245806507ca00fc015851f1efe042c4198b45012625d228fc3e500ca00fc015841b20b216ec20e8661189259b48d18b45050e456c36385d52cd2226a23dc06507ca00ec6dd444f855a1784b09800b051d0b6e21d848b0c9216843e785bb0ba2227c455889b249a1074330841b00ca0ff41f2803f0056025c41982db189202a4924847b2afa113c28f447ba34257cc84942db8c9216842dd85d1113e22ac44d924d05b63df4b739093016a48d48d042db812e19242d085bb0ba2227c455957d05b602d40568f7b0a4254ca16dc6490b4216ec2e8889f115655f445287eb1146215c3cb889b243a0b6cab8444f855a0a3a16dc1f90bba176c2f08f511bbe042c2bf8477018611ec16d82df018a113c0008579075e2134424824f103e1cb419288748f9f168420e841b00ca0f94829803f00561f3c2eb889f115655f482880b52026213e2f095708f9f1afc82d451f807601941f28c49005602a4848443b8916107420d843b0a3e213c49287cf003223140548661155a415c4fe9094955b02a400c84ab099205bc7cd8fa913fb0ab45f048c5918a192c8db84af099213048e98ffd1946475a492c06507ca53223e7c01913fa28a433085210f9e0a1c462810b124a25b2462c4ab234e13244624a299f16192c7c149fd8cc229fc2868d08909f01941f2803f005602b405282a88f9f1f3c5bf451f87ca147c01f933c8a3f0af403283e5007e0a54015443b80ca0f9401f802b1066107421d83e500ca00fc01586610916147c05680a90a421f3c1438f0f124a25b450d82d70332213c5e449259e1e00fc16782cd125e26840cc884f9ffa4ba40b447cf96760b3c4ab4521812604ac1198e5c8a3f148420e843b07ca019401f802b0cc2122c20d963d0f9e024ca5f89fd27624bacb84963b025602dc5568219046610ac59c8b430eba14442838b47167e10243548b3d28aa04042358b49168215240d386dd0a3d1f3e01f8095012e19841438f0f109e2494aad97b12eea28a423891cb234e42842fe85ff051e1f3c1f6484f83323ff496980cf0551148621d83e500ca00fc015848b0a4220cc42748c582de3ff2427cbd9059e26c2419d33d052a0af2290c41d07ca019401f802b01f6024ca5f8a0925d62ae44278ffd02a65cc221dc41d0cc2122c5bf841b083a122c1f28065007e00ac29088330cc20a1c21d80a9019e59b436a8c3b162629fc5f081531f360ab47d4443b87ca00ac04b843b22b2458c7b7810b258a00dca1b443b8cc2231421d8a3d164a30f481e85092c9a312a592c3e5135259dca258d5088771984462823f07ca00ac59289a908765934b3b944b179b49fcaad443ba5a210ec3699205139a2f34283955a88770f9439f85c32eee105c14e843b0bf12c9681e964d1a7526a63b483d2918b24dc4c2834b06ca0d744c889dd13521aac5924833812e19848db91cb10660a1c8b888c51f16042c98a48c5a0d602a4067966d0daa466c852900b055a0c3c5d84833a0d6257c0858f8b015259b4bde90a48a43024c20e866116fe122e20d9055083a5fb4330826b26fe167c290848b04f609c41bd88c520c2418c81d8649266e1afc7cc803907e62094413889d115620ca462c48b04e20dec13d852104d64dfc2cf841b20aa1074bf686610c9a231481f906f266e1afc7ce803907e620a441288b3113a17342c28693062a4132462c48b0c9a09c41bd827b0a4209ac9bf859f0836415420e97ed0cc20fb44128827113a22aca8592310afe160c2e68c5105463d3c46280371bf61bfc98c93372081314635f9016918b09c435f904e89171484135937f0b3e106c82a97ed083a122c836906b20be192c1f68827115615fc37f904a891710742458e9504da458c135937f239a5fb48e585210b1e167c2c5841b20aa00fc032809510a23fec01c83f31052209c45988ab23161bfc4218315269a470c34a86b90b0e19b41c197a52276500495a82c9029a0bfc9ea8bb290a30f94462448b84da1484135937f0b3e106c82a803f083a01941f2848b18a2)) (q (ReplayFast.packedGroup 6 0x5bba07bc0f70efd3d368f7934687b30dcc3558341040a0f625dac58b0b262ed256cc3af15b136f656c8af91b793d264db82d119693d1e2a58b109e8330846158c57074649c2524ca490ac924161d489049e7f08cc1ec4477aefe11da787d7e517920b1c4d04e958ce6129a6ddcdbb12ad2ace0dd972e95632acc56187f315613896110853d265937ee2a482212725111e05984468def149437b4ddf969e2d5c1668b368bcf179c2f487489b772da41658b3a9aa315145c14d43ae5a5b7a69ecb4f12a60b2c59b4d35ab46158a66cc511140d334ebf183d699a3162caa84cc5881e329635a96ec829f569c0a74b53994a2d4c4dc82d116fd32965a982d305ae255a4e2cca51389281650282d505a624b24e2cc2b138a2612652cca512fa0b545a74ca585a60b5c4a94923ad6a248a4efc9df05a2336a4d1c2d31345327e970859d0bda1f1a5c7c50b171d322e4dd89b10a1626da507d6b713ee056451e4937926e283a639ccd714e6141c6684c5d8e5e19f2628d405045e085c09580cb2421304e38784e6977b1c442734b9d8d5653025c9c5e70bda4e0a5c8ca0d173a143c5c44b8f941214445c64b8b8a222c125b5c51119112d9e2318de096834854b998b4096a72684bf38b6896935afc5a2c14d0f992d0e10387330f8d2d0630282be906720cc5a08351069630aa54bc50d1a6929c60559390926f24dc1688a6e940b248c50282d7141d28a624a8925830a5f0a1f2c4712d250b6e3b493ca829f0b6c0a7841d0da21984acb42db85b6024c0a7841d1e1e1b445148c3d11a20f941b0835d16e10f9653882d314210b6e01f814f083a2d0c7878a97124a019414182db07ca1b4451f485794e60e9c52843e59e1e009433083e52c9a215c9dc81410b863ff420b8199242a556a5a1c925083a19845a18a9705060b6c1f28d3b081e2d1439f86ad16920afc11f93d896932d0c54b841d0cc22fe25a2c18509f212545a283e5047e5b8c2504b45a3ca556c2878a469687053c3684b41947a0d245374b3f939a2cf6aad8aed8a0e25c254bc9250506053c20e8661152e2bb459e87690da61aa4684850719f52cf620e814f124a0a0c54b86611a762494141814f083a0b6c54b8661030a34b424a84f916731cc41e94b0798a6350c6398d450fe63292576c66114fd2a5e4d48f0f07a20f4c10282070e621ccc1a182c3145230f44bc82cf144e2a261a58bbc924b00fc4924a299e1e1b1ca5286c30c9647324e2c2d116ad26aeb6889c505aa0b4c4d549c593ba0b4466c414f80ca00fc143814f012911ee4e2847b171515862b08fd9098e3fa22b0c4c9099645fa245d2150c0911ee1688cc486730b5416b8b6a829f122c143841d1512483419c8561029e4e0c3999658829f2a241438cd3083a122c07585c72cde2a5c095822f2c7648342b0831f06724a6401f866100ca0f944b5944b029e4cfc6f08143092a127c1c194550ac628a4b408cf10a1a29fa0a7c03f09160194544828719a60f94a259299083a171cb378a972c7625ac14580eb025608bc10c920d0ac211ec18f8339083610240a78143068e19841c194550d9628a43a5859916722bb451e8aa914ba29bca3c96c095db2bb46298d4502a62c1c7f386fd1fd12bb62838c4b1a7a054c2a48b06829f0a2c1438661029e05441c1816d28aa137429b8aed164b16645928b39965627dc593c507164d2c965838d3d1a8a141c5544b07a89a327c652850714b92bb61698aad157330945838ad90762322a54bc0650b8e4ab407583c3007e0f9408e972d042e00ac0a58de105464dba2b0d2bd256a0a8c399938288f70a1c544920d0672122c01f841d0cc201941f28383272e5154365873328964e0c9ce856115722ab454b847a95732d9c56c83af16c52ab68f5976e952f0a1c20e866117222e6a514cffd152e28a457691eb23152a5e3268649239e20c489e45618cc21f340a18495093e1584b488ffd2daa281a544c48b01d60a1c161873f0e661b2c95a838289170a1c245937e93fb1254271487397262e3a245c287007e0194245809490a32d1c16789608917162c143964705b60094245803f083a198420d806507ca27f47fb8379070621cc1e092110d562ad44288b43068a053428684e317162d4c0a98ffc94972df4b658a0693fb08cc1de80650b164ab4143964705b6009401f83e513fa4ad4398876928360dfc1548345022e5a7a4fec28726fe16342c582db004a107403282a313fa5c24b1d92b5257a08cc09580ed0e621cbc20b976b2e7121ce245841d0cc20b6c439828726fe16342c580250036019452582a1272e0252525c41d0cc2122c0328a4b0e621ccc15f895127820de4b4784169497019420e89fd27820e0c1bc84170d6a1b2a4fec2db00362496032809490e701941f2801b280a0a1c9bf858b124a4d1c43982a301aa0e6c4a8873b057d21ce1df806507ca006ca0282a92f9e0a4c0a1813d028221cc4a8492580361cbc8f7948d02820a8cbe748c58eca539a42bc02500364eba424d15709624572419cc1314960d7462e47cf9fe6130c7f645798992131c8074521a5fa26e223dc093141d10ee1f685bb2b3d0b6e23d82db0a4210ec324841d0cc2122c2bc8b7f0b4a192424585d7114620ac1f680931a12143427f8937152e11b42048a888e5b170c35484168af311ec16d843b0c920f94032803f0056) (q (ReplayFast.packedGroup 6 0x4cb436754dd8e6a077433354d38022001406154c98b461a4cad785d2a97f0ebc93854af99d226ec2368d0a90831afc4204e25834e3892a56c197269316ac9a4548b8f1a327aa42c66b2a6d51fe3248de4a8f357c4a1b546f8c921662a30c65f132524d6aad8157148d24ce49a89330a0a24e2a2cc01728b151363248d3aa6930c349a44eb380f60312410c19900723acc410544b89d650dca8f94e8a6af00f40b44abb8a762aea1f7c03926ad058601c81611e5e0fbaa1bc4eb24b512362198011091950ae34a85872561509670e80391d652fce5f98d149cd3089453e46db9cd232e436d8a62936b26f429d89b4a83714ec5ee4b7b996614ec65d453f970614ec5bd45398a723404686853f19dd505643d8550a5434a8453c850d19d514e6a0a85450a72341aa0accf50a7633b2a06c2852f89502ea048d0d1a02150c5885409a7fe2c5c29d8b0ea80b2a0c29d8a7aa7ff14f42a48d068cab195461f4c11a7fe151c60853ff961e14e45854ac7859a2b1a353c6a70d4a1cfc98a94d6a67b5cd499e53d9a5124de295cc01925712fce236846f1a512e4611381530a9251fca3d4b8f971e287c2888bf2971f142c2868a2694232e445c78b8d0a1a28429eac3bd0ed619ca6bdc66d0b4e1bfc2f08695118249340978d7aa79713649a153aba756061427b53c190522094459889d24791956b8c8c388bff206c45c874f0c4611c4bd4947d0bfe19529dfd21d113a528418f951aa7735d143979624a76708ac08853b18aae1112915c49109ed1aee6e89253245517fe2ff82cf0c4608ac070875b0ad20eec40e881511121e7c947857b0226044495f82b70df600bc13b809d0b76224c35d93be89471bb4251962080d301b403440f581ea00aa068c0d12c9d4ebe06b80cf242505ce24881010aaa05ca987c47104564c3a9d5c4f528d21ab417e4403aaae100a9d0c6e90e292e2e4f68b8b16014e5e2a58d0c894b135c25248378096050c26c816e8baf20dc5f845d58c9a0434041878d114a15f62eb857d0ba9327e01895148b7f16fcb78401d803a327a628c01d18a1297e00e8a5e976b00745da5379803a51829b3c01d2dc5045600e8114989300746244567803a159a378c01d0de110f600e843c837b00740de4bbb803a2eea99ec01d27414cee00e96d6a66f0074bbd5333803a5012996c01d2eed4c6600e93b8a62b00749d952fd803a502a043c01d010d4bae00e9408a5c30074b7b52d9803a5d5a96bc01d2c094abe00e961ea55b0074a1552a3803a512a94cc01d297d4a4600e948aa5130074970527f803a509292ac01d2761182e00e860a96b700745ad5239803a48e238ec01d0e39494600e92aea49300749445211803a4842909c01d242500ae00e802a8b3b00742ce5241874e51b2848c819102a1ffc4039090a42f1814bdd946f2f0d47bead58c3ca3af58ec05b51d58d16151438451d3806e0fba8e5c6a92b4142563a99094a0c70da4831495189862542011c62300452b661e28ad89b2f0ebc6cb47198dd21c628dfc62f2f6d46b62d59640a35708b4a0a4dad84525c6a0dcc2832f4502160dc808483f307e46d64e0383f2380a733c1f91ccd358e0fc8d629d2f07e474b4e9383f23a4a720c1f91c813a660fc8e989d0f07e47434e8f83f23a3a8d4c01d267927ce3ab89f2a34308849964729874a1ca216ec27105b91f6e16487da83b708940ed51938d5e5d1a386c7510e19461e2b696aca2d31abc920516581ea5d228b1c35129b9456e9b79164a2af03b470848039006529a827c75b209d44f69c09291056d44ee2fe87c29ca307e472850a786ee26a2852c23127fd428e399940ca14317ec45f509781c64e12502c3690b96281284ac3a32d71424e19f833d1a671cc46995091aa920cb27bec39504063df41cb508f8eb24e12831c2d30b96418a836d0390da241a63558378a0cf05540ab8adca0cb287468540078cda001c3495063845a11ac3108a04a0c302ac9d2505f80a616f41378de49b7f160c6df50538072414a82dcc4308e2260282cc6a70b91415601c813520a756f41f949a3875a2c5a4a8c4c7096246aa256c4c3098212b48d741d183a24cea46cc8d912a1256629a852f0dd215923bcc2eb0ef111ee23d83ad07562c8a23dcc47075e2b7a19cc47b0672268c4ac5051ac1e0f22502c75d26f124de5028936a09f08ac23892d8a07f0ddcbd8503b8ece4d5281cc7670d951e6e43f879b11cd40c639d87169f4f00cc7d350178e721c5a3b9c7730101404e928941698eb216c4608c74923b1d94b314917845e0354988491585160b84b6648f786d65a5a424c3a926651dfe42484c7095e45aa09dc671027500a628c8562804f1d4c9c240238eba0b3432a401da02624540148023004e007447b877f122e144448e50138052008c013801d122e141c47b500b80f650d27fec6230ca5075e10f81a703ad3feea4294bc9fdb1b4461e413b82761fbe1c382ef0fde4b0a7d5c1b3072936f63b492b495b32b646de417f82fe11c493e4fa98b52180c91088d29f4f4a8c0404bf18b7a2fc27cec7390e293e661d494ae9f274ba49a3876906fd3e2e3aa80e308de188416a85cb25ad3e2611586529f07485c95b4f7f846252b21eac23107a93df639783d69ef71dac9aa4f77a7ae5a4c9d54f518eca5c0c97d4f339f123ccc08391189e9f0ea4a69477f8d52) (ReplayFast.packedGroup 6 0x435c8c18f172092417c846531fa63e5cbc9988be696c72b645b14611a76a15142a38b168c1732fc99445738c221d8c30592490ae55b6e1b596daae335c643a44bb58ece2ed2996d32d28a902ce0598440b02b55241325813843e0f3ac08c3fd0c4d603e205856686b70d6c1b48c3ca78b4f141e6418b8782062a6eac37b1ba93a86b5f96471d4160362d19568b01707c40f9803d266541a610580b72421030601b80c123a52dce1e092110056085c0a4834486ab2dcc1aa8c60982341a43654b95972a284c2838b9e8a8330446808cef0a822c42a47d48f2f361672ae7c5a52b9e0fb2bf1c1852fc560262ce8ccb8d62332ac03c7cd2a254f3665e97e109ce4ed49e65805940e14445be58038b4209dc2dd8082b00300b40a384e2ab17562c67957ff8b22105aab4c2772ad14c8ea3495129933139c65e93b5193229da176d32305d95ff6208802aa08b014c0289044a7434e842b257fba1b23bc413b901c906343744188fb2a62758bc98957f9af3609a2ab3ca8314a61fcc5224083aace020abfbc5a50b4243aabfac1652fe74a64a6857f181261202b30d66121795fbe61e97ed946255462888c389933326477d552baaa254aabf3c199033a3b22bdbd6e70681195e32b8608ac7f5edc6295617adce0d12a12c4d328492a26118963e869b585c1a6836515110d361a68a26afcb17e42ce57e3892a13daa6cd62d094253624e7c9cf0ac5288e5118bf718011d363ab874d1a891bce1ce86ef0de55f6e2629008afaf02ac23357cf971e2fbc511850f18015c6e33984e2968b2d148f34a69877e1d24534971aaf7b1ce4bde4a17a65a1b2a1a6c34d142d5ef62fc96e6af6f2a840a98b2aaf47484c10b568b8dea5a2abcfc5c90b3952a60a994a8af0f298c2888cb8abe35e1caf857978412085409256a1ad424cfa6a0d4091a814fbeaa4826083835dfc9f781c0af1b08bc0f6578786760cd4144577f8242046410b577badce1d22b47c01f2d1d5dde5038ab702a62d42bbad2a119dd5dbebf0802aaed71ad44394b5593fe59ec5aa575785720d12ba4cab7101e2d925b0c35116c15d1e0a78420a757375413351dba4ca4eaa8d9d1b323b55cc62678be6ae5f2f9c269931eae5b17a4b8dc6ef0b395a3e00b968eae3315cc358859cae2f152456e529f89fe3302665c40f0b91330e2368cac9983330494f8cc289ff13fc286850319955ade53188d791ae32e24e3c9bb125e26848b1898a932f5adc61e498d939226044e3898d0fe6265aa53cc3d1482529c60b5703884a10a423e933e925b089c49656f7a6de533a379c6f30b395bc62048424937f26fc23589c2addf041c04156ed828e4be2aa8d55106b2316a596cb350a8a2cb2262c4c9099613148da56e78d661abc2ce4933aa3a24cab71c1bd0a6517ce2f98748ad6f144462151b389a613448d94f6f9ede1afc7b84a0fad6e283c53b56df84fa5912b5cd6b90d8e1b0c8ce56d78e6e1d1c32f56d59c765562b68c3d107a6081c9f356b9a2a61afc8a756b5850e10a2a64d6512c9d3dceb5a8f72a3031afca6443df87ba0f7c8c054d7acee535ab5ac10b020e3c5256acad51e115ab6122837b25e20cec2f3859c92b325642af569f8ec21c52b4ac26726665a469088216ad1f008499d566f8ebe076ab19c20d040e07baa45c1e703c2085a2a8c7010aa1414e26481972c66414c416800d2915416e82d8c44acdb4dbc241447788ee58e2b34c5bb2089598e0a095f0acb316e4b22557195321afcab8882485ef0bdc2ce4b87a65a2e1a669c76519a5592e2338482a7831afc26393c1153159162d29644ab3f1694acf9642ac8308cc095556980a216ecab4563da8c60e6ab0fcdd504d1251e0a0802a92631bf438190dc924324c44a3892702b224824a3c15502ae24fa498c9311302054c4a35617987a5c5c50a44fda42613f2b08c1bd0a61583e1048215025535e605b802a8a5b1bc42964c778b220a820fbcc771af207dab06c2c705a22ea241fc237107d581690984f6abe721ac28950f187ba0f8487855f1a5e20bf2448c6f10a6520fe2ef83df0b4e19ac92292348b1349ec9c692a4891b169c2ef83df0a3619ac4488589107e21842464e9f806a3a7cac255bd837656ae0db802aaae322742be555186a20dac6354c4198824f5a9fac34b27e94f4614f81bb27a155260358067042d54fe0a6867b25fd48662d192189e5f52e40c184a89177134c45d8f2f2c613fae01e866697cf2f9ca9f9003099a3faaa9fc4b5096e3fca5f3cbe7201154ce0588216aa3f087c1ae9694aa37110c22085f30a61545610b93330ccd4f561bb94f483171ad40c5968f169200ac94c81bb042d1cd639a93d480d31cd403454238e6a508a2dfc7350b7d53fe39a97969a871cd46a145e78e6a179a74ac7351d29314639a8c509c9b1cd472654e98e6a5832a22c735288935c639a8d70a91f1cd4bc653f18e6a58429f7c7352e5919ce39a8672a3d31cd48f453078e6a5e7a0b8c73502e14c0639a9616a5e31cd49f7527f8e6a523a0a3c735028d49ae39a927ea4a31cd49f84f798e6a4bc26eac73526012e2639a93068e3b1cd438e4b878e6a4942534c73524d5199e39a8666805b1cd401647498e6a1d2210bc735042d282e10f83a11baa4cd227fca6d09fe29a2504ca0914162e242838b86941714347bc4a099412282c27f8a0ca9cf)))) (q (q (ReplayFast.packedGroup 6 0x5c24047963b0842019435583c103161794ad3937f0b1a5154bee812b18a2086472981512b520a7c0b683450f9a13740dc82a912d614dc1458b2523d62c0456c92849ca732f4bf584e714ee2c2c9da8c3302a63efa57ccb0115f24a12615d2e90ac511b694989b908da339a5edcc31187611ac61c4bb1845e4d42550cc2b058a2ec231dc3470da1118e5ed850717bd062e96097470842118c0c58a9700ca18ec01f937f0b161b44b2d86cb22ae5f143b4970f06f22d24bb2985923ad18ee39f91570e59118e210806303162a5cb84960f241a591c2e3808f063e1aac07584632e1e13e4628829f2d321b44b2d945506624f34951429f82864d5a0c5d2c12e8e2a5cb1d960f0bca00fcad392c1053e18ec55082331ef208cca89818b06fe2342550c38315412a1e0a08a86853f10840318a97241a591c2e3808f257a118c72983831bc22d14aea802b23ae0a7c93d463ba57a118c1c18d1d2182431c31d90650b96565a5abd73316ae254c1678b36ae675ccc16382d517615cce4c282c912c958564e784e2952f00fc9608a969a3f347c5be4a2b86c229da1abc3571455523e4978a7f08e229f28ecc55b09b9423e61d897f08e230e2391c723291d3d6e7a28f5b1ea6512c7af44cfacfa585426791d8a0031074b254f519a5a299c1698a10949f0f04bbd434f86ce0d3c5274f4d8ec2539a5c7c73f30b92d065a0984a92e7284469682d505922e3c4b94eb9892e3d447a68562998306f429980b72edd2c0e30b932c956b2c0cc2482d315692d86b9985290e9129665b083548c8b053c95c8937135652ac52c44ff89fe3302202c46921923d5485d90c7217a00dc2d483f10b72208c4129257113a233c20284e91266038c3228509211e298a322c5cd0c8a32e2550cc051a3a343c86490c10c8e431a54bceb9012913fe25584ff14120b4c281c50320022a82281c503152d33066928cc105a62822c31c9b719ca11bc68440b1836602c2322c645212d612eac384972a792c0ec258b02b0c3526494c525da48e1d0225ed0bb1f6212f48614f2ba4ba3caac2fc0f709052f2e67789b108e233c257fcaff17954d767aa90cb21764d74854585da5724c1499d88d8b0b734241698cb4b0b30a640154aff898e130c8734af195e22c8c1d18afeab2b08240f554e38b7650ba595d4e321a525de59590d890a325dc4284c05ab2a431c35f90ca92df0b2416a896e96573d8c7e081cb21d242cc88e88bb1f812c6e58d894b08da2caa4bbcc0505920b544bb4c05980a0b1c4ee585785aa34ea428c8511741615694482c29eb33d6401a8fb4b0a72dfc4ab847116f9614616382d517c1538e7ae8fbb0396538ac27cb13161211ac588584d8f6a4a8ac25cab5058a2b42c24cab505922b228d8d1b909a246c2a71d0e3215e442c45d8fba8583539403194e301d60b02a8ed6e72631296652c951d05aa21cac23cb131a220ebc65b4831906242aaaffc5972bfd4c1600d9304b08b5dd49508cf90a0629f2978c33125e260d22f2c5e50ece5cbc2f292298ece18343098a169ba31fb49148dd0b07f30d461c8507146117962f284811e1e4ae401f8095004260fca66803f09023c3c95c841d308752aca8958418b1a4dfac1fc6592a2658b6665962d26291abe98c86af0d664c54a6645e58902317a201c5e5080560f610281ea9af70c2c6bd45d584fa17522ffc2d70bfd415625e9054a3ab1d448ea5789844a5e2245dc03911754d9e2c69366a3db01248f653d18bd65f723a6c7550e994dee07793d08ddb11bc9bd40858dda0212c1dc52309aa163422280250b1e129ac1cc091011600aa6eac2451ba927ce28889f2a72b16ac9ca4e178066385abd9c5e11f511eee1dc87baaf13188cbc456c985ae5b223bcc47d0ef11e6e165879a998b3314a3446818eaa1a024fcc27f2f651f1613b87c493e327e423689f119d160de991837eb06b184c98a8b5b0b913c3ead386609b773c3c6dd583381f2085a17bc1b705ed5f6e26097da8f9f33bc66f846d1361131626287ceb063568c95257db898e5f6a55ccad915712fde439893305a20b1c5fb574989c6139c2ab84a8a2ab45547e984d322cd515eba48b7ca4bb4974a2b54a9843652a2c15d67116e52c06c158b01075a0ebc570582f9976152457d582da4220d02bb1c5350a6613542b24bf794322fdc5e951d780564a648eb5731aec62c128f6d5cb0b1e090a8d7c04923d912e625c9731235d2c0661483b1160160ae5978cd707563152c14ccc907622bfac13cf1721ae09f48ca58258aca158c29384e2afe314d42528890a52f14d426a8890a40f0d7c903448189024a5aab3d5671501120615397f10901608e14c839cb0431854a6b581f8d4e568217bc2f707355a364398a11295613e4208968cb03b052410b5749ae922e0ab04d58527f248d2a2bca63069e2912798c1b72efd120624082a7252d37968a790b904fa3c22240c4812b4e4a5a6e2c0510b763792539cdc51e610d561aa8a7296c32d845094e079c0e515c61483a51909515eb0483ab183d381e580960915e52f0e10f8bc295d72cbc57587f315e52a9655289f497871d4c7034aa5954a28eca2b8a8c975f300c5dc8c01175e1fcc5e1581b8ac6135c378867c85ef0a6c17b8398b033484c27c57e596b65f92c0bc22714c55cbeb2d865ea6632c546899693192902c605882a0a0bf) (q (ReplayFast.packedGroup 6 0x15c0c588d11ea1137e0c58057029e233a252ce73140d0b663f382d8835f1294506418b831606bc36844a58a4e278a0d7c1af0256016c0918df703150db65508dde835f016c04780890bca015c095811b02460de40c586ab28aa06bc72e965b254506be1e08025028e06bc26f435786da0d5a0c5c0c100b6023c044818b26fe162c27184e72606544c02b814f0bca5f8c248802b080a129472e4405852a4d6a0c5c057029e4c8a060c057029e60da02dc4050da2016c2028057029e179406088eb2f624ba40c58979207a0b54508418b91d625cc5088d2d2822062c16a8fd71fa2131c4c648eb926e26ac287833880b71014368805a8a4f27fc50196931425016e20280570bca149c02d84e709c61244bd88c2a8a4f015c2f2805b00ae179495c814f007e617439f94aa880b23ac2938405260a015c2f2803f26fe02542c7965b2d1e4be44b745038a063492475c4052572015c0a786a9007e52aa418cc53147a141c62545278256138c20284e72cb653bc98292b900ae053c2f288310ed25d14b8d84a9164a120c2938467040e00fca11483182564c1495c8057029e179446c837928d22c94c2f440580ae053c1bf94690bca016a060d46900b724ccc2b887280af016c3688057004a0064202816f09564d5c0e1805b257203ec095841f012e4ba468e8f55018242ea2a8c6d12a25101602d812b083a107c20288eb197a1b442a891db106123ae202805b02561074a3488318da21402252c91d1855101602d8057257204ac20f80e708d2129441884ab00b6015c095841d083e00949db82fd180a1b442028e73150120c609580572572107c20e846901ce016ca3484a5804a301436884e309ce30f49bf858f2e9212a42aa8523156607169988d0a80b7015c95c80e70256048c00f841d00b6394c012801902de53bc9ab9333042e0cdc1999469095603ec20f809726fe163c0e181c5094a602a0e2cf5b0182437c80f90ad2896439202dc1c5077a015c95c812b0246107c0128cbd10620dfc3b486cb0d4a1aa4b8988eb0952016a418c12b00ae071495c841d1e7e4c8a0e2c38306f204ac02b841d28d24ae4091841f004a32f49bf858f038a5dd4355945528d20f0418f80e7004a138c27384a92fd623ac5598333307e25dc57c8830838b32f4ba4977480af071401e812b00ae048c08d80891be63edc79583bd1b9d3ede09580570236048c0e280891be6394c01e8df51b9d394e1bf83791bef1da41eb4df380ae04ac04481c5007a048c08d83c11b9f00b401541c58256107c0e24a2bac5e165cbdc41c594560714095841d197a596cb4c86d11b9e0de41de87690e921aa4bba4dcf997a51a4bba4405880a4d725c6cfc1223a0c348594b2589c6139caf185232b8906be1e092110ae2085c0d78562952f28a461a4a2b838a04ac02b811b0246023c04484e30da253bc0a3802a838b04ac20f81c4919f51a428041c5825610740e28cbd0a0251a48ed8550838b04ac20f81c506fe04ac02b81230236023c04484e3180a499461e84051a3a00ac1de81468f7f149c25441c5878204ac02b81230236138c0a3808f011200aa02bc12b260a107c02b83bd038a00f499295d926ae0254118806100be49ac93f81df25d20f5c398876906fe0d1493d84dc8aa30dfc6028c3d171a28ac202cfb121960c3485441c580ae04ac20f8cbd080a29dc0e2930508d217940398b77136233c46318223286a2f6401f8c5f26765b44b2d837e880b071402b812b083a107c2f2803f26fe02542c6805f2bc61014b2d964a880b138c273837f2f624ba410ed75f2a250716095841d28d2015c16d9512837f163c9bf4057837e00f404a805f00c2013cad380572bb24c149ab81c309564c94095841d083e1794241844926fe1b442cf858d06f2596cb4c8467260e11148fc8519038a087487490f5205649741f6421d843a0fb486f90e721d6233c381941510690876411882924ae21ec46790f90aa243ca0e2d0dd219a436486b8f57219e373c8d641bfab4e015c36895a700ae0de4355812b083a51a41a3841f260a11a42f2803f26fe02542c6858f2cb65a6465e805f2ce25a3c241846705fe071422281bf25f214c429b929f1a4a280415489c317de0a2ca1d41c5abc6138c2cb84370951016e271977480af04ac20e841f08d201cc1c18d1d1bee37cc85d8f55217a43242029079006e002c027805700b620b404a8799007a3ec406380c3043a07143df412ba5825d1c095418b92420b54507412b831604ac88390e3221216a47ae910b2f8e1afc592418b952e062cb2080e71ca63eda550caa105a60b245d4418bae8e062c751c3470da234720c5c12b21c63d740c590c107061ae4ad3937f220e4424bfb858f22162c9426984cd09763eec8828ea322052c96885803707e620a441388b31156434c95886ff0b0e1a32095d2c10255133eb3e84cf236104ae592812b0da22a5c94980ed2e124e24a895293ae8e04ac3688a970256062c68e90bb1eaa00dcad390c9256620b43cc90bb1eaa00dc07d86052a8241c28ebd0bb09923ec27dbd58d031525be907896e9eb35fa427345f3af2214022f7c5ef0be525be504896f1a49394e076964088db11b4c314c518812544a095c12b164b062c54b964130825f72095d2c12e8e4b040954b019f6e43e418a90ce92d73d6401c80371e7104ae1bc8383152e) (ReplayFast.packedGroup 6 0x172255dc16503ba01a40154a6989325882439c3f11b7e5912279c54915750d5e36884f310e60a241ab860d0c2631c4b7394f511b521ce279828908521094539865b0cb221cc508860d0c261854665964d262a1ab42499683094229a427184dd042653a4c0d8167048513ce14484f297fb562c5fe850d0a162a02615ccb50a22298a279c4f3084a5c0cb2391cb26aa1dac68e84f30852109423e9647241a18bc9a09703168a4a8c9aa87630ed64fcc8e5848114961094906964700925a8454284f11856299a295d2f50ba10d5e439852b06ad13cea668c712b42292a278c4e309e613c2638d5a114e654a4539876b2e820bba629c0d7019e4c62491c92312c1312e14d859c98872d445b28ab717065a4c5be4c2bab16322c16891d6982b05949514bf78c5e4de25f7c49309c52fb614e802a97cf13ecac094aa94b330f41aac50b0a1e28ea1a7c355069e29625e1d7e718292e3e6ea981485df39cc17792db14892e2620880708db34b5436c90c096cf2bc47e884cb22b92d8e323857c86875b9c1a14b25a7c61672278c4e309ce13c4524452bac9a182429588da960b13d469984f68d6f1d242df86b6960700cc03e4af98b4a16a48b84af1898e13247eb4ad99faa45648b99349224d2b3603d82231f151a5e41486bf2be51a4634b85810d212a861128b3294df370c8f7435790e62d546e18356944b14eca5b930f110207f4438934e942716ecaf44a0d88fe5bca03ac0750edd28263e6920d09ea13dc2e28eda84c3370c130964704c60624bcd414982920e6a501c52705fd2796a619265092d25be1d283b1195504765b1975112de172c08e45958b2a32ea4f1ca61194e26ae2838ca09347307c1d18c54931b0e7c1d68c96823b047464483a919b911ee23d9829184d1316bed84c4923b24745788cc9075231fa4bbcc85074e335a4b9c4eb0bad25be5b197510b96279249bc6f11d29247657883af0742326a475c9a108de32b2467c03d03ca077ca1147bf8f7e3422059c1bd01651efe2838cfb08d63382365c6230c422b32322ccaf19ea0eb4619415982b2055c4f74503837e309456e83af187d137e49789b70a0e26ca25ecc27183a311c6218adf15b21b7c2a48bc286b3183c58141bf837e32ec1d88afa837f0eac4d1411d93ca2c12032c20b3079018e28190c680c3139c3df84e280af015c0328061023a37dc03186d100c9018e03283790d56018402b8117023a0224031803b019a2dca04ac647222d018602b803b012a01840328769268e543a030c0650da2015c95c803b01b202540328061260a018c1519699291a0de435581bf068904be869910b215e41ec6bd910880c7019402b803b00c6025408e8df700ae00ec0318095023a045c92a806506b235c4097435986f2018c02b803b012a4954a72811d022e051c066811f066e15c4ac4835925821082202d6992fc10d665b3964685830a8c9c1412f85460b02032d2c100c904ae39f97bc80cb04ac1bf806511a204ba1abd2dd16b90bbe61e8357187a2d2c1ac89fe825f019402b811f2e8e347402b8065022e0474044812b06fe37d486390bb0b4a03547f58fb1007242e492a8131028e149c25e90c321520fcc3388309104604bc17782a32b310196095837f00ae00ec95c806525d20362032c06509be015c01d840530ba597c46c440580ae00ec03284df012a017c03180610c121914a6684048c8b019426f80570076025402f80630c124c1495c86592c5a2fda26fc05700760254031805f1e1e2364176c2a30579019668e805700760254095837f218e42e4a8790bb00ae00ec04a80632036019485e8df50386137c7d891d700724d64411882d24ae1ea4a1b90c324ca42a4184925e8257015c176814f2b7e0bb402b803b25724c1404a92110d960e0c09542ed87820c7c02b803b0c8a047c044811d022e03540668feb05da4ad492a92110e621ccc0a3857116e656248ab8de1084122ee83281c485db0e0c68e90c721763ec42d28039217249540a38527097a430c85483f306120bb2322c64500ae00ec04a92b924224c14365c6cb2a1d1f9e7d990dd061a42aa365c05f04624d1c93f87312ce206fe0df82fe8c8b015c01d809500c64ae490893050706506419e931905fe1ce4a878057054652322f2cacb05922c4a0c5cff7031628941628a6e8a4f0514c0e45038c8e432227fcccb2491137e01d81dd03c6508a202d67317ed04ae02b803b012a018c03092b906861abc5c741239f66433486e88bb2155030631585c880af015c060405b805a05ba02bc12b00ae1da416d805b0246394cb83405b80ae016c982934726ad03060958057077a016c202811b02463fac06092e8880b015c02d803d25724c14992809526ae018402f823125d24d1c93f837f0e6247b4c154057880a1b4426f808902561014091811b0bca015c02d803d29de0de4a8a83371cba596cbe2440580ae17947a884df0bca015c02d803d029e022427f95132fc600ac2028e5c89ff4dfc2c58057029e4c8c98144df8bca015c02d803d30ba1cfcb2d864480b704ac20f805a89734c7c5f384d10971062e1698c7080b713fc26f818b0256016c091811b00ae179436896992cb60de41de87690d962e2435286a92f8a5bb49078a090a060b2453b8bef0a0e2fb227fc4df0316016c02b814f0bca3cfca3484fe89bf137c1bf805b0bca))) (q (ReplayFast.packedGroup 6 0x4f409f977e95db0df40078a4e95272f7c1668d0894c32b1c2cc4a1faeb23512509d549066e60ca4d1c0492a5a296a4c0c049283d11ee23d8fcb062a44fa23dc30906163ffa201c47b1572301c25c43df87be100a490ca5f249219f2201d0dd21b23bc483990ab203a433c86885a3208a08e433685bb08051e0686c8ef1219a284c80e4689adce101225ec55b03e5115e3c094a0880b56a4969813d06890866134837504c9001e00384572ca2101445f94c901f62bf42d785fb068e0864b4c839b1572158425e85651b824ed486b91991e2e3dd48c2917917ea1a2404f8e16917f16bc024816d02de32740a18f1f0ab9101620284e3000e532427384570ac61244b2885af0c324f8c2f494991b8212acb33979701f62bf493d8ab9117e264c35c892104d608f414092991982013c4c089a31e3a4674a44917e9347268c8458f13208644ac0cb82ad061a28524d1c0390b5658c4aac88251dba298478c49819fd23f647f28ecd0b465562490c3790d5634b41a248bf92d643743f390d9219a2cc48554405800e59442d784570092048ebfa81690286137478f8562800f001c57e84570bf60d1c09184052d3224840e1948d130232f445f89a30fce3ecc86e90d91de2433459785a3032e415486a4921868e24845238561241e301c55c4921997a11ec7d98ef11242582c0cb9051151e2a4c54685ff143d1016003821987060df41408fd08247001c2d780492a5a05bc0a18123124a6112091c16f02820df4b5f8500800f001c57e85af08ae17ec1a384052bfe18642f4948d1302139c29b84e3038649ec0918977085210942348483140210245ea9749293a08647fe968493032734aad8429084a120c2048aec880b001c2148425090610344c040f5ac2e0df2003c40515fa115c003823d09c6139cc1280f4800f138c27384ab11b20e0c1bc86b9063e34d455c927b21b2433486e90ab0fce168c0034d2d8b5e090c00b84e32a7e0cdc668924e880b16bc22b80492a5a56a40b4813d028613746e08d2d080a0df2696c3450e725f8257ec5af08ae2bf451a938295fb115c69685af15fa3344aff801d20b7083410381ea95fb08d457e4d2d8b5e54b451a82be917f416c45f4a6794ce34b416697ce88b310a422c842495fb2bf421451d982ca059cbf951d7ac8e109207ac429084a03d424151d1a1ae472e8248f1722f24234690919494b70afc91c82bd0e7e1cec8d4814114b541a68d487c688af185c3078457265a0df2057c0af2b19115e5f5828106ea08f422b8fd19fa21402609c6f702de48440a0834488af183c30b96e72396115cb28966725de0d1493d84e3177b49ec8ec95e088af41a45de8c1308ae10a2834c4290782120c212845108b210348349515130208d28e5c60f0c2e5b9c15e821123522a1c1a24beb8c1e185c996838288af0f04b73845708492bf6988966c8d9718843118afd0d960ebc5f5459b8b365cc28e1c7312b81298644e921890af215c1cf83ad14c147061d3839f18e546d61cb8ab8929325248d8cb17074e2bba8d3d20d17a24cfa4c0c16702ca4ccc4c051a581e2119a44ac623112945c61d883a5192d03d6a4c898081e303c407a44578bce115c3a4516d984a2bec1d28c7aa2af141c53f512785e64caa818c7332061437ec18927aa02f1ccc2e4500b8e62405a4a2c46b12893fde111900a9fd72f4c27c4fd5ac6216aca4341e583ca077c10b4fd1ad7e3f2659787cc9f8f5d9460387cc8def0064a8146778e1e19dc37b4f25816e484a78fccd11af337047ad4bada34e470c25d91cc9303103422c84511af122fe4c08c27175a311411488be9a63142c61e44c189823f1a664d46b241219e4a464951a4220d1227fc73b09fd00860109516895b12b44a84c9b9a623c7c25b8f2493475af4664839f193525de4d18977075a0e7c65344c18982130c8bf4f738e623dca7dbc7cd0a0130a65168a41074628ba4d1c9a31851301ead18c071f6d25464a891b5095e47427e3d199098e45e27dbc397072a19dcb4d48bf8c4622fa7c6d1c1239212ec8d24f8b836a14ba7b9c7390e7e5c62597cb2f180d3086bc88482965f568c93d47db92fe30fc5a88c3b1756303c3a780e10fb52c6661f8add0752306a579c2fb102253fa4f1cb2f074e2bca4a4c3b1074a278a237cb1b129211bc58c4bd38e721cfc3a1971894332b8c62b83a918410d965d48bd306ca2862645c1e703c2350a301cc8b0c053d6e3788534928343244a090ba9aa32df46a88b768a5701442dd852a9ea31b0c3638f8c9e8f18447a38d0c9e7f10dcb734f0fa16e44048419113060604ea76dc107216d3b06abd91e29ce742e478481071ed5394e7298313060e3f22729cfe9060a44ca625d25118962c926f9d2490e2902b60348217015a00aa6f0cf73021604347604ddf9eae434c0848ef09b9f32e49038c249b8702b4a994b25a4a22c926dfc14127e136ee2408dba9ae318141544d338b7259a2692d69d22ea1c048b64ce18ea64f1266ad0dd21b61bf486b4cab814a5f5a650c49d26292d0605a8b40929f0ab43e249419dde5ecc8384643929e190c4a0483f8b7620fa645d22107e12a8e10890689477081c99b81ec894b28ec2528aa314d912961b2835d19a90d8e73984a514620d8c5404c89a91a568cb534c7f86160c547e34a3b987a30a41b58a3a95470d7c5514c718e72) (q (ReplayFast.packedGroup 6 0x3c7e27c951295d72bac57acaf51a190f7e20784f482073cc402581032af605a2081cf310b5a004cae393cb009657840b4813d027e4c4430c8f1f0bda040c96095f7050e268c1b883df084e4c7c204846d260624a479394090fb62b82981c46d18725024981531fa63e4c965708932a63f27cc4c7908e87bf012caf085ad0c3217b40818169279636d409e84690832120c27b844913e647e41ef53119e62004c9e585ad0c1e1d9491ccfeb2a2546065188c0f184a2eacbc48c3a9907162427048eb91d632da31ac7ff2cfd117e205863508bd06c60d880b69747083482d9766827726f465d82d71a21004e79885ad174618642f68a351b6a04ec2f380130bf60a9c1a381f3009a4b04afb82872bbe0dd49b384e124ca040c55c8c8315c246040e887e7127d4606aad8955139a11ec2839238990711a42418419234a1124ad983df190650244e64ba38276179c1acc7612d321c5a09dc2a71e6216b498886190bda17a4aff8a351b6a4c941ac85e70026013496095f7050e577c5b6837509562e8c82d948d1c220bec236813b21a52e8e98f97e117460bf48c053259e6216b498886190bda17a4aff8a351b6a0d642f38013054e013496095f706ea4d9c4aa931f20b6523470882fb264711b423d531fafc22e8c17e847aa6233cc42d685e70c1e4cb21acc2a71e62179c009965b2d320d646da907ba57a416c83d4ba3afc22e8c236530584ee3e4283dc04d1ebb5f848d24af7a15e441c7dd910b21a63d7483d838703961afc57b5181a15e441c812910b1dee19b42dd8277230138062cc86531c0d2e8e07892d71c212dce88587012209179e1c18f3105020df40268287174616b430c83c116e6109ca8987cd16925afc35a84110bce49ea5b9d2332a2501c69f18103040608340dd833500e22dca2f3c5e723e200aa5d1c5ad0c1e3314a8949df88da38024b1c96313be2e8a981cf2712fd4be6aef8f30a5eb3bec0848f60a4671064a3451e385ae2bea009c0132b59469620c91a5090543ee9198f629243095495140139e6216b497a86190bda17a4aff804b23c63cc42d692f50c3217b4081804b07f60a042ec95c7279636d451a892109560a9c0098ab923ea4af409dce1108da04ec88540139eae436486e901d21ae435486885bb0b46004a09dd0af21f6440c83d830b02754bd679885ad0c1e4cb49e592ddb00e0df295ec4192c9547ce9518268a3c75784a4695ca92433cc42d689210c32012c1fd828126ce4f2cae391f329da478c6918b3ea3c7012c8f18b3f2f8628a48ff92d2a3e7556c1be91e50f9a5e3a490cf31009616b41fd860f265a571c81893cb06fa1f3449091f302824de44c951f38782402c1a292bd0416081410891e303e2199a490c37d23e6096c8058920a57b40c495e52dba1b21afc86e52d58286581295ed00b0b92248295cd03114694aa6b2d9058a53f006c97f85932a2d46c609e81652361320e3dc89cd2ab649c4113949f27261b7c641446581e21192949d7e323dd49fe0a996b12d55497e0de8f5aa4bb0244c1c9251852a25ba91cc46d2e8625c28fcca2312660b3c69d4c5198a211b28f1d793019e2aea8ecd49909c546c61be95e12bdd46a6a2281ea989355ec6245171898e1f42851c28700ad3f3604980569e63001c02b8287000d3b9614280569bc30efc7984ddf97ea2ae2549d5cb2d7d27ae5498cb4925724ac1d3851113d528f69ce8293279d249e51e8927059e2852254c4dd13f612a26a3d239273e25ba377cf7d07361bbc17e4b35a5523bca596d2d916e52aee0f18aba93b30af485182be925324a44a6c94d13b1288e511975523c6289a4f9d1ef117e27cc3ed4ae19bc2377a560d1f523fe01c2091c56502da18449da81230a1e2a92558d801038127eeba684e68917122ca9e499d95622b024a6c94d13c25a4c4ce492b8a2227ea494c9290a2224aa4c1c9d91256260a4f1c9e70a222b824b7d1a9057911ee23d8fdf231e0c3489648bf92de2cd41d38af68fb7278c1d297988a9709c413e8ee482472cb42a3854b1a8d001e00387db256a1cbc39894012bfe33446de82a70b5e0a9493181f52cce59446e080e90736048c45f837f0486099400d9722917f532495a872f03ea36f4a00823d25325f842738bfc8247001c3ed82a72ca250042d78049024622fa799ca2d0a22307a3edc7db0851310e5f185111435263e8b891b08fb71f6c003837309062526bc895128fb7263c24191d92bfe334400384250812483492e800706fe1da49a38483242a11a4aff85fb05f656b43ed84df188661444a487e693333f341859008931f120cb7891f8927749447998fe306163f32495c9db131e1fcc4cc4929925224e449587f31275497615285af2e5a3df417b82fca4a33ccc18a830d225d49262838cfe9f036004ba44f27a20a3e040838f26a40f006412151f9800e0ddca8951e38a0a144451051d98852120c3078617084a4cb462847b98f7226f28cec2d7195d1e0677890d9203a09dc3c0517f8d7e538a895c4e709ba050c96948ef92aa23bc32150e5895605b42b05055a1ca43b425b90e69ffb4dbcac380f69e5f164c9528f2e9f9759448ec964e800f0a940034c1582ce305278ec483081261126a2cc452e2a309a69ac5112add34b6c1284e69983033c06b802a800f0a9c0034bf580861b54af0813f07292cc636a8afdaf26) (ReplayFast.packedGroup 6 0x321207ad70301ea280a4a9cbf3024618343098bbd02ce254c20e951309fe4edc27a843d09f63ad48ff49538246059c0b28bf30cb218343098bbd084a25145e8840f08220df48f98288928b2ef4a8949379e0609f4898491f82ca1c72465d60d1a790b164a9897d058a2592260c65b0cb211f452796ad1196040a21cce73123e0c5476581071e750f5679383d525e9048e5f98123177a10e41c193eb040e0a949b8837f1f8e140221cc12317e618343098bbd2a4e577cb5a84250cb6196421c83bd27d6081428084ff0942103cb8c89371fd510e65f981230502184c3068bbd06fa3314280412397e6048c02b82a52bbe0d5c9af8fc92e05048e5f98bbd047a0a9415395df098253d421c816d024510e630984392fa225140f980650aba14042078ca109f125165fc85008983577c15382a5047a53d430686130cb6196423e8c51011610744a28c890247048c2b28b9109823f8c8a6819914ed32260328bbb04121c8c28049458dee371c22189450a0131461ab842514064d042e384ff1f9212848f94c499cde454a5fcc6f71b8e60625f9cbbd000d2f4e88684bb22312ef69148bbd0da24b047984bbd8da20ddc9148012976330e46198545187d2ea60f48ec0835f06bcb214b878c1e2e1a5a7c5032d712d365a68b5907462d3a4a2c94509ed27d6a4a89f4972305b42014b8b813a027c84d4a6f84de29ba52dc20f14b5113e138844e96ab543c6244af5a7fe2bd2358c60519110f7e35883de8cef17a433b4a698aae29a25a1c0d5176105fe3ad817e954b05b45524b2b8e6257c2305c0d50c152c6e37897f0838304840e04af78b1e5362575c3b117212a8e378929694df19246e2448d896e123252dc20329b920862648820948f00ccb6f47c38c3a187c3e14a03aba60a224dfc493301124ae68b892b137d25ee1e98b4307a1251610582111e49040eb73810288df2c6c2378471128925e60a6802a928b2c6c4a2846e925711c45f9492984b61722428d33303e117b60b381650055052617e814905f511ee0f981d10fce22fc49587da87ab04340858ec2869b0d3481e82cf12f1040e5518340816f26244d040618822018200ec2532c99001e00380b7003a3cc42d686190bda17a4a468a35002608c4081931b077a36d4aff82a72a4e57dcaef804d03e6416c0329347177641ec26a8a030e624594c0c846d08f647ba00ec007054a02dc2d786190bd2523415395ff003a572c42883d52fdd214605b95ff000e0a942d786190bd25234153801d2b960124974885126de24a452d43d5a5d22fe436d9348803b4ba4aff8cd10bf607cc82d8537003a25ec84789550db60f544bb90b892f74ba47e9471d848a0dec38e4935926a3152133d54904cd0f565008f4117520f544be493b948e30f249ac5111481249e61f8c250746306a1eac6231f1102de00380b726ca004a05bc0b7054a4dbc1538007280e0f5430b8851124e56b4024976914b651ac494cc5f090611b436c9149211244948fb838712f5249e1ea84bd2bbe3512428cd1d2ed228fa27fc73117a502de00382a7016e577c2ad84bd201647fc177c4d91e3d02de00383d51e420a94153800707aa185c30780b700922fe41ea84ff27fa0f540e1855b177a47fc17797b7240513fe0b78141027a5edc51f934885df43148388f55219642ec8d6809d035f00dcaed40b787aa272c25e91e51269001e05b8a6f09fe3344aff85af054a18642f492c10486569cad68007002e006c1e883d30406081c398839b003a39dc13282ef14e63a6c5aa8b7d035e272c288885089ff29bc27f97b0816f29bc05b8f31020613fc1b885ad1b6a3344aff8a350c3217a42f6934f1efa0a1c153823d2bee577c4ec89271252109c628847a925311a48d28f5d125228dc49d8a57a8122bac54d4927987a423c61c8a57124e2bda52bd1a508324a4a05bca6f07a2080c1e9872f054a0e6cbd8823f1b8208f41538b8b2bfe1ccc3988207040a02dc52b89cb16560d048008e1126452caeaff8cd1269e0bfc5a291f894af30f48478c3916564af452b4b2ba11e483c1a090011656249e2888926a003120c80084672a220a22907c2ff24f62a1c9078c32816f0f441038203016e0f4c398816902864606c0c9512971729bc571c3d30e660f4410382a50f8d29be2fd801315c60a9496095a72b5a5bdc46c89cb14de2e2a52bd18114ad4cee0b480253059460636186c723993db6b73859d25ae096c20585c895c73db40098ae32ed23f4c11e801315c657848f39512a2ab5cb41cd4f6d80262b8cbb48f2095c7004c2fd82a7054a08f45718b8b1eda3f4e5fc89ca9edb17ec5c58a3f2bc22fe49a44b8ba11e4602571ca3f26de120c2368f6d15c647dcad4973a95c728fc8a490c1187a45547e981cb171624fc16b8ae2a2ab42248a495e125a6449409f8387072a3cca790cc3d12aa30124e5d33b13953516241846d22aa5cec6a290c09937326c7904e539ca65d3a9a7c2fd05ee0bea0b8c04902e14d2685c90cb061642a27e4cfc923cd4cee99d8fc5061e437299dc31106263eca8f2d79523c9291e1b2836b142924d68f28a47126a5bd298fcc3b12fe0b5c61249cba172432c18a8fb089ff004c79895f7054a4aec10289d90eca183c1de85ad2a261c8c27f89cb2e314c4629382f8a607272c27a410380263cc4ae393cb02060a9c9a391ff0e62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12a2538c7311f391dee2d5877a9427168caf645539766315c1668c2e8a5b33446da852c839b07342a949a78e765e7a496d1ab125a088c4d349fba1da41d48568d7b21d5232e80c902d205e35ec8084763a1ae446488b90b11af641f2358c7630d61087610e8763000e1ac69f98714843b0874207c0070cc108760038a1309264fcc46584dd043a499493d89fb08fa0a1c89584250d62103c2c4421d800e3134509837d0926232c23e821d000e4fcca6684dd050e44ac14080492d7e0d1462891ff14e24842509c8cb13f608743b5934725a5232e10e84d71196001c62692dc9197087426b8007119526360f4979291971dac1de847d27da4fac9f994cd0ac639e41018b610a690b1646582c4892741b41c1421d800e198410e8007131a313427187630cbe0e0c11f8b5b0926544a10ec007189a263423e93f3299a5b5c5e8821d019e035c509838309c631c41be4a1389ce079c0f0855709c60df49088a1319164a94034946894274844509834497a3001c9f98c4d131a11f41be83831ae2544ca3489fd081f104420796e1047e08f4bf28bed17a131c6542825324f6195a10ec007189a08742714a6d84ee44724c6c007131a5c7469c498d800e313427193ed043b08742734595931a165223dc1d108f62b72496d1ab125a29b2628c425254a5c0c79796ea989b533481c4bf38e2a31c46f94be79dce3bc47808d7b1dd914b6296940a977b46248e491c7227235ec84f4b91804a1254c0c4b6ba8d2476a5a7c25324292ace79c8f67061a3d4a496c22b125929468178f91061a4062511cfbf21620c3488c452faa3614ba25ac4cd096a444a4e7cebd04ee3d12290c5212a4926d62838c3492fb31342838c54929b32d4bbc89b68a4354bc2904945afc21382494d3b72a251cd61638baa8e473cb47c3810722151b66021816e8d6f247cbc941f78c9a07da332c6c7285d190e5318a7f0c1b0b5c49745258e62405a260c5c7084903d678c826f2095001e5de80f50c2a001a22fd6150ac910e61ca8e052b55048e4da89b681eb2fcc07a94f521462fcc07a876b27da53d4091860d0c262ef421c837f254e4b0421484e709c619642b18525149d10e65f980f529ea4fac102876b27da048c3068613177a0dc421c845f09824cf4b41951289834fac102876b077a1064391951288bf1dac1de8425085244ac27184f10cb2158c29287350d6d10e65f980f50ed64fac10293ed0c1a184c5de92d3028648e212dc9f30d1103d607a805701ea048c5f9860d0c262ef41c1825b050b4b04214425b88fa57e420c91a706ad03d615380f482071d242e486f081f330144e58c3c81eb2fcc08194632fa210e407c812301ea2ef412d841b050a0a1c5a78c3d054a0a0cc1a867b236a394a142d7d109c213d42b18287169e30f44e582a50506568c9408ab90db6273a12dc103087203e409180f517e618343098bbd084e096c26a828506fa2f44a8942858c1a184c1448b4f0b8e30f454d945107aa190c729425b82062fcc213843901f2048c07a83f90c1a184c5de84e10ac6096c1be8bd1054a568c55c932484b70a245a7806f054a30f40de963d050a2b8436d8ad51271040e21c80f9024603d41fc8bf30c1a184c5de865b0cb211f420f841908be158cad284e102060df41e096e70ce64c5412d9834820718343098103054a13fc5f3445f8cb2196c3068613177a10f4081837d2dce293c49486f0887303d409180f903e613540328bf308725f4436c4439824603e40f980f509aa01941fc8bf30c1a184c5de865b0cb2107c20c8feb02060df41e096e725e257dc1a241038c1a184c5de8289054a040c51f91ef139610e4499410384b6130207cc2a701ea048c26d8bf3020613641fc894528c65f4430994591cf205a4af082352c223994957867d0cca4c5439b845f005a03e412b82a52501251609180f509b22fcc08197d109b647fc36cc4f912890a1642b8b2913c233741ae86d88207048c07a8bf3177a0a14bc981028d1344bc8c8918328964122081cbbd17e6048c07a83f908fa107c14284690c1a184c73c81692bc2110c09f82a50d120e54081468986fa57dc34441039572040cb5c8a3f187a39cc4a642858cb6136c26c860d0c260a9c8ff923881eb2fcc09180f5084229441428bf3177a048c52884e709c6288c07a842901161084bb88665293260e48f88ab924f60a1c4be4a5194462fcc07a84290122022ca3197d10842048c5de8e7902d20454af0813f027a46c433e83992bde4c5455c8a3f169e102ca57914894472fcc07a842102462ef45119513050b2fbc1424a2397e603d4214808b28c65f4421081230c1a184c2f680cf128a103c2048bd12c4a4c54ad284932d0619f41088ab328d5273e81b9087055a288a4b2cc2524e230e207ac0f517e6196432d81230c1a184c5de896509ce138c2b194990a4a273c2488a4f05fa0df424b8ab912fb394c8f7496588fa39e4221897d084a2594250c4ff09424b4a4bed4591cf2024420e9357022a27ecbf085630e72497c62f85c892cb5c0c50189538d120df207ac2a702462fcc306861312a6019407a84ff17de13ec142c40f262903d65f9860d08fa048c3098bbd12a6139c2ab905b00ca138c32c865b254a03d4045809117760824b8d93152522259414294b906f925968f789cb1ca60a944998a2323823eac1658a5116d6) (ReplayFast.packedGroup 6 0x12e46444589ab46274a25cc4ab01f62fb4027802b155a03ec24091d909ca472c24c8d40887b1c6c21484d52f924b72176c1973005061e240963e8303139ca4592131f010186030810302420464201828104d6035411f82a3097210640c38ab90302436c77890dd21b23ecc52b90ce830f0354ad1856309c2051c92a81872eda0df4932820b2cb6416437941818972040c022823f0832046417682a3019a0354030812108d2100c14080fb030213840a392552eda484c21e905f232e19248ca443d890210f44f594950a0e1524586443d890231cc50f92492929060629b85632b4610f41a381808973040c15180d500c2100c25c8ab9099f568c06a89d28973040c1518403050209ac22fc121023212ac07d980124aa013c5f6406188061c6c2aa8103024204640228281047e0334151806108fe1064be4929506fa04ac596406182060334201804500c2117cbe4837c80c3040c15180cd08065c740908119008a0a0497786eb265606dcb4f8b2b24aa0df4596912700c1117e38d855b0aaa048408c92111561100e081828104d6100c11994b12bbe500407d80d50546159422f84b9265e44548738efb20525fdcabb44b981f6500406a856508be474411983d70e5e12e453b84cf073606dc92a804f0b123214b6a8ed08b1349fc4cb44cf899e22fc28887da899f2b7c60e83a9188d12e624084cf097234f46038b2f0c92283c4cc8a1888bf1594240861114864ed45d88aa52d0259e4b03441580626032201c103082a1c6caef828101f60354151840323a215849da44158206105406a8564882b040c15180d505023b0c3b08fd106f9040e140826b090203ec09496512cce11a43738fcb082a16bc22f84190b120a946e08c7d19a24f8c0818aa309c2502c93d8a4f157208cca5883d70e6213ec4f94a4f9fc63c5c8248f75225e460c01a8237171604cc77445898252117c20a84190dce599c14094010b12402c81884e128aa17242d782810c1e5c822c4c1291f96500454f841908fe16bc2fd84692cce5944140826b090203ec29b870f0e221554ad2860f054a1624996888707360df4b738a4f068a186c40882ff1c0204c47ab901d1de243448678ee3046e027c77445898e221c3c2d782810c1e0a94996888715d9117e20a84811e6110563738fcb2ca204a422f858916322e8c20a49f58e0224c488f447ba22e1bfc88c441583a22c647e581292cce594423f84e113ea105411994b106e20f5c932872f073211ea20ac2810b62013455c82a90c0a10524fad0d71f663bc40cb89f4974716c4140847f083235c40814b198252599c38d84d508325f2427b951292f3435486790d9108243722c4c45f0b6201343738fcb0252599cb2882810b1208cca58940107ae04942ba87310e5e03a494c82a90c0a2e8cb7189790a4b1cbc3988469083213ec29282f713e525e62408419281613ec8ca944d232d162622f85b1009a1b9c1408978882b0a6c41f92650b124bf4a28841528d11b968ca91992092465c8c286e5232125e61548fcb2cce5944094847f08321814bb68bf31632040c55c84e1053225e441f4bf3825210647e596672ca203ec58c810309c22fccb4c853328163f8c8ca91831e2e465c78d8f7497e712041be92330b120d1439f97c51325040e2b184d515465d8c292873902052c6609484192cce1204b8e871b2f922fccbe284d50e6213e44c949bfab860e5241fc3990e725a64ae046e58c9220fa22fc6e709ce1b9c7e584ab050209ac07d84e308be322437283712802499475c898f931e2c62372c45f01f609ac37384ab050232247e5966709c60a0411f82a90a065c742aa97c92f8a0df43728731068a49ec952829b137d117e3738281047e08f42718fcb08be5004c3081f494c33d64ac3445f89c614dc7e5812908d20d1c2408a6108be52642b193d90922140c7894a61855214dc7e5812908d20d1cb8e97c51dda120421297c92d6e264cbf7837d0822298497e96be9ddb12044f592712f925ada0c0c965068e544c7768375196a319c53e8cf91a1a3244112818094af3b3c0cb86bf00624bda511d1ef14ae288a78dc035157d3c4e4f58eeda4e24a12774c3dd00a65a92771c02f006a3b22767c5a70b4244726f9c481132532fe23f96e8990b32147674c998b76093a642cfa5190a3fc2373d6512c9e577c2408f310dce08cca588bfc8dcf0a041a38bfd2cb65f14aef82a92d325a7c09484692ca2120423f8cbf0c0a14cc64c85030a8227ac8729271195d1b9638a8df30dce1b94375975b297117be2f797dc9d973cfc0954bf3ae3a2fca761d3a10abd3b06b3285d29d6b4df46124e9b955a5a2273bd6bf2972105a732c2d315f531de24b8c771eb538ee97d8c771be538468e391c514de4172176c28105d938167e093051d9110ce04f84329b8b41fc88e90b321d2446c7e084d31af535162f08c2e820714d439d81029a7b46cc8034d17ab26056a650cf3504e23b8a5f3cbe71dfd31c671d8c712372169c8db4c718b4232825f6cc7117da345caac94890b52466a68bcedd1e323ba478d85bb28fd2fb65f6917c9943168c8dd4c8b9af63c12644cef1203a01446384c859f2e29bc7f74c71a19a3bc4a4490d898a3446c79a826f20d530be2d38607244238725f6d17b1e26410c537908a97a330fcb8b8c38960700cca628b028953165c2544b618ac6)) (q (ReplayFast.packedGroup 6 0x27490d879311564b7c06383a9278d2c662d085d115db4ef49184acda39a18f43248f31239d2ac62f085df2139152e2a58f3695531b7c1d48dfa954b17842ef9098952700e401b8f4294bb0a041c14a578092371a527c08f2d4629c4a608bfc8eeb027c3ba93f927c9289e729893b98fe5d4c7eb4627884a1144214436592760d941af835d144d058e0b1862694874ebc032408f800e03545218089a99208bc04780891775290e0038fcd000e0354521871103e1290e5219547000e245c06a822f0c2a12f4798860f0c2e0494b33979723ea1c3c02492a7283e0a24bdb961e9487001c06a8fca897b290c00380d5097a571c9568c9d083e594225eca43000e035482d84bd29f65d72521d6a32bbd24b67e6975c822304449d9892c945f52ac5c897fc944702dc65a4a1f873e51b250ec20f2b29286606b83fa942f29dc6788cdf19e626c45668b76941f32bc646839f186527de9b983f2896b415425a8bd293a75e5c0254999813e06ba4cbd50527f24f1a4aec95d009630441c140938126012a4aec3c129da0df24adc6e70195254e24080068043163c2c5802125fd2516323860292470f84a4248eda28e452c8a6958f22890876240821c917f5becb5f488badc22a4a41fc6ab288120c61698367079d1f6e9cd86d580ae04a2065c0490466015c1eb87690daa032c07380e901d64a644a381430fb5032e11983bd024a032c0ee97a28dab08cc1eb87690daa14023edcea106fd1efe02b812c8e5b07a459841279f9a049a379c11914b65dfa36ac05704661b546fb837e8dcf0ef4a5981868dab05940b38233077a4a640928a5b01965a42344cbe117be11ac5eb467789ae371a32ccd3520c90a462f082908afb3fec9ef45758aea39a465a4575845a605a27ec6a909f915ce1a8835d181d0bae17597448a6b12042b9853512c115ce240895c8a6b120429a941d12b514d6626848109d2248a296cbcd12a91496381860689ef0c34b2444cf8cb215ca030c0611df912e6273867709c5126e6e290d888bf333c8754439a596314207ac0f504fa09c476e4061832e3f02025c06102520a9c02540618096120415380611f964be2030c061030e012c24082a7296639e40b6945909560a0402482a50b5e4b4cad496511e6210e49b4814308fe1064b2d852f20b22e1c25c404b88be04a406a845f0852117c094818708be01840b684db2d321c4c41b804b02d204fc298940b2bc252cc35c826b07322ae474d919721ae46542be889b05020a8c926921d2092113c84641f1845e59440f8449980fe4bcca0b445f89320354b288061045e599c22f81872bbe5d7407680e9084a1cb40248e4d30891266030818702da12ac59894591cf252ccb28966705020aa4024823f25a656a40a18b41093231dc24d84db08325f2441f84b9a8162ae4344449ba5a605b4b4c97c92fc244aa24cc0eb2f8a126cc2a443d8e62317212dc5ed0a01061e0c3812908d2061c03084812ca2599c21e818d1e62571c9a193cb0096106427b84ab193a5164af08281054a10e412d94010c1e254a12dc4810a5a096a21ec1872cce5944030826b05020aa4024823f087a05b437b8dc7283e08bc0f88917168231dc2ae9401238638ea21ecfcb25a656a424c940114e210f224cc2a902863f2ca2c8e790956599c24c84b906fa52e4b5f8cbe89732d04b2880fb04660f5c931872f18ee0e64bf0940b131e1b94644449985523f2c0a18b410956599cb289369083256cca0586890a4a4ad441f8ab888bf4c04bae80e70bd910f6202837c825704ac1a24187854e10f40308043090203ec06680d528421b540b695e1028612ac140823f0546117c119940107ae5e8439896b517224da4297940b030e1d8a22fc9a302da109c25580432bc25164b85837d080a5afc73b8a711d96158ca058df30ec510f603080d5166110de68c8cb885b356c415682d90f91105610f821b145d025632680948807544421342ed8e765d8a0c6c5ad1e6105262888a1c80db01b40c641038c8e55a2059c4d507f5018608182a702060a04201806106e208cc1eb872f0e625004a58804504d6035415180b328425c2c096839b0aea03a494c842905da109c5c884170b12164cbb197e10292288a176d2992842120407d842717221624bb197e12816061e69d8b210296384484f414b8c9a3ca2059c23307ae1cbc3989401019a03540c382ed08fe1064a55841504165db492a80b30296251220ac469073627ca176c0cd01aa133c69684692efe484c4f94187819a117c20c984280c30184a10840302060a0407d80d5047e0a8c21e82ed1572061c869901d1de2437486c8fb323d61052176d5a32efa0e541cd872f0e762c942b18ccb1905061e081823f050201841518887284212040c3839b0e5e1cec5928ccb1116264a0c3c061155a040c022823f04d60a0420180d5019a0a8c21e84b9110e5c2ca1080b901f6061c27082ed086e502c8cc8f17232a3f8c35f81970ba910de2408491093249548b286f2830f2ab41a380fb0a6e158c26a82ed030e0df43e68df2830f2a7c24096992f8614d441886e70f7e10dc8b28a1700561d2c47683cb05c2206440a87f7100e0c5c0c387db03b62c9a3edc481155227dca5e8a5c8f7f1204379c7bf2add1b9e24096848b1303a407697ff2fb90bb678a918d208e3f7c176918a897312ac07d85891572) (q (ReplayFast.packedGroup 6 0x2aec212433987061aac23c858b2582016c15182a703ee010ca0f816d0db2371caa38c1303d204f4927936f095a24ac2418339025d0c0e859911b20fe35ec88e4267a6920c0c188805480bf3bc485c90d921ba09fc3608ba116e225848f5875d274e536c5a3936f1709016ebc980cf03c6077402d86af054e07dc02194cd305a017c02b92c108f20d5c2c5826680bf1abc021805b2f26033c15394cd305a4fcc330845b149e078c0ee81e929ea0a8c0fb8a3f00be1c7448f8143005a588459784551cde341c8b0916f0a3645aa02fc66103ee4a04144805f24d604f423e8d4288b7016c15394d680b70a9ca6686af00865e4c06793ed00b6247c4a88c4d06f9016e9f681e303ba0a9ca6693f30cc207dc02186d900b6551c09e87170ece40ec3a4845b1a851c5e1be83830502304a357c2a70d5e4fcc0a082a303ee010c969941f019e332438e8abb291a0bfc8f6967506ea544a357c1410546010c96980cf19921c7435742ef85c63c0a0fbc1f7170e084c3a183c3077a0bbc65184f929da264a1c0c32118190bbe70c838105de45c21c0c0b905de1a3c1518e191be237e46eb8d7b054e38520fbc0b905de1a3c3e88b870e7a1cdc1e183bd05461c5c0fb83810f720a9c4aa88db0fe2549246dceab1c560c2c72a47f1877e0f0c1de952f1382396c37e8e5887031cdc39e8717077e0f0c70c8df11c12375c6fc84cd0e020e1c6bd8ca7133e32a48278bc683ef0a8c05c82ef0d1e2e1c1e083bd01f607dc1c083470aa71fc451f43818e6e1cf438b83bf070238646f88dd71bf20c2c380950887031f441bd83811c5a387c6ec8d2129de0a1c6ab43818fa21cf439b87170aa60e0438087031c923cc475b455386f6377472b8e371a4253bc1438d5887030f0c1de83811bda0c2c2a9438186f60efc1e182ad070e2f1a0fbc2ef0fa22e1c0fb434f870e2e9a0fbc37b1c120a8c6f382ad01f60f041de8ea5198e359c02b811f050e3a4472187f103ed0bbe1778043069e0dec122821307821d0c1de805729da0e0446d8a73019a5a321a7c2ef170e1cf439b83c107860ef446c8e1913be07a47048df90e2e1c041a7957493bf2e1c1e183bd05de23643a3821508e64e9495e8b7913bd0bbea7695010fe22e2c17782130e86140420d84fa85df084c3a182ee9717500c1bd4b878e8e1cdc7224b318e6e0f043a183bd2a3125a61bd83bf07820f0c1de896712aa25a41568deb1bb237a432482e3190e0b2caaa496987820ef41e1896706f625a41718d571c5e38b42d086490f8925a61df83c3077a2f144b48bbe965f34948a9914d0dfa45420d6c1ad289116062c2858104fe5592417c277105e52823a6cd2727da1d3215dc29505761cfc11e9318964f25441a280d32ccd16462c8858b000e120430c4171877e080c10681b302e127e601b95dc8f7f03ac3df492984522352472ceb5187121468568fb5061a43b23f2c1b319920e52250c04b07050d0e1a1870f0e2237542ad8fcd0c1e185c52f88210fca4d042128cbf09422fba3f2c3430fca208438787111baa297c3688419125120867e6973e86871c4441087e50c2e183ca7394011f9a0a9cb33834311b629cc52548219f9a5bfc02582a72f2d1f963888fcd280225723f1c5e1248a48c2370d5bd25dd059e11881670bda033c42846c5a81e23922f1cde504f609e478c45dda2da1774577839f15b917761d083ab183517567b984f485b3067436385d485631b44aa542af860a04cc410428d862650920e4c0fb000d071e094800680b31924b5d4055a2822c9c89480551ed242dc15391430c920164a7a83d113520f4c1028731068240f202cc0551ed20a9c593912922660a8c0228059299a4fcc98b95a1072e2ae4067982d147d016685b82a7228619245939129078e32da02ac0550fca3c1c02c8283206a09ac85b810b227e45040e3841f2269071e85b80fb006e5aec3248007228501668a095a725824dfc8a191350b3e00dc02c83f1104a227485b814f0c92558489b4059a2822c9c02c912880ab4504593912900aa016613d90b680ab1f94783914122662c9c8948e351c620154146828300b242dc81a87e30fd21fac1e385bb243a1e5c45288b1049a093c16c82af05620c8c1929085054a450c2d086492a1603142e785dd038e0722146c7e500ae3c1a02cd141164e44a414190b7206a0f1c60c82df210a1924152914280ab42dc000800b228244cc5939129078e015415291430c92030cbc282de80ab000400587e51e0e450405c9133164e44a471a8e31210a0aa4ad38283206a017460c82ad0b76016402a91370fc61fa43f5841b249a48743cb88a5226a0a3c146824b017e4b9c37085e307120c940e4c1c90d8a4b8a3f2c7e5054a450c85b913322822c9c89483c704f2041c2d0864905be1fac45289f88fcb00bc89990851db655043c887850fca2cbc89a92c104d62c9c89490b7078e0b7c8a0864d227e1064bd68053226d2cbe842802f1db655043cc882d2c724502081c10902052c9e5938e3316622cbc9604b31965a2c9a597c093000d2cb64a98f30964f428c7839143228216845939135258257dc13590b7206a19242dd80510f8a566c15688a3210a1e2c15195531ed12c9e8a1914121463c1c0198a47216d2c962d48602948f19242d08a470b06180a52dcfcd000d017ea2c805f002e296c0f18f789643) (ReplayFast.packedGroup 6 0x1e443c281c7083201fc0298ff4888b40341f8900f0b5a041c01780b904fa07246da85eb038e10647fa96af09d2577c1528007265a50041a193d113264ae43e341c780e6071a1f8ce4b1fea192408380b900e6072420c8129137107260008ed512a6403c7e281c91e8640343308e4b1fea146c22242ddacae002c70b41c99f8a254c80780011daa40340dc8953201e40342d080011daa3f1413e86610c7a0a8c20c8fad1fea2bb4ab041b98a363fca000cfc503723fcc2d881c9201e107c15282a71ffe3eb47f48f4326fe042c806864d050e0a0c7eb8f9f078e0ab460c82dd0fd200043cb97be839306e47f98fc503923d0c7f483f1201a19242d0826b050e0a0c7eb8f9f078e59ac45287eb05be042c20f8ffe87e316c49bf41c99f8a403432485a10b620a8c7d69231114e493490e844f2bf63e7a0dccfc5201a16940e4900f0c920fc454982a31f5a06e491843f19f8a40340e4900f0c9216941f88603104a160c44e85d104d6015a0e4d00d0b4a0a941538fad1e862a4c1f8882d0f320724aa041b9914e493490e924b089e0aac0dc8f9e888b10647f943a18bd6148cb178453004a129c74a858f0e22196c6e0406b90ae30a2033c24506f6543c033806b29150d1645088b314250cfe084980c866b19545de4333a67e0cfa183d5112ff1093e66a89f508f5077614392e881e30a04974405ba156437418390b8809f07dc021805f009e429c02d80f109b25e4c0678abb2c0a544a078c98d01e104ae5c887390e7e17e427f40f18086016c0fb979303ba078c06793fb157649ac212405b80be013c11f82a303ee05b436c954703ba078c9748a19027a00b4140828713b203c2027c05f047e07dc0b88287009e016c0b686d92a8e07740f18a19027a00b4078c4591a85016e02f8171047e0a8c4d1404f80be05c411f805b0546013c4d18520809f017c0b88287050208fc13582a7068a013c77f911b205a12ac078936909b2445c88f91110e021afc2d1866b243256bc34640f18b765fdc87588e900e3208c9df8824809f0d14255805f02e20a1c140826b05460a9c0fb8043009e3bf48158071063e0cd40678abb21ea175c5f887cb105603c4874803307e903c626c84eb221d01c60b882a3068a017c14382a700e1013e1a2805f02e20a1c15182a7009e01c61be9793095607dc02181e9019e2aec66487e52d4625dc21284d90ec65a6427e87032c4219545bd8857073e26aa027c5a1050e0a0411f826b05460a9c0fb8043063e0dd419a81e903c6033c9fd85ed15764b64078804f00e216ec127812b0f923b9c77d88ab0bc21492038c5a1095640448109029047217841ee85b90e060ccc03888ca866719a491d412b83ee0a9c1518335019e010c55d831f0b4212ac11b85bb29421f2c911882b11d204ac03886690cf659d48788333111e178483b4335880a29c46ef412b89560a8c153804303d2077406792110256546c26c89fa86670f741fe82a300861684ad480cf00e219a42cb867b2ca6223c2228aa510822ac2038c333066a572c03889a729190d1602f8171050e0a0415182a721b6436480e8ef10b420d14ad483a1063e33221d0d0d90b764b6c417434580be05c41438ef1050209ac855834506fa436480e85bb054e436c255831f2d7e52843e5921d1056226c474956b219a434c26c841912f10d1686c805f050240742dd82a721b60a8c83986b921ba19b4bc984ab03ee010c0f480cf1576435c86795e707ba54dc46043399de2436c86685a91f4d05c622d82a702e242e486d90dd067242ac183979303d21c6c86b8931187d0ce602f823f0546010c69b83390282017c021946b05fe464c0678e7882e3010c0b8941f02e20a9c1a296a32b510d160a0805f00860d14a3582ff1572033c8c9434580be08fc1518043067356a40ee80cf1992247c9f1951c82e30a8c0b88fab17e905c615382a300be08fc22d817103ee0ce41a28ab903d207740f180cf123e4fec9358288868b099c53896a30e36418465194c129d63c3a19cc45b04ce0a9c19c8c1d184e0e8c1d08c4715be07a438d433988b6017c11f8339157207a450c8afe86730a9c5d4871a82e341c486490cb21521bfc6bd84ab02e20ce438d936919460d120b8c1710729116e02d845b2f26293c09d445b8df2017c151805b0a4250fc153845b1bbe07a459783c71cc1116ea1f936f2f2607a4597883309063a6a1a2d071219242a485d90c3097635ea02fc05b05460a9c23c858f00be4824bc981e90fca1c6c7c983791e562cbc4b18339a6925664611405f80be0ce4bc982a30086033c9a392110e621cbc1a2948d23d90ce615184790b16017c19c82db2582016c0fb80432f2607a40ee81e3123e4d1c9b29549302a371c397961126de11b424184ad08b639bc8c744ad8906015c50b84b519362eb413e8b8288b7120c5b98a172d9e3e3456692cc86734ba41e9897b2b521cc4b86405f88f2162c96082a3054e010c19c84ad1a3a017c357845b123e56a499d46af83ee010c39c8a7106760e5cbc981e903ba078c067891f165e51ccc0a8dc72f7623b42ca8c3e8a3700cc523405f895a347419c92c100ae016c15182a7017229cc28d873f057e148402f8eef2196432486390bb0dfe4f0228dcc53080912b619c86d088b7010ca0f97d530590ce619c86b706720e0c35592c100ae07dc0218405019e)))) (q (q (ReplayFast.packedGroup 6 0x12044b1405980b24b0405f805904121d1c39b820f095a09d4003837b048a084c3a182890da6106c27d81f684eb0f0c1de89cd07820df439b83c3077a5d1459e420f80b2082400380bf04261d1c39b874307860ef420c865f09f62cfa104c37b048a1cdc1de8fcd12ba0a220fbc0bf0e8e1cdc1e183bd28c102fe05f8d4b1be902fe1a38b3080b30dec1df83c100b202fc6fa82090d1e35f46f881f705460c846cf8dd7060a37e41c38c0a841301643e88037069e0dec05f8df504ea16ec1e083bd147e1ae4a1740bf921601641bd834f0b761f441e083bd1aa609dca7c95e880b31d1c39b805901720a8c34780bf12160a9c32f896900b21d1c39b834f017e0a9c32f890b06f609c43e883bf07820ef407d80d506fa1ae44bc8d6d28de356205fc0bf00b202e40fb868f05461d1c39b83c107860ef4153865f12ce255410483c71b3a0c3c6ed420986f638dc1908e20817f016405c81f70d1e0a8c1a7848101aa0a9c1c083c1077a38dc72c86491065016602c8fcd000e0f0c3a38737077a197c2904059817e0d3c1bd82710fa2169415280591b265b646b640598fa20dec1a7956304e2016205fc77507820ef42a9852d090203ec3ba87d11bb635fc01b8d7f013a0dec15683bf07860ef471b82092ae6387cbd783870fae2efc5d38797075602fa104ce371afe0efc104820f07860ef46d181eb039616645648ac7158914b63ba899f077a0d3c1bd82710b760f041e180070a5a391c6ed86491631267e3a3873712c7001c32f490b850e53ba3bacb2d05510e061bd83c71b3a37646ed830907010d3e3e8834f1bd20a8c6c783c3077e54f47448e57077a0a94757890b0df21dd40e185dc92170efc72b83bd0acd0d3e72b890b069e0efc75782a712c5242e70681f705160aa40fb83c3077a267c4d1434f851617ec1a781f705510d3e2fd828b06f60efc1e18e0d1cae36c415682a901721a3c1a78e2c878f0dec15683bf07860f1c6d18e1f069f0c241a743c786f60f041e183bd078e242c5db83211b41268e4a98520933f3f34bcb498d92a637024bcc051006616942dd8ec092c70ef450e85dc92c35484a78495f8eba604a498cb6b21bd24ae06a84bb2f19249ebe98d3891b73d9408491088e030c54380478780a2327c35f87868f27017c06a95a88f13014435f97ad0f0f4bcc42b47018e022b92162d4c920b60b144e28b5727ce4d1a162d3ed0c120b1203ec19709921e1c03e800b001a345c05f47878f121e1c3d287932852056a465c107021a3e12439c4d30b5636921d9c6ff076514d629a895e90af09dc90c477b8072134c3bd43b3870e0eca0e4c21d090506060f380ab0a46374c0e484550b2e0602420c64924624ef4acd48318dfe4ce227bc647021258221d9c3b309ed1c8e3918109021a3d9a417c1971de11fc637f85a728551fbe35f902a8d2b1a542c38c2e8db335ec36c91a28fd327ec866477b8ef658c221dc5a50875126602984988f934c4c99746958b4e1a549a592c48f7f401413e8ed08f2b042c4ee47919c963eca3c2d2d32b5204f46ae42b78c460ada39ed5eb0ba51cb62d88fb50b3e131c3968d7511911cb639e85b11f6a131c2cf85af1f861afc7d986ff0d221a344e585850cd61cb239ec5b11f6a131c2cf86bf1f5e53cc1858fb28e5b3ef4932953f063e3e4441790a31d911c7602b8ec88e2f0a0c02b470bb07613541fd8019003628aa148c291070a49ea36cc315026619b43f746b78b2e2bda357c7bf26c119a6ab99662835b1b8c0d6466383ee1cb232ec5a9246917be1128830842b08542f7465b80362e42301c47d0cb906ee0dd982282ff08ac0bf45f98b4221ca2f5c4711449175e39f8b2a8acf16544934525a75e587227fc375173913f62a4875b034e1b74712864b0e1512ee9759650895b254c33144a7a5e6327a23dc04b06f106360c68618888b111422dc45b000e50045f5445b854e001c7e689d2888b001c7e6844504d6023ca0080fb0c2e183c37c82a5054e3d34b2886db25de1774784914f1ed6421c01781c72a8245143ca87912bbe22cc44e84ab2d7248f48a94445888a185c3078f4c888b001ca008ea3011e111485c85dd08b60a94977445b800e3f342294445800e1854a008e5d011e3f3422285dd05264bbc229c2a72ca111167518fcd1bca292a1f8c0eb25210b7611283ab26ee547a13ccefd0212441a0dcc76729cd01fe03f875d0ea6344203fccb70e9e32ea001c0351b06072c008815a800301fc000900f1f8a403400181b88393374c291859708aa129cb118146800307240018f3100023b547e28fd704f2000c7f9900d054e3d0c08381c78b4a0b72041d2770acd000e001807f80023b52001cfc5201a09f403f8f43054e403c2d08649000604347ff84191fea558444d889f24ae22ac1518def1f5a400c2f08b6d0c0240243818fe88007403403f8f43054e403c324827d0392020c4af80031fea10647ff82d91fae0a8c14081c6800709f40e486490b422afcab0800311362294151924d0fd63eb47f4898505be0e7c1484083a01a01fc7a182a7201e19242d0827d00e607246dc83f11ffe10647fa85b92ac2020c44d819d24ae3f5ca7b804b0a0e2e6a1f8d00d00fe3d0c03982a7201e192413e81c91b720b647eb804b16fd071e7d68a6f1f3d01fe806827d017200bc08383f1201e11147fc809f0186) (q (ReplayFast.packedGroup 6 0xb6139824b048212ac001826b1d8a11e42a5802d09a63b4a139c24b048212ac001826b1e9609f413784790a9600b42698f9a8497000c135824b04fa09bc96090568497000c135824b04e24b0476f424b84d64b047914241800609ac12080f50496017c7628ed3054e10e42a582a30f26322c775405f800603d4135827b04e229cc75d8ec7054e017c3c982a30872120406680d504ea19245fa859884970904001824b1d8a0a9c21c854b05461bfc6a28eea8497090400185a504e24d6475d8827054e22ac15184392a0e3b5a120c00304d63d2c13e826f054e412c83582a30a96405437f8d7b0bc240cc3c98c2f1f35000e135824b25824b1c14d82d900063d8c15382a322365fec83f85e104820c0c37f8793185e3812001c2d9049609ac1398a732582000c596911a80075fec12582d92056014413592c1258e0a6c01985a9258a208c4168829104e48743d48799116622ac59080031c0a0124953858f04821bfc3f892b10afe0c2c2c185870bb642cc346920902821d5418f82510786042492c43c38f3247f406240038006072c75942d9849609ac96092c7053609dc2d288e91052209c45988ab05b23814ad6902d04825fec1e0c6ff256215fc2c385cb0d190b66125826b25824b1c14d88e9104e22ac13b824105b23d1415382a3205a5fec80886ff062a17849a685cb2f490b66120824b04d64b04963829b2ff623a441687990b4a00cc18a81cb02c20fbc00887c08537131c120427384fe09cc815424b9e02092c14d8efe84973bf41258e0505b201144e7826b25823bcc26985a5054a5fec77381cb05bf02744fc429b9dfa092c70282d9008a273c135829a85b309ac9608ef3048616bc77f82d91d7a0a8c77397fb0dfe351216cc26b048616bc77f829ba5823bcc26992c51052209c45988ab2ff60c543f8424b84d63bf49608ef3048256b49b58eff0496273c962882711560a6c2c392b12ff50a6e1358ed91dfa4b04779803707b6168c2dd82370d7e474cae78fd52276208a125d5ad05461e4c5f342419e0229b4817416f998a1044120802a829f095cb96402185020084121402d80b2010c2d7804f022e05bc0b681e3005902ce7f28fb3029e3f640028fe70c92092c7ef829b1d9a09f40598f3d1c960f0a059c0051fce16840a78fd90b6210641518fdb1f460f74ab082390bc2227c05988ab1fc6180437e80008537053c20f8fd88497053c7ec85b105364dfc14d82871f9e3ecc1258f9504e2001423486611fce19242d0814f1fb216c4026966b1136229444f924d243a1fac455844f2afa3e8c7ee80b50bee54740e382a31e7a042c16f89910692261214dcfb304963e540028fe70c921684766810d129e55a47d1802f0535092e0028fb31fce19240e3824b1d9a09f4086853505020b62125c14f1fb20a0c960414f84963b34201828307820fac0a78420878314747f283c10a3d14761f585608783147479e8fe5000a3f9c7d986490b52209c4559231078114767f280051fce3ecc324824b1d9a10747ed85b90b5241e4412889d0b9a126635f8000829f053c7d944039f6600147f38fe50c923e5413885a908063e8cb35889b249a487422744039f663e547f285bb000a3f9c32482712b3e0a6e1518f3c849700147f38fb30a363f920e3c1c71fb200147f380011fca3ecc324824b1d9a09f4ab8424b80b23f940028fe71f66192400081c71fb216a4240803f00ae09ac11f809305063f3c4688f950d8220cc2dd831f0b9e226c44f924d243a22ac227824b0cba3e8c1558fdd053654f20e3cfe5038e100c7ef807302523ecc0028fe70c8e120413e8b7f01aa2c4c53f80051fce168407d82a31f4630ec53792311f2a22c414087eb025e0b7a201c0051fce168420c8fdb0b72107c76684031e7a0a8c7d988411f45100e20c8fdb083e3b3400287911fcd0f0e20c8fda85b30b647e743c185463e8a0e3cfcd1d99001652d8fb31d9a3f9413e80051fb2001c07d81c7078100162018fdf1d9a3f947d9827d0786001c20c80fb1fb6577c2dc84ab09aa3f84000866b0b461afc24c84eb000a2582201c469078f208400343c39fc616bc00384811f9a111499482a70b223704a05965111210f061538f3c816716e402380b300023f842d1866b2aae37ba097c153025d0efe52083af13cd0ef614987c70e76099a1c0c2931a8d0dee30a86b083b3150c36e81a7043e207440b87b71026231c0eb81d9271e147497681351d3d0a6e14d82992a390d3e5b58496866b0eec44a430585260e5410686c484cf0a4c9bd839b036e08f4015825512dd04be1ae8fce8257502c2819188822f011494c820d01d6081c18283d104ce045c076811901ce120406a816d095605041518395028601145ed812f06da08fc19a84db17b612ac09592950aaa2ae478a912d22ee463c8a4866d0d863332095c6d10256264a19ac71b0a5e0cd2182c059008a4a640a081170232039c103830484cf016402292990282045c08c80e7040e099c182c04b0486162c357827506f212843558b2684eb36f495a837f0e622c9a133c26701d6011494c814101d2045c076811901ce081c1e88275051203ac2408e5c84eb09d4c16840284eb016439887390b8a587c8f3972484cf011494c814100b7099c02d4213a20e4304885954b1f75083e02c80930511082616780e1276507de317965e817f) (ReplayFast.packedGroup 6 0x3c1778b830372255c0078b5316fe514ca088ab716ca2d441f28b7c85df003c16c8b5328a6504417782d51a2229fc5898c931876088c18185491a110c0e53f81532e3e5be41818c6885df26f44978943132a25fcbc1815305de5c7cb7c898b06070b841ec42ef8a9226da16cc00f0373001c81d40cb83724fdc02c81b9001e032c3b082d916a64d9402b93e12f620b6c1a394ff05de255c5038ab716ca2df45a8977716ba15a43d942ef86060b545898c9314fe30ec634807b074a0bba181c99512fe250c4c583a505c624da16cc00f27060a2c02b80eb0ec24f84a00975d1d46177418182d916fe281c55b8b650eba086c0d283cb102a201c1c9838d0dae4c1c5ae82e316a10b6600793e100ae0b62181c05728022da400793e105b303acbae94010bba178ca0082518ec225720dcc00f0c5e596c065cd0f17020b4c16a8cb9280226ea007c25101961dac0dc800f0c2a0b64b97830285b306e41a785110781003e0dc800f019612044de8be5058e2e0a0dcc0cb04a21dac1f78251019612040038926801f032c128876b05b20f0c1ee81b927da27bc9ea800f150212b434284690e1a17ec69c41b987ba032c128876b03720fbe1bb86a70da506e6065825103724fb41e18511162906e61e182d904a2032c1ee83ef02a615241d882270ea206e49eb928d2342221408381fb0f5a067c1a394f483730f7406582510ed611a42569735001e18a41bb81b887df120428893d513750f761e183c10a220c0c065848104a2001cb2d8d3887830f0450343c387860d3e0658481069d0f0e065825127aa09440658a7d05b24fb4588815307621dac0078d0b295214246808cf90786125c93480b30d6a19a21e1d3ed16221be41658d0b14fa142467c94a91a02124464887f30f9a319a1a7c9b716fa0b1c5ef42d985b20d3a1e0c0cb0902286c163892e869f032c240897f0e6a2d42181c0cb090226ec5c082c717c50b66bf680cb04a24f5461e40e59aba31a2065c0e5019626e4c288b7f04a2429cacb40e581ca032c4b682d516760b6412842dfa8a60b2216cd0a70593310c5ef40e581960b3c164895704a2429c072414986e25ec2072d6c51375032e065825102920394166c0d503ba3f2a072c25102920394a59826f962a27bc110c5111621052607280cb00ae0b7c7e582d881cb094407282cd044205245be85111b7a2e020a4c2c9029108865ef85111b7a2f8a0a4cdbd2b2d039612881491436500454194b3150228c43428a7f0c46070c1198a7d04425254a89965d2ade29d4b49946701ca5e045298a7b07fa0d3a0a4c251280252cc0658233043609bc5f18c3d1a26343c0a983b11a1613f46828d0b1a26070ca8984912cba052467488bb188210ac68d426f81960944a0082330a22343461c94a90a12340467c8491287a319c3f98c912cba346c30295a2819709bc12882f105b2500497480cb0c150bc602c82f101264ba2178d4b313de2c2c58a9401162e1a0c0b6906700010b7e06a82d98bca2ada137c25104de36f416542cd94fe286c1648a068597070c0b681591cde00020acc1c302aa29dc0ac8a3082ab054c0aa8c3284df5004128c2512d6e09bc4f58251086e1444ba5959684df094413796b6858b109427d84f509aa1364292427594d632ca137c48104de120413a8511129909d612889a484df286c165892e84db120400394cc84a3092c128826f059a29fc1368cfb0a0e27aa136c2750a4209b4156c761053509d6290825104de0b3453f8c3b06ba3444a488819103a1eb444487b7109609d467d86a913d60ab4589854927ae2bac939966e855b148413680d5045e3f34b2e81292cce339c234981109f509d61378251059a455c4f5426f94c627ac13782738a1a32ba137c273195a5cdc65b89eb0eb61484128826d04de09d43b092850537016435480930d9d09be1288273195a0394b9b8cb713d61d6c29085750c4609b47e680d514c65d74b3380e901ce17b449585372c4e0ff4283826e84eb32ec5318c2515f6140cc1781532d26310471291a118f610ac65981a10dea4eb4942427393d614847e6847f084e1024942427180360bc4c16426f96de32c2128cbc9078a092c2908a1b175609bc1ae825084df3f3450d84690d125c2c22e846284a3286c5ef83c504da09442868bd884db36ec72e425180b22eac1e2824b0a423f341288be50da213fc23d425197be0eb493884630a7615243548bdd15960404108975c849712040038c4c8483375414440f58cb6544a062c5332815017e02f8fc081871984236407d80b630f202fc72d0001000e13580570006030c12585a500be00b407a807d08724b144148827116622ac1e0854a80fb000c06182710496169403e805f005a02e413595ad054a4c3416f8ed6818701f402f802d0172092c1f5800304d63b841368a7301ea030c65095ad1e620a94769932725023bac15680c5062a152a062c2c51589030e07a8ee10a964b1441388ab105222cc41687991046487401b826b0fe2090491792b106163b4c16a82c90b063c1495380c30b1e002c904831f04a101f602f824b005a000c13e826f020e03147cd803701ea072c03e4241862a1bfc34a40c584d60124ad6906b0a964b144168829104e1e6445988ab018a070c07a87f106165784819405f8496000c263854a805b092c001824104e600b402f84d30a95))) (q (ReplayFast.packedGroup 6 0x324ca7082e3103220543ff88070652511cb6640c985c25a2a01ec643001e04bc0b8803d03ee054c06480e307ae039428193e10bb90396065826b01665e4c0b68f6b0956001c08591510506452420f9037229e4514324843a81c70164065800f04a650fca2782c3052608442ee833d1b7e02ca064c0cb001e1cfc064823d0785032600786390e76190c01e81f702a604bc0b8807304460f5c0648cad18b615bc07183b902f61ec40d281a718f658a465940c987ae190c01e81f702a604bc065800f05ae0eac6348e3902f603fc1338c92807b04bc0b880cb001e293c09d814105ae039439f873b150a324c01e8c690fe659dc687403d84a6032462983c3007a0192072c64302820d74527813b025e088ca7088190f5a0b5c1a781710196003c07280b302ae07046848091037a14446878507145233ea072c00f2d1e293c0398151007a30540cf941f036205d40bd80e482830d3c527812f02e2190c065800f062600f41ec968f078206f460a813d028206c418291211aba31ec1718c5a87b3032c007873f0e762a1463d83c318b651ac9fa43c384a650fc14a931886270d3c09781710c86003c059815703820f0c31c88eb09064524189918e8787190c0078cb513120f0428391491962120c20e8a4324563ff21e0c0cb001e1b6c41f8e60869f293c09d807f0196003c1d68567196e0a4c9e9830526f62a149b7943f0fca416c93287390dae1cec65683d718b6035c15f8621303209148c38cb0825f268409783ad075626f45278942825f190c1a7812f00e626841ae822513721d74065800f079620643d6819f02ae070426f89b70a2226ecb3b8a29012206f21a7c0cb001e05ec0be898b003a26ca097c64313420d744dc875d021a07dc1d596c1025e2054bc988070782032c007828b052626540d2838d05c6262c129828882e304340fb864302e20d741d5812f2f2639ca0b8c10d02e25e4c08680cb001e0f0414985dd1ce61b6c73086ab057651020b8c643021a07dc0a980cb001e05c405985dd06071bac13341718c8604340fb815302e107de58991e3128505c6086850301650436368800f122e4ba418180cb069e094c1eb931f048a05c4527813b03ee04341d696b6821b3c248a4810d138d07de02c83d7263e003c3b6848303ee4dbc14994ff144d0d3e14480ca82e3032c0b8828883631b6c624417180b2003c0658303122e06c41a7825304aa4ba4527823f047a577c0b886f7037a251c6e3813d060a159c1e182b92522079425197bb11da0f5e4198e610ae618321e1c00f122e0f0600382a8869f293c48b86390b8208fc0278a35055106c6065800f04aa4cdc60a85ed123e18e42e081b1242e594c11f928886070c0c0078a4f303e4ba448b95df0db639bc8b9915d1e22146c00391748607092c007862f0c7a4ba4527891701960aac003826d26aa4fcc9e1823d240a2a1451f8567037a29a4bdd83030546421c8a8914f228e1fb42d0922724690c0e00780cb122e001c9f9828904da4f0c9748a85149e159c12289c7147e39ca177d567146105564dd81551a15097e6488b11149a34320fac02524a107060e08cf0838b0eac1cf8b13280e324a0e0d19d136106f649093788197032c35c81c100ae06f42f18a4a8383015c0de825f001e07140fa8b530382508451e41f5801e06f44bd8ae305460c0a0e2c46900ae06f412f80cb0d72003c17785fb000e111407588d12eba07049ce81c5308e292c0fa85750c36172c32742ef85de0c0e02b81bd04be003c154829303822d4cbd892e9131d0bbe0de825f0196003c151897b03ea0bbc2888a7f05a6298a177ccd90195070600780eb11a25d742ee41bd81961ae41c181c1037a032c007941105ab294c168c5111921070602c8057001e0b54931823301d6032c35c837f04be29fc61d94012eba034c06680f31a222c4c908802b295215c468141bd80b206f40658755070a015c00782d5250e11a4931823301d61ae41bf94012eba034c06680f3150630fc4c78b17242249540a981a50ae23434a0591a0837b032cbf686df05a2032c2e58755070a015c16a86b906fe0e9c02c800f250e498c11980eb068e1ae4bae80d3019a484410b80f3037a07045fe40f3846603cc39983d68383016434286f90d72502c0e092ed11ba233436495130d32196a16ac0cb2d8a097c16880cb0d720b54acb42d1b00a032a12fc25f0ed6003c160c481000e4d5212fc0cb300a097c2408f492d86032a12fc2d11856032a12ec549297d07160fa825d037215240e2425d85822ada0fad85b16f9071668882d3170506e6c178cb482ab2c5464a8d131236246499893dc8197003c06581551702344c0dc89bb05aa0b446878cb90c5e4f247bd941127da11a42fd8d0b192a2aa458a41b982aa2e04065800f090203ac687805705a65d7465c9287282211a40e28c3c82ab032c0dc805705de09740fa825f02da0552160ce65162505562b2815516222c2c30890670f7d05562b281550f7e4ed4308939684bf12040078a7f150627bc53e82d314c64a1c931941108d205644c780b92519097602b8917001d07d60dc805705de003cb2d80eb11be0b040fa85dd0bc61b54b33800325820de4355825d04be32fc524912a85830b0400742ef8372596c5c18057001e03acbae8ab716fa15242408b7f0e9e4e0c46f828b16ca515c32589048373) (q (ReplayFast.packedGroup 6 0x120461d875d07962054403800f01960ef460d88872f8a0a2c15287330e764e6461b81c10e261c6429b8159141503be18f85dd0902003c4f78b1315f62bbc56e82250ae605ecb9382e3103220543ff880706520cb412287252bea221a062c0c5062609bc06283130df20394bf740c5801e032c01e83bd18b22ba45228385181d00f616680c503ee00f437c80e5263d00f616680c503ee00f4077931f06fa5a6407f415586be2652077c2cd018a07dc065800f0c864c7c281815304a64d9c11f96e7080a02ca062c0cb001e087c0c1853702aa2d3c12993db237e4d9c940848b041a084407782570c264fcc06242578a6e585c93d852f2815055616c8183081e11a410f800f0c7a4f6c0aa82ef04ae2f420c1c40f08d20b3410f82d9001e18bc31e93f703060bbc36d85dd12ca055412bc511069d060e00780cb0c5e08f40de93f7059a08fc2ee825303064d9c94082a50916585c9f997e124f61b9210fc0cb001e0a4c940825305b218bc46f820d000e09b49f9839d24ca003c07780cb047a46020e9c0e5162d068602c903b0c261a9c31787670e920a4cb968257250103fe02c800f01fe18bc3b386a70e9103fe07283b10df20b34065803d0c86004c0a980ff016605b4bc982a90502122c96981432fc256cca0586e481ff596c07f414f850208fc11e838081ff00f4007829301960a0415f40e58196003c0a7830301fe053c16680e5001e31ec4ca82d727b6324a07fc0ff01ca032c00783bd05aa32520a7c2cd01fe0394065800f0a06325c6898293029e04ec44381a104a631b20a7c00f05260b3465d80cb250209141298c6d22c62a0a07fc05901ca0b34065800f01fe0bc42818c970526068409d862f0ece40ec35392810e92184c0a741a1801e0a4c1668cbb0692087c240939d110e344403f8a830e760914b93815302f620643d687ff2a3e0ca403982e1073a0684b2880b903a50bc618982cd0196003c3b0977305e20ef402c800f01d6177463d8c9314a6087c1a4972702f620643d687ff2a3e5e74039838d88f61b3a1afc2d719250bc6007977306be00f207fc313059a032c0078c5918da5dcc1de81711315039617880e501fe0c4c522838581fe0c4c166800f01965dcc0b8898b18ce141c1568c6481ff0f6407f817d98d6144463340ff870a032c0078253117e4d148fd408d8196003c1298153059a1b6c07f89a1110e5f1414582950e7e02341d281a5071a202c3fb831681ff032c0078b4f195a15bc1298153074a0e1407f817502fa32c435a96fc87b30b3453182cd07221b6c1d281a50196003c5228a8104a61d1440a880727b6190c44397c505160a5439f838d011b0b84593808d12a10396166831f07ca0f741c880e50692373a1c8c21f14c5039616683dd06560b8c1d281a5001e0aac1f780e514c626ec34e962b0e8a53543fc81ff103a205412287270dc6212c4039215071a26bc1458dd108964a04236432b89020f62072c1a5074a0b341ee83ef05c6003c15580fb0806207440a90911096201c0ff838d28da0e441458dd10e4a1c9c9b7832b048a4a0420882d701c91046673846d0895100e1d282cd07ba100c3a28a8088070b3453143ef85c60b343fe87fb101220541c8871f0796298a1eec2e3074a06940a9817b11c642441ee962b065a32e439096c087cb0b8c166800f06be608401e80eb07b2054c1a583dd06520914b3b82c287bb0b8c1d287fd0fea0c5a1ecc2e3074a06940078a6314fe087c1a49727103220543ff8807071a0e441458725110e091419543a780b23f3423d435f88b65f22178c3a5034a0e141668cbb05e2344c1898c6d06920b8c541815302f602cc848946b2d8201fc2408e2301fe26f2189c0cb001e0dd435593c3057600f2178ccbb043e0e141d280cb001e1ae43ac835f079620643ff82f118da094c54182cb02a61424059888b19fd0bc635c8385063e0b8cb3f82ee859b032c007877128220c4ca0094b305de0b341d382f11a26144468642f1a966500417882ef07b20b461688c9487b352cc1ec8c6b28ee2aaa1ecc5110fe6319a178cae9162a2bbc3f98b16859b0c4c06581c3059a0bc21d3c313001e50040658771282252cc1778c0f187a30fc60d86df090230ec3a783a70d3a0ee400780eb26de4e0c15e8c310c3609142b78802874f2b7411980eb05163e6461c4313801e032ca088771214e0c4c17780072f620a041ee43138626032c85381c08627003ca0880cb214e0c4c1d38771069e0f641f289b9192631a4687872916250f969ed800e87b3032c007877107b2144463543d98a2232546898b1515362aaa1d3c0cb001e1dc49f69365192631a46878d110fe630ea189c0cb214e003ca0887710626342c6338c3919220d3c3f993651a190c4e065863d214e0c4c1ec800f242a120c06590a728221dc4bf78bfd2a2614440038c6b192a0b8c1ee8d1311760e9c9a3912d0e62196c17c43ddae3a334a1ecc63d01960a0401e43bd81d60ef215dd43f04a60aecbe243d794620d2452243c38ae639821e0c03d04cf003c0d8c0eb125900f601e92e90196003c01e8771282206c43b497b105de0704133834f98ce26dc5888d0b0e523242133c26706271444a2e42678a224cc20e0d551187906c61e9803d807a4c7a0b8cc5b05ae31a20a0cd3b05ae24ca097c28b1ba24dbc072c6ed1959038e0078cb718d2) (ReplayFast.packedGroup 6 0x40ec65b8a63068e031465d80e52e560ca46588245242a0b0c15f8cad04220a2cb66880d1096580c1fe8b6e81cb00f416680cb019232e40468c250626316c0078013029e31ec17180e319761b7c2b3903b196e0aac40087fd10962024920812f071d004e166803d019232e404680e3001e254c0c68b930025031601e82cd01ca031465c40e5859a00f40718cbb001e007439d8a8518f61b7c31783c1068e01fc399861b0626316c61294652e8a32c2062c2cd007a003c00e80e319761cec5428c7b018a316c3f98c24818b00f4166800f0196007431783c1018a18cc31b82530c861424658823f1949038e166800f01964f6c01e801d196a0f0453284bd1e625a8c1398642819b006401281bc819300f41668c2a807b003c066862f003a032c01e8253237e1ed494080c9040e0a4c1368657047a0a8c8d78bba807b0394077800f003a4814398810d007a032c071983881df003c16080cc81cb00f4166837c81c703d45fe40cd807a003c06582cd003a0f041be8253001e03249b3803d019600741e080c502822d240b79468819300640fa40c581d60a1cbae403d803a032c0078a65018a02341a3803d003a0b340078643263e0894a48813b280e03241cf81c505ae2652064d72710ea3422062c08d068e00f406582cd001e1204bb981a10ace21d4062822511aa3432062c92f12522a0a046c01d303e0f0201ec00f007a021c00e82cd0196003c5328642807b092c40c87ff007a003c065801d14ca0b3498f80c90652091404683ad044a0312064c00f05c20b8c1828154818b0b34065801d0782003c532931f0626485424180072cb6053c55680e2811b00f4046801d059a032c007824b14ca04ea046c815100e0074166800f280e023c3b085592d4602346488c39143e3402046c08d0a1a33b2046c815100e14345078c8d28da30ca01ec313059a003c01e898b02e2021e914903a807b099c00ec2cd018a021c00e831315d2316c636808d2d2e2054403803c811b007418980c9059a0f0a01ec087003a0c4c01e80cb001e20643d6808d18b24e7439f87330536021c00e8313181e0b3462d8ae9019200f4a4980ef2a3d02360628087003a0c4c636803d15d2003c526828b2cb64e0a00ec0c9010e03fc01e8481059a031403f800f003a02341db80cd043606940728c5b18da31aca498c650dbe23dc2b6869b103a205410094df100e517a072c0c9059a00f424080c501fe021c00e808d019a086c03f80cb001e2d3c12997c50c3603944038809102a04ac65c83cb068e0aea095c3b7025632ec6568cb10dbe15bc34d889682570dac3a240e5807a003c0658253110e0a2c04682cd0902031407f8087019200740668a4d0255033603f80cb001e2c4c57d8b1715d22c545868225169e0dac3a2856d0d362c24a518814811b0074064803d0196003c0468253110e0a4c64a8509191d023600e80c9010e31ac2848c64803b0324043803d059a032c0078175011a007414980cc803b0074065800f15de31ec64a8c592d2e094cb5f881905c21fdc60d81531b4d02360ba82cd0192007404380ff007a1204062807f0196003c0468afb044a0f2c574881504a65afc4038915110d02360ba82cd01920074043803d01ca02320bac0c50257074c61f408d8192021c1668c5b011a3092072c0cb001e5a5c40a8807149a0a2c066c88704a605f200ec0cb001e0d1c00e952a8193021c01e8481059a031403f80cb001e27bc53f8a63148a2a0c1da8b4f04a60c4c53a8887150215bc310828b0526294c36f8a4d100e202440a88972d2e1a6c1a3801d14f1021e07f803d09020b34062807f01f6032c007808713de298c541839114620d24b60832b1032207452987f70ffe1edc149939d110e1cfc3998245296a29e406484ab05362a0434e81d9065e29ec0ba8100819328c40ac8a770d161f4c18d80c914f5021e16680cd15f6086c062817b063e00f4065800f078630940a980e5273a021c39f873310021ebc46b819f01df01cc02c838c81cb309465d8afb18f606e455540cd80b205ec18f80ff007a120416680c500fe003c065822506a20f2c0728819102a1eb43ff8807010e033414580ef0256547c039847b0da104ae60d8a4d187d034e0ac816d038d033600780cb007a120406293830c660334154823f0c3103361a8803d09020b34062807f044a03fc1e588190ffe003c44380cb04aa021c06980cd24aa060c007936f270618cc94180b906a2120403f8225079620643ff8887048a52d439d80eb01de06dc0908a372fc204aca0581db17b506de02c8667042e02cc90981531869060e1a8803d09020b34062807f044a03fc1e588190ffe003c4438245296a032c04380e5027e02cc0778153152e0562043c293273a221c39d824504aa0ca4170839d010e06dc92a965081ff00f416680cb001e0ef42ee40e586a2089401e8481059a031403f800f0796205440380e5110e0a2c14980ff0a22097a07fcb151a26293464a40e586a2003c01e80eb02f6120416680c500fe08941e588190ffe5e743d680cb048a09548b18329296a2c541708cfd187a0b2c1ee951f192a01cc32d8293273a495439d965107390316062831f059a003c065803d077a177437c848101de039461d8a31184a10543ae8573079620643ff80ff048a458ca5a8c3d055a30d207fc2cd184a0c7c5188573082a))))) (q (q (q (ReplayFast.packedGroup 6 0x6060fb84c7006607dc54c8227105221ec28a8ea682df00cc10f81f71d5213341138eb0823f047c0078d54829b07dc2d58079043e36546c6806993ee1452033c15100760a6c2b78569098a139c23f8d1480770a6c0fb856b0ada15a40e6803b00d205346d484cb00ce047c6af8197151a2a742488a9480cf07dc01d814d1b52132c0348067043e39d40e68045054603646f18e4f012e02ac0b786d9108a389c3ec829082df02ac05482ac829b01a465181cc80d3073401d80691b52198c14d406983ee00ec12e8e6b090e216c460821f1cea210c7274067807607dc10f8e750b4e07342b581e91b52393c26586ff062a019c7358c75097d019e01d81f7039a393c0f48da9043e39d418a81c30546378c1d98e2701ae033c06a81e103ce0a6c0c0814d1cc600ac21a806700d220f46e48e5f246e041a01dc03b039a0a6c331816f006600e46a7416f83ee131c1139631105221ac0b78d4f03ee131c01c82271ad500ee14d81cd007607e40f481f502d107e60fc81f7098e0a6c20e8dab16ea36ca0fcc1f7098e0a6c0e6811f0076087c0a8803910b2089c7588e9d04de3a2c0c08b54839b01e40fb8d85039a35dc01c84d303f109ce269856d0ad23a1454c426f885a20ec1fa41f9844e36420e6c079039a362c03c81f710aa36420e6c4d70ad20b54677407980f207dc10f8e9904fa3a3c1398e930dfa09bc73381cd106e07e20e6c1cd062a39420e6c4d10dfa15a40e6887b115a21f446491df0b0e30b2139c07903ee087c74c82bb1cce131c1398e96857709f4747856f0e163a1c2ef954324a6229c9588e5084fb15b42b4827d1cce153474984b1090e217443382bb09b607e424485131ac61b0cb728e40857709f4aef8e6684fb00dc25941078ade15b42034079843e01e40838e75006e087c0fb82bd1d61041e10f81f708323a0c7588e8d0b72168c35f925711361cf203cc1f70ade15b42b480790832107c985816b04fa1afc289886510d2495c92988791d1a550c28a810684fb15bc2b68e811ad6014c200883510d620dc0b7416b8ade15b40b5883504fa0aec740427d8ada15a435f8e8d0a2635cc73e416b8ada15a4430886b090e144c35f8e9c820f39ec3858e7e80f307dc2d3856f0ad615b42b480791ce200dc16582cd256610bc7408823104e3a2c92b88ab07fe160c6168ea70a46340203cc1f700f200dc15e407983ee169c2b6856900f2357c20e8fcd1cbe3a3435f883524ae21ac44d8513282e12ac26584c304d605aa03cc07905a6397a03cc1f704fa15b42b486bf00f238f40ce851710de1e34b778dfc80f31afc13e856d0ad201e46e48787243236a4451804910da144c25584b11b8e39aa03cc27d0b8e01bc1408265055637f4727810700f109f613e8dfc85a7392c6fe416f8ada15a46d993091d5905ae6d48e6d02de05aa166c2cb03ee16ac2178037043e15bc2b582d52c620b4c4148eb11d1621ec28a8451059a3a9a16ac4c703ed0b4e0fb8037044d0b362918ce2859707dc01b88591d3a0af62638226857710040298d6a855b378c21a8e628537003c70142738ada15a435f85132b76147a113c56d0ad2089a137c56b0ad246b4266937484cf1f6c003425f8b5658c495588250b0a48fa10fc00f043d09762588e6a843f087c0034257ac62491c74642278d2e58c210fce030ade15a423f8ce484371684001953a840f15bc2b68cf683ef003c70d41db9e56357468e40e58ec25c1407241b1830a4952079cbd9036203cc23f936f05461b52079c4811a5612046778cf1043e03cc07581b100ae5d7453b836703ee05b40ed83c505a6081c29b85410dd22f0c1c183790ec24c1c30d90a10e25076e07980eb0362015cbae816d043e15949da81db05a6089c7df8a8d10a62c720edc481151e2c7c6978d29188a0d9c12e875303b611a410d4227a76a29dc103c21f01e60b4c1b38a010a0e081c675421f83622dda10dc0b90da9085e2838cea840f12045ec8a0d1a5507de11682251519060e11792eb023e060a0d8cbd901e60f140d881f701263f341de891d040e095407595df047e08f49488593042e1f1c39f90312bfa49d4b33855f07c632fa10bc6d1054a0a5453886b70a01081e07597c5057a0a94b8e41f781d608bc48b80d50976060a0d8cbd903623f345fe8bd901d608fc94886a503ee0a04aef848129821594aff93b5232e45e478b90d70a3646520fbcfcd041d03d60ac8b0a81e72f6465782331bee32bc7e688d1046603ac09286e706fe03cc92a80f51f6d016602c847a830301640c041f580b22bf20f2c0590741076602c96a883a7016425041c780b2370a049c0590125071602c86f2838301642ea41b780b2133a025c0590095061e02c818683430164988418d80b22bca0c1c059235105f602c81e482eb0164a4540ad80b202b20b8c059171d05be02c88ce82ab0164293414780b2175a0a0c059275504ee02c93ee825f0164b4a406980b201a2095c0590b7d043602c91e881ff016498040f580b2051a077c0590ccd039602c874881c73f349b140cb820212449c340c980b2204433940c5a5124e0a046c3090616000201eca6300f62da200ec5ad1319004e113821b1621003e01e801d059a032c00780c5019232e40468013134203aca06975c802700f416680cb019232e40468c250626316c0078013029e31ec17180e30ace) (ReplayFast.packedGroup 6 0x24bca6d8a74811328fc1be822080bb0174a3c8c9e803f025488a400d9a2211c46864005801a001c2228cd1054a3f3400282a70b5e59446e091551122007664e940b04ad003612e88d1000d00160038089000a00341a1816c801b001c7e680050112159426b856319a20a9c2d796511af100160038fcd08fe001430b87110e1e0d0c30795df020e00340f2954f2b1a599c00f8feb197d003600280071f9a1c4438782a50686577c0838a5f0112157c23f82a72ca22564064849d22b61092002c0071f9a02242b18cd10aca00142d6801d08a62a8a002c0890ac615940578007054a568c23f825d11a214dc23498252fd64eb425595ff153e0a947e680fb0bf616bc0628a03023a00141308125001a43748668bc3051a42e208ecd3f2ea21b2c32786d1023909860028125219a2f0c5818ef0824b062c0cc8ad4815f17a437a8c7d0971022612e8007149e334406a822f08fe3f34092965101d2039c05780890bda15742d780490cee3d6a044c00701aa022212ec0071f9a3cc402592c084af003c2ee90d6848f083451d42278ac64fccbb14221801e3ec210fd0131bdd082e12388e70e560cba103c26b176a4d54100c263000507e6336830d189d07c61a38a890237046c36d41b1a3ce105c2e183328237254c1a394d6820349dc214842707ee603a072d7912a69035e240840e802727bc1108b151622046c0f889ef0a0e2c342868b0b00263f3408080d70d520d1c007945503622804072410194521aa41fb9455084a4b4c27840d788d20bacc274013962a2c444f78507161a1aa42868b0b03e20d1c08d8b13001e250c2388013156e0ddc57d80d728aa28040d8853707ee139a009cb110236250c58a89ef0a0e2c340f8834700f6004c08080e595f61da4ba2401393de01ec588811b162611c458a8507161a1aa42868b0b0026003cbc8970115d212142488ff7161e2b2c2f5863901ca2c5a0f8c6d1162906c629b940b019612441ef86f08237092c58a410192862c4c3ae800f161211bc84b40d782a2003c1a3837506ee2ba457d89ef02f6089455088190f5a067c03981010096035a080c9ef0ec25d1458685071621035e4f7837715f6250c0b68e790a062c4428393a9161a14dca0586a902021244b80820b0a5d02a613b8786805b599c0c481b08033120405484190032001c0fc841d049602e4151804501b202949b880d7005a046c10e8a108237120415193f3008a0364053839b01565334abd84690172046c0b78ab927d60dc449389f3040a4eb4524940b2c0e0be43b1416fabfa4fda08dc02d0166003c80e8ef100a220bc19c40d78502591a054c41909020064003824b27da033c06b82a306fa0e0ca6693f305022544a46821d0235006623e8419083a0d5c260933f02de006405280a90156033c240800727e607c49b891e70f9a098433d820082df12040b7847d083210741ab934109824cfc2408cc1000e4ebc06b8b45299a4fcc27c8307241a1adc24f92170546080611f97e483f3120402740bf8ece02fa0fbd3672a3907d646588da83e31204a8782690c5e55ec8f9403b80760cd20f4c03b25c5078601d87ba839b00ecac841838076537a0c0c03b040105ae01d877c829b00ec3de412f80762382095c03b1125030e23480c2823749ec7db410782561092075d1f5020e58ca047ca4f01d6023c35840eb829a12f409780eb26ca046cb5184830be60df208dd6b5023501c62dd8070829b04bc9b285e6825f023cbe4411f857204ba08dd365149e023cbe4838281d70354044814d0ab6046ca6880eb01ce023c52782a90092507ca3a82a10b1a274c121411b829a156c08f80570236060a0a6cfcd03e1047e06a87da820f045c02740798b724082034c4af21a9019e2d283f2807700ecaef807900ce00ec14d81f7095610646c38b751b21019e01d930b0076577c01d806909aa041c033829b03ee2dd408f814d083236aa0a6c03b008e0a6c20c81f71c1e219c4618dcd0d7e21ac450885716ea087c73f8e831b9638a4af380210b0238fa08fc1f7020e2dd4230829b0076107c6b0410780ce0a6c01d8db308323a04083841f1ad5041e2b68569032e366c103406980d201cc01d829b03ee10640b54069853600ec034841f1ac901a614d803b03ee121c42d88c1083e07dc033821f1ade353c4218d5a80cf0a6c01d841f03ee1064aef84ab09b205aa01dc1f70076019c23a82d500cf041c033803b023e00cc0a6804f0076047c083803303ee09cc10f81f71b5e01a46db411f80ce00ec03c821f03ee15ac2b48d851cea39b437e848f1cc602ac08f88770a9e070c0b7c04501b1047e03c8d8500ce013c0fb92570536087c73a803b1cda123c73181070ade15a41038e5f08a2139c68a410780ce00ec14d8079043e07dc2b58569023e361473a8e6d1abe1bf40b7848f1cc610745aa8e5f0386153c43b9257020e317c6e4416f823e00ec0c0411f83ee131c0b780670076047c6b481cd009e36ba0e6c03b053607dc01c841d1cfe095c753411f843e07dc08f803900d23ac40fb80390579047e033816f043e047c0278db6823f07dc2d5811e82df07dc2d5803b00f2087c6ca8d8d099a047e28a887b26a5019e033816f023e0a6a0b7c0791f9a3532033c06700760a6c03c807302de36146d481210232010cbae80ee830311d40fb416f830205ba034c5ab00d1)) (q (ReplayFast.packedGroup 6 0x25414581c301a615d4531800511e623d40078a7501ba1c0c37d9381103a20543cf8807020228c4087892f291e0b2cb148a5307265b340fe81ab03520b8c0898a45005e2d3c0638a0700ea1e3a087c12d14fa50140da8537193904060968a8301ba1bec3818a7d280a06d429b8c9d001e034c5318a7d27022054403881d0f3e0254145812d1506001453f892f291e04442ff81fd021e286a06ec0dd000a29d4080948f125e04b45418a7d0a8a29dca0281b50a6e034c5318a7f0e9e003c9c096c9102e206c2ff8727118e22e450d87070ca21afc5409699277214c453c84850236168c00780d314c629f49c08815100e2064431800514fe187430f87270e5604b45419405012a0a2c0e188f311ea58a45188a530cfe0e4c3e1888f03f606ac3c7923709de490c063411b81a6298c53e812d1506001453f800f270217fc50d8815100e5b24393809505161d3c9d181fd021f0e4cb148a52820329f40968a830a8a29dca0281b50a6e3f3423f810081bb04b454180d3036e298a04ac005001e0374ab7825d000a0374ab7812d150602540698a6314fa003c7e6975d041a039c0748a31075a4df429b85452f1a17b453b40dd812a003c06e822f01da037c23f81e481bf11a409340dd825a2a0c0698a63036e0014497812d150629fc0698a6314fa003c9c085ff02e500269d1810f03fa037c06e8009072652ec14782e5286102560698a63000a29fc0968a830e9e02e408d80d5125e523c04a8187274e05ca0c3c0b9023604b4541800514fe035404a892f14fa1c0ca1c8172812b24bc0698a7d025a2a0c0028a7f001e29d404a94130e063e0a08dc0d30aea298c0028a7f001e046c53a956f0c42078c6c0411b817229f40028a7f26de286c82780d5125d034e0968a83057a004c51883b114fa5254103800f11a236f486b80d315023f342b1818702350af610380d525d23f344ad94c8840f081c53e892f04560014a47812d150629fc47988f52822286c0bf93d7296e4adc0098a7b0a6e15144f286f514ee16ccb129512840f28c4002948f14fa04b45418a532d26004c11882bd05a6081c97442d3825a2a0c53e8a31000a523cb49801328a63e4c0728a80857b0014a47800f04bb120c0f24207825a52c41b882ee83c704b454181b7875a28c20b9d36f143504b60028a7f036e281c08b8a81025a298c2228a7d20c629d40b995131f9a03b423f885f141a10249c5873f2c0218c4981870b084505ce53e81b7025a045c1c1844514c6001453f8d1d001e293c009895f103a222451883ab02b21d74497948f27525f04a89853714f64c740b94159802605b40ac41b7822e04b436d812d036e293c0098a63001e28c41d590b8836f00140db948f022e3f340c341b784de29f40968a63068e003c937881d1112001453f875d2f8229ecbda8a77036e045c54041b78d720974a9a412d800a003c08b8a8128024aec1028a7d291e14140f2844514f2120c538929c81a7034c0094117888a5f22002c37b150628c4002876b0902003ca7a93ed14fa001c00994950762435c2b28563022e281c08d8a8105b6081a08dc6b906fe50f4a894117800a4fb45418a3100260ec400793d515021a1486e4005823629f4531800f24de2074444875f090224bc114824b2a262ff408b812d0af611a44f8877908120014210412d8a6e5014a1e849129860bba08bc24b2a2629f4531800f022e280429b93f70c5658040db81e4822f120423489f10c5a5f62041c00f057a079200fc01f000a0af4330800f03ca1b44602945c803f003c60282bd1f9a04a421385b12bbe50840028661001e07943688d0f15022f0c9b4811724ce007c096828920ca078c2e380832ad90af620f86d1001e301415e95df08321b4426c82d3160a544a169d5df09b613640078c0508321b440028a811a16526c91984f5147e4c74b6e8d12859b1b445e18c0515010b2e03f8575001e29fc53e8a83125e298c50d83ad0bfe0f32133cf47276905660ac8220800b099c4a98004857b2f0c54042bb801e0a960e881f30025099e1338007054e1b52133c9530b5a003c00393bb054a3f341fd82672842111406a8cd10c3236d400993e315462bd42b1898f21ad04962d28124855b073444642a19cc20f0c1eb429b89020012108c2112ead0a46974816c829715e47f884cb2375007e0a5801e851b003c777427d802605b40ac80b284e74834c26964684df023c009425da87a0df2061c04b0da10106b7286d10082296c7e6841f04de030c12e426f883e296c3308e9b1a1d0106b7286d12bbe296c20f841b00820fdc1348e9b0cc234ea134ce0b25c212542324263801e4362130c00f03c909768a486c72315079688582611f76097496081e51dee098c1409107015240920f2c2612dca079212ec2611f76132c8718039085200fc88386bf00ce07e441290af113a0974010902500064862130c2610b6201241fd82610b624a9c13597cd04d240941e39109221612ac26c84db2206441433595e71186227490c910684d309842d8910b2a5a098e86086c30da2098c61e42618852428c86082612216098e18890d284c3441c88586bf068e3fb212ec2b12181084e22b88e883cb1b441094125ab3a50b4033411da2361afc88f410786220c3c000410391a226a4b68834c8193006421240c5805e168408140afa4aa2b4a04aca6314fe) (q (ReplayFast.packedGroup 6 0x57ac0168a4b1f9a11a40258082805b57ac36880931a3e10647e6802d16dd0ade0a9801285673bbcb3090ba855f1764a9c429b8cd60d1210cc5c7124a4a6c10c428f92fa290213ec049128d092655c838111dd08e62d89527003d086e07082cf261d068698584ab0522131425597b125d215920c6c18d01da068210bc21715b6279c1a88ad6842f085c4f6834913d1085e1ae834b15cd053e0c087df056d051625a8006821f0124077408591b20792004c4830435001e11c8217000e02145ec8009029e283a004c217068e08e4657800f051e08a41e48815100e20743cf808517b230cc08a80071222244c86d810f18c6051404390d919e209f42d0875d0c7e191c047814f19ea323436f85fd05c6060c1c786a1001105160038217021e08e41be410f86ea043c047827c810b0a3c11c8caf042e0d1c08a829b010a06cc0a28fab07320a2c9f9943b19e1051611c829b011e1914007811521b6001c08790d90b42085c1ba8c630d7232bc147822918660d1c67a94e1103a20643ff80e1076a09ac170800524ca05eca2d8329065a43540c082490d3e04e4a91410f801e39bc86e4085847232bc14782291866085c1a3829b011e33d4a708815100e20643ff87f70c8a323408782e124da33b40428e6f063102166468c33042e0d1c003837518c60be417d972b004a05142cb808519d61174221410f847232bc14782291866085c1a3829b011e33d4a708815100e20643ff8645022a001c13589111226003c08786b906ea0014631817b05c60cb485a96cd216616dc34f85e10b4254e2087c29b011e33d436f8239195e0a3c1148c33042e0d1ca708815251e19140708913001e33cc73787f319c2015463182e7000a142467596bf048a0adcb0c82b31d9e1894087429b847232bc6198013075609f2147c9b104e3001c04982168473085c003837717f9085e3688bfc82c304c40b040f5832e0002079d7a90025001e0028057042e562c5bb800f19de08e465783671dde03d4138864506f2001c24080f319e2188cbae80db227a09ee1228002800f33bc3af800506ce003c4d88007212e4a84bc88cde800f001c5e586030f9d09c62b282671df503d6047800f01e908e6ac58dbd0471085eac58b77000a01ec4d882171b7a32ba10bcb7700062ddc002807b136212046788127102a4a3c07982ab2b1633bc039800f048a591c9b68cdf08fe5c2c5b782168473562c4d88b77001e1da402b800500f64d1c07ac0f502da3b22064c0c90851086e2368260840b5534a1b420399f626cc2388cf883ef092c5bf41e3845e083407380e90bda07b20eec6a50cf90456010800680d301a4866410b93062ebc1678b068207015c08a82a31f9a0a1c14181dd214e5ec41e896d107a6080c10287310e5e5c441cd810b020659cc8fc89f321b9042e08a828707a208141e987312e22429c141826b1f9a013c00082a30216078c0fb90cb2402106c27d8d3a8207459c08181e483ef078c82090cb22e6457490080392d75078e3998769057e40f41a681e2822b015c0fb8fcd007e042c143808b05061b4497497b1047239e4af0811500aa09c410d96d123f109c611d911d21963014767902f222640f4ace85bb06420f84338889b227631e211cc10b03ee0a1c3688283047203e410dc4e904e240f48208f7122e616ec10d889b1146495c415925b20f2457c20d915c84e3192408191728473042c00f8d3b0a02000425584e324ca015411c8649219643b44b58125205d08e68b982af237107de02b828703ee081459c823883ef015c14383d083c7191c88e414ba87e0a540fb410b9f9a052c0278f8f021646ecb72841f294a1b448e781e3223e275c3ca410b8296428c8ba911f1f9a013c7c7803723ba09ec08591cf083a46f42dc86648217052c8519175223e477413d8fcd009e3e3c01b89d702165aec29a828320dd052e38b906f000209c48dd814b0072015c1439175024a4772138c0012dca107ca5286d122ea473c0cc81e3154e275c88f418b8902062c55a815306d9008614d8820802f008400b929e84bb1aa49679624820f041c72941ef86d2172c50283cf0e56104a0dac231036a429410381ee84ab239ca1982b484735c4402b4209987a2ca461e8a5519b9081e06a804e83fb009496a41e388d2035a0e2c3151f5d023604687e6836f023418680b2835700ac12a93788313111c4df418788e208220c2c1891711041e083893a82e71ab435b412d804a09c2093c75d0bdd046ea4681b30cf20e52087c2390fc5040600788e481bf3f3465f40dd801e3c32069c5a5128902be11585ea80eb00bc19f404386ba0b7201ac043038900160028a7f14fa003c0968075292a034c5318a8300260ebc9be870508d24f7c40b88c7103a1edc40a97a9125e1d3c04a8a79015e294c36f857d18123d3c99a87090c8200d43d186a3030502be0078a7d025a01d4a4a80d314c62a0c00983af000a29fcbd4892f26fa11a47e681290172365c5458a7a812b3f340769389030a06240574075825a2a0c0698a63036e01d40698a6314fa001453f800f27524df44978705045e03b406a80de80eb025414580d314c60ed453e800514fe04b4541874f001e14dca02854514ee01d4224862108d618149c88f8b271a1b5c2488a5314f20e8c9c0881d102a212c403812b072613b40fe844c80eb04b45418a7d280a) (ReplayFast.packedGroup 6 0x7a600e897083c70074aad41db803a5aca0ecc01d2af5036600e80d883af007411a41d3803a261a0ddc01d12ad06d600e893c835b00744b641ab803a27220c6c01d136d062e00e89c2831300744bf4179803a24fa0bbc01d127105c600e89e082b700744a54159803a25d20a5c01d0905051e00e89a0827b00744ed40d5803a274204ac01d1359012e00e89bc8013007400440218aae06d200ec0211f9a012c7e6801d0509024e0a98b228053024c5cc84f3172d00864688021005203547e6800f0a060b6485c80b305421e1436d4021804200b636886da8043293c54f8481001e025436895972d6e2ccc40e87b7149e004c1d586d100421c6c01681d6812b001461c97ef0ec25f2c4da402d800a00b400e84812936025432c412f8b520b2a094c2d3000d04662048268819b28a4b2d80cd035660e41fc94ce821f00e40ad87a510524d641fa911a80830104059901d21b242e486684c900720492086c00f1de1040631e81f681f7446c88e86fd2229034e0bd869f025619bc1964091aabe5612034c03729c501660078ee51de2098cb1c801721560a0441388ab1046216c92b8537006e02e4048842b00d203ec0f28e9b01ae2b84094884f01a611dc02c85d90892062207dc2b708921144a9890ce80d30fac28c852321aa01a46c440919de2098cb1c882d104e22ac3cc882324a600dc2d090d109ee550cac2923503ca1124ae8402781fe293c9f6848100e6035c234841d03e2607c00780052a265adc5fe97e3012203ec68989bb17d2009a07dc00f0e9a144407d89b6812318bcb47805701224a8a07fc115299503ee84b8ce481db065c29540e9822a0aa200bc281002d039e30f889881bf038409781e90fc20c8c47340c39eaa42ec01b80c281a343ccb2c90e6818742f48639659217501664cd81ad13a900560bb8179002900d611e823f04a6052a016c01d04c100a67e68129003b007439f87390042030c06880ff00b20404014939d037601240b492a7027e04f46f080de8053034406180fb003a1cfc1198035005a0e0c68e810104424e740c58159219642ec86184e51c3a208c42d8029097d0346061801d0e721cc47e68481045e0354bae89172ca2039c07481710006034413e8b43021e0632068c0c31f9a245c00e873901aa5944bae80e7004203b402480d081db090c06fc58d2e71030e00e87390e6200b47e6804b041e0904061822f01aa5d7448b965101da043435a8a028187051c7e6801d0e721cc40258241041e00b406180df03a6088408c915d22b2448c8f08f0a828f3f3400e87390e62012c120820f047e19d419d814707e2551208ccfcd003a1ce4398804b048208fc39f8233006a046455c8c4b072e0a8cb284119803a3f3410787390e62012c12080c301be00847e690b922a2046478441d3803a08f411f8fcd041e1ce4398804b0482030c06f8233006a0084016816905ee2ae485c91511e12451408cc51b229d037e01a802d147e1ad412c80de81873f34061410f8d565daa080c03504662ae40108fcd0902074c68e829c81f700740168fcd29fa544c02ccfcd003a00d435580590da1007600e8233006a120407d86d10ed903ee00e8fcd02025d740e1810f2cce00d4010802d042a03fc07d811903b604ee00790cb217e42ec8648f550b4e266208cc01d2dfd03ee7e6810f2cce007407f83410202245c1179651006a008401680fb02765444086826b0d9a31c451f800f056503fe7e681012eba039c08796512cce03fc117827d03d5007600e8fcd006a257200ecfcd006a012c1d381012eba039c08796512cce03fc0ec8917003a08cc016872f084a591c73b827d168649ecbb284e30b1255fa080c119003a14dc0878233006a00840168fcd08d203ec2b284ab03c6003c2818013000a040459a81531e723f0cada8fb883c7043c01081e28233043c010811903c711fc6b84119801e05b4255810f046600d4010802d01f6140c86690db1eae56d4868401d821e08cc010802d01f600740078119057601240b68169095656cca0590fd21ce445cada8f6082333f34b28802d045e5d740f681e314ae051200ec01d1f9a09c4bae80e7023109c600e802d023239e427384c504e10a7685c8de505a9046623f8442803b043c00e8fcd2ca2509a00ec021021e0aa42cb858d02320fc47e6810f2ca208cc01a829d0bee17d4299801c82331634953811882434e4429c41198576043e06a8233006a140c08c80d50242043c7e680b3001e20bc00242d9801e0014778819521710b565bf94812e510afe002801302a65fba119c2bf006a1b6c11942bf8c7608ca15bc43f08821634903423380421c6c29b80350466008423497c9001e0afa119c233006a023c0108481001e001465a8c391a12004c55083ab103a1edc0eb871a84a3001415b8c38846700d47e6825103a5075e29b8c39000a004c0ac815303ae15546804035806a36f41198fcd07a2012c52540359b7a00840168fcd04d6000c16a84ab11a20dfc198833705b2046401a94012eba0a8c0078f7d131e2f9c3f490dd016652b485542dd861221ca16ac8d105b20b54a0080d504cd0b66001826b005a3f3493191d685ab0354001826b1b7a0dfc1988fcd280215941518f7d131e609a169d06700090b2e83c88d31d7d0afe5009786857b475c00140938a322f3c279853d1585020e13b8788805b)))) (q (q (ReplayFast.packedGroup 6 0x14c0b7820b04ce159402382a3008a0364053839b04ad011ea7a80338032014c14395df01910066029804f0032003c125828701f100660078087003e014c043804702de082c019826b022a18f404e801903d607dc14096e328163efc77d9117205200c40714019813a035c0298087008e092c13693ed00320a8c140837d019e254449884e0813b021c26a809d01ae014c00c93ed049605bc105803304d6045431e82a30502523403c80b7021a436c07690d4816f01ac104851112ed027606b805302de006406640878192014e0078053017e027408a863d01fe02dc30292810502250404e80ff016e18149408253010e0aec51f40b7813a021c15d80b704a628fc04e82bb00a602dc1408575022a02fc00e83b505821d2c019826b0c7a0a3485d90c91eaa42fc1e7802f025e59142fc8815104616dc2da925302561b7421940b7813a0aec00e805327b6082c06b8469051218241a3820d0182280429b80b70a66091ca0540c1813a182406d805305120d1c31e80bf0576045400e80332fee0b043a5808727b60aac06b8469031a34346858c39270a1a143e2902e817f007c088809d010e0aec13682810b6201349408bf70c12030414b859d06fa0bd4108409d80660454029800f013a02fc0688eff0222044e87b826b0502577c816911f0b461afc054821f1f86136488840d1817e027400780d10066044414080788223106406b40d18066034405f809d001e014c06b84690c7a1064088826b0b42174444f88ab1136495c2d08281246a3bd487790232a624fa43e2411184d600cc31e8b1881db16842e8889b24ae03b46f7907680f316ec03c40ed8b42174444d9257124637bc87c40e38b4203b2068c0ff0c0a03a2061ccbd000d02fe04e824b043a2ff205bc12104cd0276029809d003e109204ec26d2b42035c23480ff00a60a24122800f07fa30146748be302c64db2029c05301ae0a1c20e841f001e02fc17386db04d618f4061405384da035c019826b0c7a18a420e8287007e08fc20f95a1004e2d6cbe9805302e607049db86f7093a25ac2af854101a1014e13682872b42544a019c00f01fe02dc08a863d2236038c02990e9050e2c940198efc80a7035c20f809d00a5038e2f080e280a7045405b80ff01ae3d8c88d826b0832107c87a8efd00a603a430290ff013e0a042d8902b04c608dc2de81111f82327cadc8d82822320dc9b4911d221e123488a40f78156036205bc00f016e009c00280d704da107486395a12a26066427a829f1f8102de007801f022a18f407f80b71ec643a488d8efd005e2c94bd980e38bbe41fc30290fe816f003c00f81150c7a0a8c874911b1dfa5ecc83f409d801e013c030800480f7065c287828d00960584c1c404b803e003c85d4043838601ec1b08153016e010c04e83a5022a012c08b88c505a1012e111807b18da263c0bd9411033e2f943d5928f0ff6012a021c1c30446003c00e83ab0086083c0ff81fb02f620743db879f28f6044c2bb8c66816f0ec404ec1c300f609ac007809d01c6043204ec1530e39007600e8c2b049632e200ec01d2d6d00f611e81bc803b00f4002809d179232d4942850d0d52001c32d965b037a00749b783f90092102453080f6815f1024a4b403d828e32d405b803d250a09840028511283a32e201eccb5000a00f4204920a807b32d40a3800501fe32dc2888cb9007a003c942850d0d52348c0038485292e32cc0579455197502761508147196a08ac00783bb01c2001408887a1013a044c0c8814c822332d40a38cb7250a5adc0d28115111a213495b96030a6e32b417b8409034e06e204eccb5001e051c487890d196e0a8494296b70d52188c070875b04561f843d092bf11ce0444089809d00a200bca2a8cbb02d6220445a93d728fa55740d4877682d732d40028147196e143400392852d6e1aa40d2884710e2580c65684092e02069ca4b848504ea004a00ac1cd02d6528400a87ca834703840d141a587fa069400981a7800a32dc0a38cb5001e5adc942850d0d52348c0039497090a32cca2a8cbb015e01cc16241a5800a0ff40a380e1196a32dc3ad82a104565adc942850d0d5251a4003949718b632ccbe081a70559068e0d281a304a902de66180ff016d0bdeb82871285e308f48f880d885df3c0418a8ec885db0d7450042eb82fe15ea16ec6bf10ad07f601c82dc810b035c042401b803607f2173c1151a710b1e08a879c84ef0454b8e420b822a4fca038c27700e1047e08f826480970b1c105400d801a012a01ec03d028d0b960e7870085ab01cc39142d38466052c0f2414f87760c94193814e84b307c412c8685086d01f63688c0500f90b2e7a88f6e857704547bd42b98d5252aa130c14b04c1080608a8bb52076080215bc3bb01c20532159c2b92521089e24c8fc0819b109c08a847d019a1092052c2b3014e02940fb80cd0ac60bb423340cd8566029c0fb82270295007600e80cc810b00740424249803a0922159c01d1b31080e00e820285430074511410b803a042a14ec01d18410a1600e8f1c839300740e4404f803a013a088c01d0221048e00e8122816f007405b4271803a0d32134c01d2579096600e87b8848700748fc4241803a423a11ac01d2c6d08ce00e846c845f0074c294215803a24ca107c01d20a107de00e847283e300744aa41ed803a5e2a0f5c01d2a1d) (q (ReplayFast.packedGroup 6 0x5c79c8f911dc63f042dd80c503ca089c001800b16da3ef420c821f1601002ea178fb48003011402a89cb011a437408a801705c240bc0208037223a000487680390b7616947b390790396567ca718823104e06bc31f921d1642002c0088097013e0264b0990831932440415a85f70f921f7431a810e80ab023400180171395011600082391e0200c402092c104d6447408a8045006e065c76792f721f2015481795f70da205dc20c82d480ab16ec02884a70ba5011660296e52bee3c04022911d0002000c0288c9f0f064874a50831f022a00dc0188ecf032e14ac32381e5046e023402092651ece444c1f0813500ba1dcc97290f9013e420ca869100808b1fbc81740418082011404182a3011e07ac37081d900aa003c0f581d9009e11e42c5858f04ca0bfc001808d16a1020e020808f0106076402a4083808209bc05c804f008a0a8c020800f011e03dc0ec80d9014e07ac3708083022e028c7d08fb9014a0e9496187d7013a487c2248d48814b023c61e80a51c0e307cbd88371070e0be47d740a58eae306c00c824107120e1c0ea8faf0a6e37fcae440a38032073c047800504a2054c61d818928722eaa041c117011e0afc059405580820a8c02295fd20d10106007805505460114051804103b20364281898f014e0bc45fd86ee8083020c02a8045019e010485393470e6228bca8940418032033c0418055014601040a5823f054601142b3811b291a06cc9f192d70b3a1ce420585c9145e0a042a840a380820a9c01b80a300aa020c25582a3009e02cc83990cd00720fd4411925724a60064059814b089235248688451219e1d0480e828105060b62020c019008a029407b81e501460154027800d04825ad49748005003a2f0c1d68283008102960f282a70146015411f808309560a8c022804f014a076406c80a7016e0064281898f0dde3df49f1823305e63db2052c0190146079402a80a5001a09041d696b525d20a82052c2a7006e028c04184ab009e029205bc037014b02cc86690d100723a6cabc40a3801e013c11c80a303ca00141538037003202ac00682410dfe03d417740a3854e003c11c805501060a8c022804f08d21064051853709aa02940679605000a2f0c1a39513214e5a64a4680ab12ee280461291c1190102ae41780b281471064041800f013a0a9c1518045009e028cb2d8cab057213841278931011a0a3a051c419054e003c04182a3009e13841278931011a24d461e409d80320b4a02fc0190295015600782a7009e00dc02a805f1396005c00190a3013a028c37f8b82814702cc131901d0152043204ec04f1396428c02792c121da272c00b902f223a437423c858f0b3e020c25582ef11d2084c038831f1f26076417e405fa582015402f82a7006e020c25582a3009e028c00086ff0139028e02a82a7006e020c15180b7015643b400c803909560fd441192532106178405f9101014610c422482d2817f006402280c104820792033c5a900cd02ae0228055054e00dc02f86ff01a202fc1518083019a033c05580b70192158a066c0d903860332068c01700062d62066c4ab21761b0c34888c90f4e05740ca80571de5032683a90e1006e1bfc2d385190d7502fe02a82a700be00dc37f80bf185d0306055852901ee52342ab81e708aa49e40aa81750b2e484418040bf8b0e1dea05bc04f09cd019e91683f480bf098c96092db21ba013c05980830956433401c825f0006005c15890b880ab0a9c01b808309560a8c02792c108f21fa42c6849b011a138c273805f1ba600e40338823249a015486e92db03f242aa02ac83121060154ae69100811b1f9c04681c500a90286908833c813b3ed47d085a907da48849e3408780325952041c0072bbe013c0078cbc808f075c0774037808e3bfc38b902d008e3bfc11c8087009e3d9487580372146432404e80471dfe08e487584c7223d011e08e8083008e42d2041c083223d011e88f8087009e3d94017804721d6446c05090c904fe50bc2c289810956436c18893948143447c023911b21d658e4412889d10ae40b400b90b5010719b488d804721d658e441488b32fee131c349830b21b5011e043804f1eca446c05090c92bee40b488f8083008e07d2050c347003d021e88d80cd01925fdc05b90eb07b602fc7e18eff00625f7c411921d08be034485a8017205a000c11b805129c65284aeb8087298e0c7c0708f650326030415181e10ede028484040d1819243ac0688fc2819b032487580bf1f86033400b90b501a3447c0fe90da819b0324bfb80b721d63bfc81680032d0d032605f8fc3016e3bfcafb911b223e02a481640c1826a04cc8889265216902fe05b8fc31dfe43240ca8004816f08e47e190eb09923f0c01c805721464324141902d013b049488d40878b7603f40828109005e014411b8e132fee43ac1ed942f11a65aec7d3875510464874a50824d02f651f445b88bd0ffe0604b3f81372b05011e03992c10512106408940338b065eaa00cc0470031009e37e8a008033009c00c8493004e006404392c10065021e00c837304020402019c01914960aec15e4027b03e007c00780470066009c08a863d051a42fc85d90c90bbe3ea2019c0ff0c0a00cc074405395e2012a019c033008f006402b403381920064960402786c6006602980190066011c0138045047e0fec06440478032) (ReplayFast.packedGroup 6 0x3e4c009941118720144155803b016e306c95b8883118e4a2c440880704561d6c36f97611e9e212440794bd0752498496480bd026658d417487d70faa1e9c459815f0a221a4a022cc3900a24adc44188c7251622143ff88810456012c022807318721a7428888f101e2014405b86b928223ccc1558c3913c6022ca5382812f61022e403875b2ec21b7ca5e8f4f03060ea44078681259219b407340459872014495b8881008a01ce8538c3c808b0ee40228c388097429c12283b91872014495b8881187a011634e8511242a504401d8c3900a21d6c08a8a2d14ee28cc3108183025629043718cd32e7a28e201dca590312045c0258c3900a202dc0398c25045a5e9c446881f00764ea46d6804517660e8c5d38a15024e0d4459b8ba5022a1aac1a3812d2c3601f60458068808b012c61c8051016e01cc612822d2f4e223440f8dad068e4ea416b807d022e1ae408a8095006a01a4149806b008a0d441d18c0a812b012c61c8051016e01cc612822d2f4e223440f8dad275201f408b8095169a0d9c0354095868e4b44542407d809630e402880b700e6309411697a7111a207c01d80b502f22b149d48dad068e01f408b83bf042e049c01a8aae80fb0d1c61e835b06a62abc01a8ad680e730e405a80730a1a279a039d45314b100ee01d804b9872142c61e853709560d645d8403b80a20aac05a80b7187201cc61280a5045a28049be81892f4e22049478889111a188c3298c6f0eb650e410d927d257e239c017955d07120e2c15b803b0096063c35e836f100a5282039cc391a6202d40c480510c460eec61c875b016e08ac95b82cf043649f444288812b6e194c03987ff251e168495f88e70bc209142dd807d012a2aba03ec6b91efe429c2d9834713fe01f40698b4a816b02d41aa8117187902d60e184ab1872151c2b2816d001e04a47df40a1852601a2045c23d30b1022606481e4810f141c9dc8c3480fb174c47e88ff288501ee61c8a41051e1444be58c3c80d30104154404b8c46038416783bb029e037a01fc623059e1524adb40258006431c80d80691ea900660128019214606840034025804a006411c805721461b4407c80c5006a28fc5b38006804b1c5c00c8981047200fc8518a570dee1b4414880a1147e1dfc0034019808208e401f811500e603a400c90a30da2015c04580252bc209f40e192e9053202d414a927b09ba04ec29b8087094a07b410d8364804b428c007807c803303a406082390082015c38b90a30da2041c03e8c3d2d720b2c00c8131004a27f4a3880b92da2022451f81cb00f6012a00cd0a300fa041c02b808b0e2e08e401f811524ba616405297b100320332060c0e9047200fc543805701166164b634019980a1ae400c9093019e030435f851115b103a602080e8802f193400b40d586ba001204ac377051101c614080711f2102460478d1280ef168403b8996808b023c1a3804501224ba466e4091adb601161a3808f1efe011466b835d18a901161a38f7f012a023c048804508e2079406a80c918e50356048808f068e3dfc630834b01220d1c7bf8c2481230254047835d06a2305c0ce834706ce0d7406a81e5011e02440648b9481231aac04786d3289e02441478bb32c9a188c122879a812b023c09e8171012a14340d540d5811e003204ac08f001a023ca29809503ca074c09e82ed0a0e0354354805f015e048a071c50919fd014e0248bf8802303ec008404b822a014c110804b15f22d7a06dc0d1157a11c40da40198032096206cc0190491035e00c820281a300645bf40cf8032042a066c0190205032600c829c818f006414240c58032299a006c019001901fe00c807e8183006413840bf803209a205cc019048502de00c8240814f006411740a5803207c2051c01903d1027e00c81e2813700644f540998032056a04bc01902b1024600c8c56811b00645ff408380322b4203ac0191211017600c890680ab00645f04051803230ea027c0191a11011600c8cda8013006400440118082045488e80111f82011488a81f30e360b94131404580223f0400f95f72056000c77e80411ec6011413c8b6d221e017420c90f4808b01047b1802f223a045401b8ecf012243fc385910f0be2098a008c5b126d2447400f8837221e445425b8115006e01047b195f72056000c02290b3289643d420c801103ca09e42bb818a808b12dc3358efd005e0b844c0801121ea50dc27585bd040a25cc41c883512c2066c3cc88b30272534caf380fd03c100e688e86ff04c5005e32380368023013c11c8115083200dc0f2801f2bee00447b38f01223a03148174011809e136426d8115003e57dc00180370956004487d8f611ebe3d8c7a292190dfa0a6a008c4db022a007cafb841903ca00dc11c80111df644540629028802310640f282390aee004413c818c8023136408a801f2bee10640f28037047200443238ef900ea409a008c6bf0dfa3b3c255866b0d1a230c44e801f2bee10640018b6303c9002e01b8001139602340db86ff062a005c7c880031f82002c11c82a905de004479c805104723b8c2dd85a70072181c45388af115248743c58797113a215c91295d70102031c04d97ad01c2088c0f040398bb2177c7dc80b52bbe004c9d882a48017000418a89cb1f82023400b8f910b76000c4b582270015004601b8001011a074417785a7062a))) (q (ReplayFast.packedGroup 6 0x2aca000c00104d60dd4140926500c5001600386d1001e577c08a80130092001c1fb84db000a0d6400881e5013a003408c80fb01ae005c283804e8023001400e8225068e001c00984db06b201fc1e788190fee0fdc08a80371d9e01040248015083e1064008802b037e1654034952d02ca2b04c2c402b906e43c4b4c834702a21ae418b831d04760b8433681dd258254b413592a900f20abc2ce4013800e1b44aef8115002a00640208025000e045cafb804d0b62596c015802f20b607cc032802d09aa5f0c01f8013008500be06c80b315c23a6c0028153013100ae003965b022a005400c8041004a01a4afb804d0b624b0413584190056416c0f985572b0e02fa015c007022e045406c80b3021a065c0154025800a002c05540138a0e0112003c6db001e004c0178015000e05b45278024800f00540178013000e0882017c013005e0df41c1801914ba08f4018816d1b8e551c609808f0f9a1ce435983e72afe0512018c031011e010400a8383005e004c08a80371d9e0004005805b04c61afc5484031802a0e0c52e8041003200bc0098115006e3b3c000805b0072070c0008ecf12d609ac018803320a63bf4a718ed880b700647648fc11e723ed4038907880732a4434296d30d0e024a019c6bf00c25b4a018cef3203e43a40548fb4805f577c009c02f011e00c400a8013217100c61be8949013900be00a802f139600960208019022a007c60290bb084a0094037806900b642e413e8299041100be00a84ab022a00dc1be8383063e09ac00c804114ba00c40358073005e1afc01b87810dfe02442cd402f9d9e43a47b18efd205600e41f6802f00ce00cc41140739e024474817821321d901ae1be8115000a20dc26d87cd049e038c6894031802a0454020800b003202ac002402b821a098c0599045006234cc040878d114a566c015401380260eac00e406392d62e34528917f10a100ee01d805e804f0acc013403d807a009a02ec2ab0be9015615580b080a30aac05c40458556028a021c2ab013d00fe155809a80774dbc013402d8586009a003c00702ae0012015d04d05ba467a014c3310006008e002803b16fa008c16d96ca804700a4011803b28a6004a014c029004600ec01f801506fe4ba44ce402996fa0014b65803b2822009c5be80d100561d3c011800503b600fc01681b511f223ec06d82eb0a6e2794014402da8a600ea015c03f00762e7c00280231586514cb654023807e2e0c01d80d1014e2df40dd890112064f5c016802300562d9201dc015000a00741ae80a7003a00fc06881bb17062df406e80f31aa200ec68f403f822e292a01accd3004d00ae0bf802797be310c0138b3b214e00741648bdf00aa06b416b8117006a11c401f8a010a6e00ac4f28a0128362f92015c117006a009c59d86ab06ea586c369812d004e2cec8f8823d005500fe06a8014806b2f940d68055178200fc5ec8545256e220c463803507464ea201acbc10dbe00d400a8bd523a900fe5e08c43006a00fc00e86a907464ea429b853b17ba032c3979744807f00fc2318a20807f141c0024035800a00d401f8c03006a00fc0218bc1004e2cec08a8c0102922ee4047801500d20b8c567828b2cfe0e9499095e48087009c59d903f180500fe6218027214e2cea01ac6f9004e2cec01a823100864ba4a58803e808708c40138b3b2962310a01ac035002500fe0138b3b06e22eba01acbc1006a2f7c0168471035900d60138b3b012e017403a808d18860ddc97480831eee11c402a402784d62f7c0d68b3b000a14445f180350026009c16d8043002900d616f802780aa003c08a8037003a06b41148b3b0eba00fc5ef8471010a017c01a8be31a3a009c0f7403597be11c40228a010a8a14ec5ec8bdd000a00d4231404586ce001201fcbe517be045c621403b801e015c01d8a070a222e0435482c50812483411a80888077003c01f964d003a3cac08a8063140200ec12e8a4a807f06ec1a3801d05ae11c450081e50076589424887392e02017a01dc08f0a7d00d635480ae805b5a4c00a4023a8222d9200ac1892fde045c00a8c251872014401197a9187d008e016807300a200546128dad103622e440e879f016e30e43ad943b0bfe061c43f947d004601dc520402d868e00b400ac015187200ec5208035214e59ea01ac015148200d40288c39016e2d642888ff7187a305c3b4837300f500ee01a80511872045495d823100d20a2c95f803b0fbd00d600a803518722ecc08b8c3d0a22285200ac06b001e30e411580510eb602dc08a80370bfa01cc1dd862301c2021c022854927ae00fca1c821b1102223493e80bd01764a3c47f88fd0346239c00a89fe810f514cbf7404580a201cc311806b001e2abc02287df04f6239a039c035175501aebf6807280970064144404580a230e401dc889256e14dc5e895c90dd20b1a01ac0350a6e045401d808f2b921ba438997ee807700d45e880350caa2ec461c97ef010e001201ac1151872014401d8c2527524adc446881f006a01140508c2500a22d34093806a807700ec16d97ee808b00ec00780b703ca045c61e80e500bd00d601d8051016e30e43b88c2505ae28041a380348077303c61c8051256e223440f80b70076309416b8a0106a20d4c0229095022a01a41498c1a808b30f408b8a408077011401d8c3f022e0dfcbd8403b808a) (q (ReplayFast.packedGroup 4 0x8c4a29804900d2000c0b2803d01e2136c0b380eb23fe45940c280510139000e011837f25824a9c00183370b164d040e3811e800b0064003800500021b4416d876906ee5a6401194590282000a002c00700020014006804b2f62012411f95a925a651640b68e79027e002400f84250b8e520c0d891e722d2189c58d8b608013001c0028001001a4b4c0a195a90096007c214823f0076009c21e83d2800b001c0008115001a39e400487650016231400287148013003408a8281047e001c0248169028604fcad4816d00d20024b5a84dd084a2d040e4856308163d6a004c11500d200341408041000e01240b481432b5205b426d8b412b66502c004800f07d20f5410a400f8832006ca89400d800e012401181690006050c504951280170a0413b8034800f045400a80190082003c012400580ba01a2000c0070da20014005800100325ad406384248003003c00580010092001400c96b50392003422c808f008d003608a8001000a001c35c800b002a0064b5a8425050201240e48459081a011c0b2878100fa1652005c0070002596c02480050046015c00783790006109419b934104e6050c10c804702fa05940a24001801e000400c82cc8003003c00280c3001e010408a8037000e001400a84e709c6002c000802306f2000c014885100b2) (ReplayFast.packedGroup 2 0x64000800525d2001c00280010006514c9a3873100a61bdcaa3825a80070004003800504620454a29804900d2000c1b893470e660594010803d00125ad4212800b0812017a005c16500da02b40ef84a900a900260028001022a4d1c3998007040e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37315 : (runProg 6 (evenMask 217) (s37315,get4 s37315 0) p37315).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h76 h82 h86 h88 h90 h94 h100 h102 h108 h112 h116 h122
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s37315 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,Z7159,(R u1 Z3 1)⟩,⟨(R u15 Z741 15),(R Z4924 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1787 u36 36),(R Z5504 u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2775 u22 22),(R Z6374 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z165 u36 36),Z3758,(R Z7409 u88 88),(R Z165 u36 36)⟩,⟨(R u82 Z998 82),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u100 Z2075 100),Z5657,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2976,(R Z6591 u116 116),Z2976,Z2976⟩⟩,⟨⟨Z359,(R (R Z4217 u38 38) u102 102),(R (R Z7545 u88 88) u122 122),Z359⟩,⟨(R Z1287 u81 81),(R Z5144 u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u44 Z2245 44),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3196,(R (R Z6805 u88 88) u122 122),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z531 15),(R Z4819 u90 90),(R Z7697 u94 94),(R u15 Z531 15)⟩,⟨(R Z1445 u76 76),(R (R Z5283 u38 38) u102 102),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2511 49),(R Z6058 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3328,Z7018,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3620,(R Z7311 u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z762 15),(R Z4960 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z5529 u90 90),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R u63 Z2814 63),(R Z6406 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3797,(R Z7471 u116 116),(R u1 Z211 1)⟩,⟨(R Z1075 u81 81),(R (R Z5051 u76 76) u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2125,Z5697,Z2125,Z2125⟩,⟨(R u63 Z3036 63),(R Z6670 u122 122),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z394,(R Z4733 u76 76),(R Z7567 u94 94),Z394⟩,⟨Z1343,Z5176,Z1343,Z1343⟩,⟨Z2321,Z5835,Z2321,Z2321⟩,⟨(R u63 Z3233 63),Z6844,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z618,(R (R Z4850 u38 38) u102 102),Z7741,Z618⟩,⟨Z1503,Z5310,Z1503,Z1503⟩,⟨(R u49 Z2542 49),Z6118,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3399,(R Z7068 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3666,(R Z7342 u122 122),(R u65 Z65 65)⟩,⟨(R u86 (R u82 Z909 82) 86),(R (R Z4978 u76 76) u90 90),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R Z1919 u102 102),(R (R Z5562 u90 90) u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2862,Z6467,Z2862,Z2862⟩⟩,⟨⟨(R Z269 u38 38),Z3842,(R Z7505 u88 88),(R Z269 u38 38)⟩,⟨(R Z1179 u88 88),Z5071,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2147 44),Z5732,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3086,(R Z6720 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z440 65),Z4757,(R (R Z7631 u116 116) u122 122),(R u65 Z440 65)⟩,⟨Z1390,Z5217,Z1390,Z1390⟩,⟨Z2355,(R Z5863 u112 112),Z2355,Z2355⟩,⟨(R u127 Z3258 127),Z6899,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z669,Z4881,Z7819,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5445 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),Z6242,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3465,(R (R Z7092 u88 88) u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3703,Z7381,(R u65 Z116 65)⟩,⟨(R Z964 u81 81),(R Z5001 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2025,Z5607,Z2025,Z2025⟩,⟨(R (R Z2908 u88 88) u116 116),Z6538,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z308 15),Z3880,(R Z7523 u88 88),(R u15 Z308 15)⟩,⟨Z1235,(R (R Z5111 u90 90) u112 112),Z1235,Z1235⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z5790 u38 38) u102 102),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u63 Z3139 63),(R Z6776 u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z484,Z4782,(R Z7666 u122 122),Z484⟩,⟨Z1408,Z5246,Z1408,Z1408⟩,⟨(R Z2397 u112 112),Z5995,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3291 127),(R Z6955 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z706,Z4903,Z706,Z706⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5478 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),Z6310,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3543,(R Z7122 u94 94),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R Z7169 u122 122),(R u1 Z7 1)⟩,⟨(R u79 Z745 79),(R Z4930 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1796 100),Z5508,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6386 u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u100 Z174 100),Z3762,Z7427,(R u100 Z174 100)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5033 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2105,Z5661,Z2105,Z2105⟩,⟨Z2983,(R Z6618 u116 116),Z2983,Z2983⟩⟩,⟨⟨Z366,Z4359,(R Z7550 u88 88),Z366⟩,⟨Z1294,(R (R Z5157 u38 38) u102 102),Z1294,Z1294⟩,⟨(R u44 Z2252 44),(R (R (R Z5811 u38 38) u102 102) u112 112),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3200,(R Z6818 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z556 79),Z4827,(R Z7714 u94 94),(R u79 Z556 79)⟩,⟨Z1455,(R Z5294 u112 112),Z1455,Z1455⟩,⟨(R u49 Z2524 49),Z6078,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3355,(R Z7033 u122 122),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R Z7316 u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z766 15),(R Z4965 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R Z5538 u90 90) u112 112),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u127 Z2834 127),Z6415,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3811,(R Z7489 u88 88),(R u65 Z226 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R Z5055 u76 76),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2135,Z5706,Z2135,Z2135⟩,⟨(R u127 Z3050 127),Z6695,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4738 u76 76),(R Z7577 u122 122),(R Z402 u88 88)⟩,⟨Z1362,Z5181,Z1362,Z1362⟩,⟨Z2329,(R Z5847 u112 112),Z2329,Z2329⟩,⟨(R u63 Z3239 63),(R Z6866 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4856,Z7752,(R u15 Z630 15)⟩,⟨Z1510,(R Z5420 u90 90),Z1510,Z1510⟩,⟨(R u49 Z2547 49),Z6131,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3420,(R Z7079 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3684,(R Z7349 u94 94),(R u82 (R u65 Z69 65) 82)⟩,⟨Z935,(R (R Z4987 u76 76) u112 112),Z935,Z935⟩,⟨Z1977,(R (R Z5573 u90 90) u112 112),Z1977,Z1977⟩,⟨Z2872,(R Z6490 u122 122),Z2872,Z2872⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3848,(R Z7510 u88 88),(R (R Z273 u22 22) u38 38)⟩,⟨Z1189,Z5091,Z1189,Z1189⟩,⟨(R u44 Z2151 44),Z5737,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3093,(R Z6734 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z449 65),(R Z4764 u112 112),(R Z7636 u94 94),(R u65 Z449 65)⟩,⟨Z1395,Z5221,Z1395,Z1395⟩,⟨Z2364,Z5872,Z2364,Z2364⟩,⟨(R u127 Z3263 127),Z6925,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z685,Z4888,(R Z7829 u122 122),Z685⟩,⟨Z1627,(R (R Z5455 u38 38) u102 102),Z1627,Z1627⟩,⟨(R Z2645 u116 116),Z6255,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3501,(R Z7096 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3727,Z7393,(R u65 Z127 65)⟩,⟨(R Z969 u81 81),(R Z5006 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2030,(R (R Z5622 u38 38) u102 102),Z2030,Z2030⟩,⟨Z2912,Z6546,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z331 79),Z3885,(R (R Z7528 u88 88) u116 116),(R u79 Z331 79)⟩,⟨Z1248,(R (R Z5118 u38 38) u102 102),Z1248,Z1248⟩,⟨Z2189,(R (R Z5794 u38 38) u102 102),Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R Z6782 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4801,(R Z7675 u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨Z1412,(R (R Z5259 u38 38) u102 102),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6015,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3297 127),(R Z6970 u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z715,(R Z4908 u76 76),Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5486,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2731 113),(R Z6338 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3550,(R (R Z7127 u94 94) u122 122),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3598,(R Z7293 u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z751 79),(R Z4935 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1800 100),(R (R Z5517 u90 90) u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2790,(R (R Z6392 u88 88) u116 116),Z2790,Z2790⟩⟩,⟨⟨(R u100 Z183 100),Z3767,Z7445,(R u100 Z183 100)⟩,⟨(R Z1048 u22 22),(R Z5040 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2110,(R (R (R Z5676 u38 38) u102 102) u112 112),Z2110,Z2110⟩,⟨Z2988,Z6638,Z2988,Z2988⟩⟩,⟨⟨Z377,(R (R Z4593 u38 38) u102 102),(R Z7555 u88 88),Z377⟩,⟨Z1301,(R (R (R Z5161 u38 38) u102 102) u112 112),Z1301,Z1301⟩,⟨(R u44 Z2261 44),(R (R Z5815 u38 38) u102 102),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3217,(R Z6828 u122 122),Z3217,Z3217⟩⟩,⟨⟨(R u44 Z574 44),Z4835,(R Z7719 u94 94),(R u44 Z574 44)⟩,⟨Z1470,Z5300,Z1470,Z1470⟩,⟨(R u113 Z2530 113),(R Z6091 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3373,(R Z7054 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,Z7322,(R u1 Z37 1)⟩,⟨(R u79 Z787 79),(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1894 u38 38),(R (R (R Z5551 u38 38) u90 90) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2846 127),(R Z6445 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3817,(R Z7497 u88 88),(R u65 Z237 65)⟩,⟨Z1136,Z5060,Z1136,Z1136⟩,⟨(R u44 Z2139 44),(R (R Z5719 u38 38) u102 102),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3061 127),(R Z6703 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,(R Z4744 u76 76),(R (R Z7585 u94 94) u116 116),Z406⟩,⟨Z1369,Z5190,Z1369,Z1369⟩,⟨Z2344,Z5852,Z2344,Z2344⟩,⟨(R u127 Z3249 127),(R Z6873 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4869 u38 38) u102 102),(R Z7763 u116 116),(R u79 Z646 79)⟩,⟨Z1519,(R Z5428 u90 90),Z1519,Z1519⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6158 u116 116),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3451,(R Z7083 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,Z7354,(R u1 Z91 1)⟩,⟨Z943,(R Z4991 u76 76),Z943,Z943⟩,⟨Z2004,(R Z5578 u90 90),Z2004,Z2004⟩,⟨Z2882,(R Z6507 u94 94),Z2882,Z2882⟩⟩,⟨⟨Z284,Z3864,(R (R Z7514 u88 88) u94 94),Z284⟩,⟨Z1199,Z5099,Z1199,Z1199⟩,⟨Z2155,Z5742,Z2155,Z2155⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z6744,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z459,Z4769,(R Z7641 u94 94),Z459⟩,⟨Z1400,(R (R (R Z5226 u38 38) u90 90) u102 102),Z1400,Z1400⟩,⟨(R Z2373 u38 38),Z5966,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3267 63),Z6936,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z691,Z4893,(R Z7839 u122 122),Z691⟩,⟨(R (R Z1653 u88 88) u94 94),Z5461,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R Z2670 u36 36),Z6286,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3519,Z7108,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z139,Z3733,(R Z7399 u88 88),Z139⟩,⟨Z977,(R Z5010 u76 76),Z977,Z977⟩,⟨Z2050,(R Z5643 u112 112),Z2050,Z2050⟩,⟨(R u49 Z2932 49),(R Z6559 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4067 u76 76) u90 90),(R Z7533 u88 88),(R u79 Z341 79)⟩,⟨Z1273,Z5131,Z1273,Z1273⟩,⟨Z2229,(R (R Z5799 u38 38) u102 102),Z2229,Z2229⟩,⟨(R u127 Z3164 127),(R (R Z6795 u88 88) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4807,(R Z7685 u116 116),(R Z510 u90 90)⟩,⟨Z1425,Z5266,Z1425,Z1425⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6026 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,(R Z6981 u122 122),Z3318,Z3318⟩⟩,⟨⟨(R Z721 u94 94),(R Z4914 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5491,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2739 113),(R Z6350 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3560,Z7135,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R Z7307 u88 88),(R u65 Z20 65)⟩,⟨Z758,(R Z4955 u76 76),Z758,Z758⟩,⟨(R u100 Z1845 100),(R Z5521 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2800 u102 102),(R (R Z6398 u88 88) u122 122),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z195 1),Z3774,Z7462,(R u1 Z195 1)⟩,⟨(R u86 Z1057 86),(R Z5045 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2116,(R Z5689 u112 112),Z2116,Z2116⟩,⟨Z3018,Z6647,Z3018,Z3018⟩⟩,⟨⟨Z383,(R (R Z4613 u38 38) u102 102),(R (R Z7563 u88 88) u122 122),Z383⟩,⟨(R Z1310 u18 18),(R Z5168 u112 112),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2295,(R Z5824 u112 112),Z2295,Z2295⟩,⟨(R Z3227 u94 94),(R (R Z6836 u94 94) u116 116),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4845 u112 112),(R (R Z7729 u94 94) u122 122),(R u44 Z581 44)⟩,⟨(R Z1496 u94 94),Z5306,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2535 113),(R Z6099 u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3380,Z7061,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,Z7333,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4974 u76 76) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,(R (R (R (R Z5555 u38 38) u90 90) u102 102) u112 112),Z1912,Z1912⟩,⟨(R u127 Z2852 127),(R Z6451 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z247,Z3829,(R (R Z7501 u88 88) u94 94),Z247⟩,⟨Z1167,Z5066,Z1167,Z1167⟩,⟨Z2143,(R (R Z5723 u38 38) u102 102),Z2143,Z2143⟩,⟨Z3071,(R Z6711 u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z424 1),(R Z4749 u76 76),Z7614,(R u1 Z424 1)⟩,⟨Z1376,Z5211,Z1376,Z1376⟩,⟨Z2349,(R Z5859 u112 112),Z2349,Z2349⟩,⟨(R u127 Z3253 127),(R Z6887 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4873 u38 38) u102 102),(R (R Z7767 u116 116) u122 122),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5439 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6166 u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,(R Z7087 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3696,Z7360,(R u1 Z102 1)⟩,⟨Z951,(R Z4996 u76 76),Z951,Z951⟩,⟨Z2010,(R (R Z5589 u38 38) u102 102),Z2010,Z2010⟩,⟨Z2888,(R Z6526 u94 94),Z2888,Z2888⟩⟩,⟨⟨(R Z295 u102 102),Z3874,(R (R (R Z7519 u88 88) u94 94) u116 116),(R Z295 u102 102)⟩,⟨(R Z1203 u22 22),(R Z5103 u90 90),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2171,Z5750,Z2171,Z2171⟩,⟨(R u63 Z3125 63),(R Z6765 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z478,Z4777,(R Z7649 u116 116),Z478⟩,⟨Z1404,(R Z5234 u90 90),Z1404,Z1404⟩,⟨Z2384,(R Z5986 u94 94),Z2384,Z2384⟩,⟨(R u63 Z3271 63),(R Z6949 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z695,(R Z4899 u112 112),(R (R Z7850 u116 116) u122 122),Z695⟩,⟨(R Z1657 u88 88),(R (R Z5474 u38 38) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2700,Z6298,Z2700,Z2700⟩,⟨Z3525,(R Z7118 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z153,Z3745,(R Z7403 u88 88),Z153⟩,⟨Z987,(R (R (R Z5023 u38 38) u76 76) u102 102),Z987,Z987⟩,⟨(R Z2055 u36 36),Z5652,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2956 113),(R Z6567 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z349,Z4121,(R (R Z7538 u88 88) u122 122),Z349⟩,⟨(R (R Z1282 u81 81) u90 90),Z5137,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2238 u108 108),(R (R (R Z5803 u38 38) u102 102) u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3177,(R Z6800 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z517 15),(R Z4813 u90 90),(R Z7693 u94 94),(R u15 Z517 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5279 u38 38) u102 102),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u44 Z2471 44),Z6038,(R u44 Z2471 44),(R u44 Z2471 44)⟩,⟨Z3322,(R (R Z6991 u94 94) u122 122),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z730 15),(R Z4919 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1753 100),Z5496,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2750,(R (R Z6358 u88 88) u94 94),Z2750,Z2750⟩,⟨Z3569,(R Z7151 u122 122),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R Z7162 u122 122),(R u1 Z4 1)⟩,⟨(R u79 Z742 79),(R Z4925 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1788 u36 36),(R Z5505 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6375 u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R Z166 u36 36),Z3759,(R (R Z7410 u88 88) u122 122),(R Z166 u36 36)⟩,⟨(R u82 Z999 82),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z2080 u102 102) u112 112),Z5658,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2977,Z6595,Z2977,Z2977⟩⟩,⟨⟨Z360,(R (R Z4219 u38 38) u102 102),(R Z7546 u88 88),Z360⟩,⟨Z1289,Z5145,Z1289,Z1289⟩,⟨(R u44 Z2246 44),(R (R Z5808 u38 38) u102 102),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3197,(R Z6807 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4822 u90 90) u112 112),(R Z7701 u94 94),(R u79 Z550 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5284 u38 38) u102 102),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2514 49),Z6062,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3351,(R Z7019 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3632,(R Z7312 u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z763 15),(R (R Z4962 u76 76) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z5531 u90 90),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u63 Z2815 63),(R Z6407 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3799,Z7472,(R u1 Z213 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z5052 u76 76) u112 112),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2128,(R Z5698 u112 112),Z2128,Z2128⟩,⟨(R u63 Z3037 63),(R Z6671 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z397,(R Z4734 u76 76),Z7568,Z397⟩,⟨Z1349,Z5177,Z1349,Z1349⟩,⟨Z2326,(R Z5839 u112 112),Z2326,Z2326⟩,⟨(R u63 Z3234 63),(R Z6845 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4852,Z7746,(R u15 Z619 15)⟩,⟨Z1504,Z5311,Z1504,Z1504⟩,⟨(R u49 Z2543 49),Z6122,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3412,(R Z7071 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3668,(R Z7343 u94 94),(R u65 Z66 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z4980 u76 76),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R Z1920 u102 102),(R (R Z5568 u90 90) u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2863,Z6478,Z2863,Z2863⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3843,(R Z7506 u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),Z5072,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2148 44),(R Z5734 u112 112),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u44 Z3087 44),Z6727,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4759 u38 38) u102 102),(R Z7632 u122 122),(R u65 Z441 65)⟩,⟨Z1392,(R Z5218 u112 112),Z1392,Z1392⟩,⟨Z2358,(R Z5869 u112 112),Z2358,Z2358⟩,⟨(R u127 Z3259 127),(R Z6900 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z671,(R Z4885 u112 112),(R Z7820 u116 116),Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5450 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),Z6246,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3467,(R Z7093 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R Z7382 u122 122),(R u65 Z117 65)⟩,⟨(R Z965 u81 81),(R (R (R Z5003 u38 38) u76 76) u102 102),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2027,(R (R Z5618 u38 38) u102 102),Z2027,Z2027⟩,⟨(R Z2909 u88 88),Z6539,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 Z309 15),Z3881,(R Z7524 u88 88),(R u15 Z309 15)⟩,⟨Z1236,(R Z5112 u90 90),Z1236,Z1236⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z5791 u38 38) u102 102),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u63 Z3140 63),Z6777,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z485,Z4783,(R Z7670 u116 116),Z485⟩,⟨Z1409,Z5247,Z1409,Z1409⟩,⟨(R (R Z2398 u102 102) u112 112),Z6003,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3292 127),(R (R Z6956 u88 88) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z708,(R Z4904 u76 76),Z708,Z708⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5479 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2713 49),Z6311,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3545,(R Z7124 u94 94),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3593,(R Z7170 u116 116),(R u1 Z8 1)⟩,⟨(R u79 Z747 79),(R Z4931 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1797 100),(R Z5509 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2781,(R Z6387 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u100 Z177 100),Z3763,(R Z7434 u94 94),(R u100 Z177 100)⟩,⟨Z1023,(R Z5034 u76 76),Z1023,Z1023⟩,⟨Z2107,Z5662,Z2107,Z2107⟩,⟨Z2984,(R Z6619 u116 116),Z2984,Z2984⟩⟩,⟨⟨Z369,(R Z4419 u90 90),(R (R Z7551 u88 88) u122 122),Z369⟩,⟨Z1295,(R (R Z5158 u38 38) u102 102),Z1295,Z1295⟩,⟨(R u44 Z2254 44),(R (R (R Z5812 u38 38) u102 102) u112 112),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3201,Z6819,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4829 u38 38) u102 102),(R (R Z7715 u94 94) u116 116),(R u79 Z557 79)⟩,⟨Z1456,Z5295,Z1456,Z1456⟩,⟨(R u113 Z2525 113),Z6079,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3357,(R Z7034 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3639,(R (R Z7317 u88 88) u116 116),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z767 15),(R (R Z4966 u76 76) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,(R Z5539 u90 90),Z1871,Z1871⟩,⟨(R u127 Z2837 127),Z6434,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3813,(R (R Z7490 u88 88) u94 94),(R u65 Z227 65)⟩,⟨Z1129,(R Z5056 u76 76),Z1129,Z1129⟩,⟨Z2136,Z5707,Z2136,Z2136⟩,⟨(R u127 Z3051 127),(R Z6698 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4739 u76 76),(R Z7578 u94 94),(R Z403 u88 88)⟩,⟨Z1363,(R Z5187 u112 112),Z1363,Z1363⟩,⟨Z2339,(R Z5849 u112 112),Z2339,Z2339⟩,⟨(R u63 Z3241 63),Z6867,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4857,Z7755,(R u15 Z632 15)⟩,⟨Z1512,(R (R (R Z5422 u38 38) u90 90) u102 102),Z1512,Z1512⟩,⟨(R u49 Z2549 49),Z6135,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3432,Z7080,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3686,(R (R Z7350 u94 94) u116 116),(R u65 Z70 65)⟩,⟨Z939,(R Z4988 u76 76),Z939,Z939⟩,⟨Z2001,(R Z5574 u90 90),Z2001,Z2001⟩,⟨Z2875,(R Z6491 u122 122),Z2875,Z2875⟩⟩,⟨⟨Z275,Z3854,(R (R Z7511 u88 88) u122 122),Z275⟩,⟨Z1190,(R (R Z5093 u38 38) u102 102),Z1190,Z1190⟩,⟨(R u44 Z2152 44),(R Z5739 u112 112),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),Z6736,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z450 65),Z4765,(R Z7637 u94 94),(R u65 Z450 65)⟩,⟨Z1397,(R Z5222 u90 90),Z1397,Z1397⟩,⟨Z2367,Z5954,Z2367,Z2367⟩,⟨Z3264,(R Z6929 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z688,(R Z4890 u112 112),(R Z7830 u116 116),Z688⟩,⟨Z1629,Z5457,Z1629,Z1629⟩,⟨Z2665,Z6259,Z2665,Z2665⟩,⟨Z3505,Z7100,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,(R Z7395 u116 116),(R u65 Z128 65)⟩,⟨Z970,(R Z5007 u76 76),Z970,Z970⟩,⟨Z2038,(R (R Z5623 u38 38) u102 102),Z2038,Z2038⟩,⟨(R u49 Z2920 49),Z6547,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3886,(R Z7529 u88 88),(R u79 Z334 79)⟩,⟨Z1257,(R Z5123 u112 112),Z1257,Z1257⟩,⟨(R u44 Z2191 44),(R (R Z5796 u38 38) u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3154 127),(R Z6790 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4802,(R Z7677 u122 122),(R Z507 u76 76)⟩,⟨Z1413,Z5261,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6019 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3299 127),(R Z6971 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4909 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1712,Z5487,Z1712,Z1712⟩,⟨(R u113 Z2732 113),Z6342,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3551,Z7131,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,Z7297,(R u1 Z15 1)⟩,⟨(R u79 Z752 79),(R Z4936 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1808,(R Z5518 u90 90),Z1808,Z1808⟩,⟨(R u86 Z2792 86),(R Z6393 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u100 Z186 100),Z3769,Z7446,(R u100 Z186 100)⟩,⟨(R u86 Z1051 86),(R Z5041 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2112,(R (R Z5677 u38 38) u102 102),Z2112,Z2112⟩,⟨Z2989,Z6639,Z2989,Z2989⟩⟩,⟨⟨Z378,(R (R Z4595 u38 38) u102 102),(R (R Z7556 u88 88) u122 122),Z378⟩,⟨Z1304,(R (R Z5162 u38 38) u102 102),Z1304,Z1304⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R Z5816 u38 38) u102 102),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R Z3224 u122 122),(R Z6829 u94 94),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z576,Z4836,(R (R Z7720 u94 94) u116 116),Z576⟩,⟨Z1471,Z5301,Z1471,Z1471⟩,⟨(R u113 Z2531 113),Z6094,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,Z7056,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R Z7329 u116 116),(R u1 Z39 1)⟩,⟨(R u79 Z792 79),(R (R Z4971 u76 76) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1896 u38 38),(R (R (R Z5552 u38 38) u90 90) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2847 127),(R Z6446 u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3823,(R (R Z7498 u88 88) u116 116),(R u65 Z238 65)⟩,⟨Z1150,Z5061,Z1150,Z1150⟩,⟨(R u44 Z2140 44),(R (R Z5720 u38 38) u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3062 127),(R (R Z6706 u116 116) u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4745 u76 76),(R (R Z7587 u94 94) u122 122),(R u1 Z414 1)⟩,⟨Z1370,Z5191,Z1370,Z1370⟩,⟨Z2345,(R Z5853 u112 112),Z2345,Z2345⟩,⟨(R u127 Z3250 127),(R Z6880 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4870 u38 38) u102 102),Z7764,(R u79 Z647 79)⟩,⟨(R Z1525 u22 22),(R Z5430 u90 90),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2594,(R Z6159 u116 116),Z2594,Z2594⟩,⟨Z3452,(R (R Z7084 u88 88) u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,Z7355,(R u1 Z92 1)⟩,⟨Z948,(R (R (R Z4993 u38 38) u76 76) u102 102),Z948,Z948⟩,⟨Z2006,(R (R Z5581 u90 90) u112 112),Z2006,Z2006⟩,⟨Z2883,(R Z6510 u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u86 Z285 86),Z3866,(R (R Z7515 u88 88) u94 94),(R u86 Z285 86)⟩,⟨Z1200,Z5100,Z1200,Z1200⟩,⟨Z2156,(R Z5747 u112 112),Z2156,Z2156⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6745 u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z471,(R Z4770 u90 90),(R (R Z7642 u94 94) u122 122),Z471⟩,⟨Z1401,(R Z5228 u90 90),Z1401,Z1401⟩,⟨(R Z2374 u38 38),(R Z5974 u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3268 63),(R Z6946 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z692,(R Z4894 u112 112),(R Z7840 u116 116),Z692⟩,⟨(R (R Z1654 u88 88) u94 94),Z5462,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R Z2671 u36 36),(R Z6290 u122 122),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3521,Z7111,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3735,(R (R Z7400 u88 88) u94 94),Z141⟩,⟨Z978,(R Z5011 u76 76),Z978,Z978⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5647 u112 112),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2952 113),Z6562,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4085 u38 38) u76 76) u102 102),(R Z7535 u88 88),(R u79 Z343 79)⟩,⟨Z1274,(R Z5134 u112 112),Z1274,Z1274⟩,⟨Z2230,(R (R Z5800 u38 38) u102 102),Z2230,Z2230⟩,⟨(R u127 Z3165 127),(R Z6796 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4809 u112 112),(R (R Z7686 u116 116) u122 122),(R (R Z511 u76 76) u90 90)⟩,⟨Z1427,Z5267,Z1427,Z1427⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6027 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3319,(R Z6985 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R Z722 u94 94),(R Z4915 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1736 u36 36),Z5492,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6353 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3563,(R Z7136 u122 122),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R Z7308 u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z759 15),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1848 100),(R (R (R Z5523 u38 38) u90 90) u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2806,(R (R Z6399 u88 88) u122 122),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z199 1),Z3793,Z7464,(R u1 Z199 1)⟩,⟨(R u86 Z1058 86),(R Z5046 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2119,Z5692,Z2119,Z2119⟩,⟨(R u63 Z3024 63),Z6659,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z386,(R (R Z4615 u38 38) u102 102),(R (R Z7564 u88 88) u116 116),Z386⟩,⟨Z1311,Z5169,Z1311,Z1311⟩,⟨Z2300,(R Z5828 u112 112),Z2300,Z2300⟩,⟨(R (R Z3228 u94 94) u122 122),(R Z6837 u94 94),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u44 Z583 44),Z4846,(R (R Z7730 u94 94) u116 116),(R u44 Z583 44)⟩,⟨(R Z1497 u94 94),(R Z5307 u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2537 113),Z6106,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3392,(R Z7065 u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,Z7336,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4975 u76 76) u90 90) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1913,(R (R (R Z5556 u38 38) u90 90) u102 102),Z1913,Z1913⟩,⟨Z2855,Z6454,Z2855,Z2855⟩⟩,⟨⟨Z249,Z3830,(R Z7502 u88 88),Z249⟩,⟨Z1168,Z5068,Z1168,Z1168⟩,⟨Z2144,(R (R Z5724 u38 38) u102 102),Z2144,Z2144⟩,⟨(R u44 Z3079 44),Z6715,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4750 u76 76),(R Z7615 u116 116),(R u1 Z426 1)⟩,⟨Z1382,(R (R Z5213 u38 38) u102 102),Z1382,Z1382⟩,⟨Z2351,Z5860,Z2351,Z2351⟩,⟨(R u127 Z3254 127),Z6889,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4874 u38 38) u102 102),(R Z7768 u122 122),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5440,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),(R Z6167 u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,(R Z7088 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3697,(R Z7361 u122 122),(R u1 Z103 1)⟩,⟨Z952,(R (R Z4998 u76 76) u112 112),Z952,Z952⟩,⟨Z2013,(R (R Z5599 u38 38) u102 102),Z2013,Z2013⟩,⟨Z2899,(R (R Z6530 u94 94) u122 122),Z2899,Z2899⟩⟩,⟨⟨Z300,Z3875,(R (R Z7520 u88 88) u94 94),Z300⟩,⟨(R Z1205 u22 22),(R Z5104 u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2180,Z5751,Z2180,Z2180⟩,⟨(R u63 Z3126 63),Z6767,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z481,Z4778,Z7650,Z481⟩,⟨Z1405,Z5236,Z1405,Z1405⟩,⟨Z2393,(R Z5987 u94 94),Z2393,Z2393⟩,⟨(R u63 Z3272 63),(R Z6950 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z697,(R Z4900 u112 112),(R Z7851 u122 122),Z697⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5475 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2701 49),Z6302,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3536,(R Z7119 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z158,Z3746,(R Z7404 u88 88),Z158⟩,⟨Z988,(R (R (R Z5024 u38 38) u76 76) u102 102),Z988,Z988⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5654 u38 38) u102 102),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2958 113),Z6571,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z353,Z4123,(R Z7539 u88 88),Z353⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5139 u38 38) u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2240 u108 108),(R (R Z5804 u38 38) u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3185,(R Z6802 u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z518 15),(R Z4814 u90 90),(R (R Z7694 u94 94) u116 116),(R u15 Z518 15)⟩,⟨(R Z1442 u90 90),(R (R Z5280 u38 38) u102 102),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2478,Z6042,Z2478,Z2478⟩,⟨Z3324,Z6993,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z731 15),(R Z4920 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1763 u102 102),Z5497,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2753,(R Z6362 u88 88),Z2753,Z2753⟩,⟨Z3572,(R Z7155 u116 116),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3581,(R Z7167 u116 116),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),(R Z4926 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1789 u36 36),Z5506,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6378 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R Z167 u36 36),Z3760,(R Z7422 u122 122),(R Z167 u36 36)⟩,⟨Z1004,(R Z5031 u76 76),Z1004,Z1004⟩,⟨Z2083,(R Z5659 u112 112),Z2083,Z2083⟩,⟨Z2978,(R Z6599 u122 122),Z2978,Z2978⟩⟩,⟨⟨Z364,(R Z4356 u112 112),(R Z7548 u88 88),Z364⟩,⟨Z1291,Z5146,Z1291,Z1291⟩,⟨(R u44 Z2248 44),(R (R Z5809 u38 38) u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3198,(R Z6815 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z551 79),(R Z4823 u90 90),(R Z7708 u94 94),(R u79 Z551 79)⟩,⟨Z1447,Z5290,Z1447,Z1447⟩,⟨(R u49 Z2515 49),Z6063,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,Z7020,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R Z7313 u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z764 15),(R Z4963 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R Z5533 u38 38) u90 90) u102 102),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u63 Z2824 63),Z6410,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,(R Z7486 u116 116),(R u65 Z221 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z5053 u76 76) u112 112),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2133,(R Z5702 u112 112),Z2133,Z2133⟩,⟨(R u127 Z3045 127),(R Z6690 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4736 u76 76),Z7571,(R Z400 u88 88)⟩,⟨Z1350,(R Z5179 u112 112),Z1350,Z1350⟩,⟨Z2327,Z5840,Z2327,Z2327⟩,⟨(R u63 Z3237 63),(R Z6847 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4853,Z7750,(R u15 Z621 15)⟩,⟨Z1506,(R Z5418 u90 90),Z1506,Z1506⟩,⟨(R u49 Z2544 49),(R Z6126 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,Z7072,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3670,(R Z7344 u94 94),(R u82 (R u65 Z67 65) 82)⟩,⟨Z917,(R (R (R Z4982 u38 38) u76 76) u102 102),Z917,Z917⟩,⟨(R Z1922 u102 102),(R Z5569 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2870,(R Z6483 u116 116),Z2870,Z2870⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3845,(R Z7508 u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨Z1187,(R Z5088 u90 90),Z1187,Z1187⟩,⟨(R u44 Z2149 44),Z5735,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3089,(R Z6728 u116 116),Z3089,Z3089⟩⟩,⟨⟨(R u65 Z446 65),Z4760,(R Z7633 u94 94),(R u65 Z446 65)⟩,⟨Z1393,Z5219,Z1393,Z1393⟩,⟨Z2360,(R Z5870 u112 112),Z2360,Z2360⟩,⟨(R u127 Z3260 127),(R Z6918 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z676,Z4886,(R Z7827 u116 116),Z676⟩,⟨Z1606,Z5451,Z1606,Z1606⟩,⟨(R u113 Z2635 113),(R Z6250 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,(R (R Z7094 u88 88) u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3725,Z7386,(R u65 Z118 65)⟩,⟨(R Z966 u81 81),(R Z5004 u76 76),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2028,(R (R Z5619 u38 38) u102 102),Z2028,Z2028⟩,⟨(R (R Z2910 u88 88) u116 116),Z6542,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z320 15),Z3882,(R Z7525 u88 88),(R u15 Z320 15)⟩,⟨Z1241,(R Z5114 u90 90),Z1241,Z1241⟩,⟨(R Z2187 u122 122),(R (R (R Z5792 u38 38) u102 102) u112 112),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3151 127),(R Z6778 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z492,(R Z4799 u90 90),Z7671,Z492⟩,⟨Z1410,(R (R Z5249 u38 38) u102 102),Z1410,Z1410⟩,⟨(R (R Z2400 u102 102) u112 112),Z6007,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3294 127),(R Z6957 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z710,(R Z4906 u76 76),Z710,Z710⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5480 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),Z6326,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3546,(R (R Z7125 u94 94) u116 116),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R (R Z7171 u116 116) u122 122),(R u1 Z9 1)⟩,⟨(R u79 Z748 79),(R (R Z4933 u76 76) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1798 100),(R Z5510 u90 90),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u86 Z2783 86),(R (R Z6390 u88 88) u116 116),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z179,Z3764,(R Z7440 u94 94),Z179⟩,⟨(R Z1044 u22 22),(R (R Z5038 u76 76) u112 112),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2108,(R (R Z5673 u38 38) u102 102),Z2108,Z2108⟩,⟨Z2986,(R Z6627 u122 122),Z2986,Z2986⟩⟩,⟨⟨Z372,(R (R Z4517 u38 38) u102 102),(R Z7553 u88 88),Z372⟩,⟨Z1298,(R (R Z5159 u38 38) u102 102),Z1298,Z1298⟩,⟨(R u44 Z2255 44),(R (R (R Z5813 u38 38) u102 102) u112 112),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3203,Z6822,Z3203,Z3203⟩⟩,⟨⟨(R Z562 u76 76),Z4831,(R Z7716 u94 94),(R Z562 u76 76)⟩,⟨Z1468,Z5296,Z1468,Z1468⟩,⟨(R u113 Z2526 113),Z6087,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3359,(R (R Z7035 u116 116) u122 122),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3641,(R Z7318 u88 88),Z35⟩,⟨(R u15 Z768 15),(R (R Z4967 u76 76) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1892 u38 38),(R Z5540 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2840 127),(R Z6438 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3814,(R Z7491 u88 88),(R u65 Z232 65)⟩,⟨Z1130,Z5058,Z1130,Z1130⟩,⟨(R u44 Z2137 44),(R (R Z5717 u38 38) u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3056 127),(R Z6699 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4740 u76 76),(R Z7581 u94 94),(R Z404 u88 88)⟩,⟨Z1364,(R Z5188 u112 112),Z1364,Z1364⟩,⟨Z2342,Z5850,Z2342,Z2342⟩,⟨(R u63 Z3247 63),(R Z6868 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4858,(R Z7756 u116 116),(R u15 Z634 15)⟩,⟨Z1513,(R Z5424 u90 90),Z1513,Z1513⟩,⟨(R u113 Z2573 113),Z6143,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3434,(R Z7081 u122 122),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3688,(R Z7351 u94 94),(R u82 (R u65 Z71 65) 82)⟩,⟨Z940,(R Z4989 u76 76),Z940,Z940⟩,⟨Z2002,(R Z5576 u90 90),Z2002,Z2002⟩,⟨Z2878,(R Z6494 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u86 Z276 86),Z3860,(R (R Z7512 u88 88) u94 94),(R u86 Z276 86)⟩,⟨Z1191,Z5094,Z1191,Z1191⟩,⟨Z2153,Z5740,Z2153,Z2153⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6737 u94 94),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z452 65),Z4766,(R Z7639 u94 94),(R u65 Z452 65)⟩,⟨Z1398,(R Z5223 u90 90),Z1398,Z1398⟩,⟨(R Z2369 u38 38),Z5955,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3265 63),Z6930,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z689,Z4891,(R (R Z7831 u116 116) u122 122),Z689⟩,⟨Z1630,Z5458,Z1630,Z1630⟩,⟨(R Z2668 u36 36),(R Z6282 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3506,Z7103,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3730,(R (R Z7396 u116 116) u122 122),(R u65 Z129 65)⟩,⟨Z975,(R (R Z5008 u76 76) u112 112),Z975,Z975⟩,⟨Z2039,(R (R Z5624 u38 38) u102 102),Z2039,Z2039⟩,⟨(R u49 Z2921 49),Z6555,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4036 u112 112),(R (R Z7530 u88 88) u122 122),(R u79 Z335 79)⟩,⟨Z1259,Z5127,Z1259,Z1259⟩,⟨(R u44 Z2197 44),(R (R Z5797 u38 38) u102 102),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3162 127),(R Z6793 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4804 u38 38) u102 102),Z7683,(R (R Z508 u76 76) u90 90)⟩,⟨Z1414,(R Z5264 u112 112),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6022,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3316 u112 112),Z6975,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z719,(R Z4910 u76 76),Z719,Z719⟩,⟨(R (R Z1733 u36 36) u38 38),Z5488,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2733 113),(R Z6346 u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3553,Z7133,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R Z7304 u116 116),(R u1 Z18 1)⟩,⟨(R u79 Z754 79),(R (R Z4952 u76 76) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1811,(R Z5519 u90 90),Z1811,Z1811⟩,⟨(R u86 Z2794 86),(R Z6394 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R Z188 u76 76),Z3771,(R Z7450 u116 116),(R Z188 u76 76)⟩,⟨(R u86 Z1052 86),(R (R Z5043 u76 76) u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2113,(R (R Z5678 u38 38) u102 102),Z2113,Z2113⟩,⟨Z2990,(R Z6642 u116 116),Z2990,Z2990⟩⟩,⟨⟨Z379,(R (R Z4600 u38 38) u102 102),(R (R Z7561 u88 88) u116 116),Z379⟩,⟨Z1307,(R (R Z5163 u38 38) u102 102),Z1307,Z1307⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z5819 u112 112),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R (R Z3225 u94 94) u122 122),(R Z6832 u94 94),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨Z579,(R (R Z4840 u38 38) u102 102),(R (R Z7727 u94 94) u116 116),Z579⟩,⟨(R Z1494 u94 94),Z5302,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2532 113),Z6095,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3376,(R Z7057 u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,(R Z7331 u122 122),(R u1 Z40 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z4972 u76 76) u90 90),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1897,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1897,Z1897⟩,⟨(R u127 Z2849 127),(R Z6447 u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3826,(R Z7499 u88 88),(R u65 Z239 65)⟩,⟨Z1153,Z5062,Z1153,Z1153⟩,⟨Z2141,(R (R (R Z5721 u38 38) u102 102) u112 112),Z2141,Z2141⟩,⟨(R u127 Z3063 127),(R (R Z6707 u116 116) u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4747 u76 76) u112 112),(R Z7596 u122 122),(R u1 Z415 1)⟩,⟨Z1371,Z5192,Z1371,Z1371⟩,⟨Z2347,(R Z5857 u112 112),Z2347,Z2347⟩,⟨(R u127 Z3251 127),(R Z6881 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4871 u38 38) u102 102),(R Z7765 u122 122),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5431,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2595 49),Z6162,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3454,(R Z7085 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3692,Z7356,(R u1 Z100 1)⟩,⟨Z949,(R Z4994 u76 76),Z949,Z949⟩,⟨Z2007,(R (R Z5583 u90 90) u112 112),Z2007,Z2007⟩,⟨Z2884,(R Z6518 u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u86 Z287 86),Z3868,(R (R Z7516 u88 88) u94 94),(R u86 Z287 86)⟩,⟨Z1201,Z5101,Z1201,Z1201⟩,⟨Z2167,(R Z5748 u112 112),Z2167,Z2167⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z6747 u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z472,Z4773,Z7645,Z472⟩,⟨Z1402,(R (R Z5231 u90 90) u112 112),Z1402,Z1402⟩,⟨Z2380,(R Z5975 u88 88),Z2380,Z2380⟩,⟨(R u63 Z3269 63),(R Z6947 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z693,Z4895,(R (R Z7841 u116 116) u122 122),Z693⟩,⟨(R Z1655 u94 94),Z5463,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2672 u36 36),(R Z6291 u122 122),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3522,(R Z7115 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z147,Z3739,(R Z7401 u88 88),Z147⟩,⟨Z979,(R (R (R Z5021 u38 38) u76 76) u102 102),Z979,Z979⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5649 u112 112),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2953 113),Z6563,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4087 u38 38) u76 76) u102 102),(R (R Z7536 u88 88) u116 116),(R u79 Z344 79)⟩,⟨Z1277,Z5135,Z1277,Z1277⟩,⟨(R Z2236 u108 108),(R (R Z5801 u38 38) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3166 127),(R Z6798 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z512,Z4810,(R Z7687 u122 122),Z512⟩,⟨Z1429,(R (R Z5277 u38 38) u102 102),Z1429,Z1429⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6030,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,(R Z6988 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4917 u76 76) u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1737 u38 38),Z5493,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2744 113),(R Z6354 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3564,(R Z7144 u122 122),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R (R Z7309 u88 88) u94 94),(R u65 Z23 65)⟩,⟨(R u15 Z760 15),(R Z4958 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1851 100),(R Z5525 u90 90),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u63 Z2808 63),(R (R Z6400 u88 88) u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3794,(R Z7467 u122 122),(R u1 Z200 1)⟩,⟨(R u86 Z1059 86),(R (R Z5047 u76 76) u112 112),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2121,(R Z5694 u112 112),Z2121,Z2121⟩,⟨(R u63 Z3025 63),(R Z6663 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z390,(R (R Z4616 u38 38) u102 102),(R (R (R Z7565 u88 88) u116 116) u122 122),Z390⟩,⟨(R Z1314 u18 18),(R Z5174 u112 112),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2318,(R Z5833 u112 112),Z2318,Z2318⟩,⟨(R (R Z3229 u94 94) u122 122),(R (R Z6838 u94 94) u122 122),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u44 Z585 44),Z4847,(R (R (R Z7731 u94 94) u116 116) u122 122),(R u44 Z585 44)⟩,⟨Z1499,(R Z5308 u112 112),Z1499,Z1499⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6110,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3395,Z7066,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,(R Z7340 u116 116),(R u65 Z63 65)⟩,⟨(R u86 (R u82 Z902 82) 86),(R (R Z4976 u76 76) u90 90),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z1917,(R (R (R Z5557 u38 38) u90 90) u102 102),Z1917,Z1917⟩,⟨Z2859,Z6455,Z2859,Z2859⟩⟩,⟨⟨Z258,Z3831,(R Z7503 u88 88),Z258⟩,⟨(R Z1176 u88 88),(R Z5069 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2145,Z5730,Z2145,Z2145⟩,⟨Z3080,(R Z6717 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z434 65),Z4751,Z7616,(R u65 Z434 65)⟩,⟨Z1388,Z5214,Z1388,Z1388⟩,⟨Z2352,Z5861,Z2352,Z2352⟩,⟨(R u127 Z3256 127),(R Z6890 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4875 u38 38) u102 102),(R Z7796 u122 122),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5441,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2610 49),Z6234,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3463,(R Z7089 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3699,Z7379,(R u1 Z104 1)⟩,⟨Z960,(R Z4999 u76 76),Z960,Z960⟩,⟨Z2016,Z5605,Z2016,Z2016⟩,⟨(R Z2906 u116 116),Z6534,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u15 Z302 15),Z3876,(R (R (R Z7521 u88 88) u94 94) u122 122),(R u15 Z302 15)⟩,⟨Z1207,(R (R (R Z5106 u38 38) u90 90) u102 102),Z1207,Z1207⟩,⟨(R (R Z2183 u108 108) u122 122),Z5752,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u63 Z3127 63),(R Z6768 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z482,(R Z4780 u112 112),(R Z7651 u122 122),Z482⟩,⟨Z1406,(R (R Z5238 u38 38) u102 102),Z1406,Z1406⟩,⟨(R (R Z2395 u102 102) u112 112),Z5990,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3273 63),(R Z6952 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z702,Z4901,(R (R Z7852 u116 116) u122 122),Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5476 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2705 49),(R Z6306 u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3539,(R Z7120 u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3747,(R Z7407 u88 88),(R Z163 u36 36)⟩,⟨Z989,(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),Z989,Z989⟩,⟨(R u100 Z2062 100),Z5655,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2961 u122 122),Z6579,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z354,(R Z4197 u90 90),(R Z7542 u88 88),Z354⟩,⟨(R (R Z1285 u81 81) u90 90),Z5140,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2241,(R (R Z5805 u38 38) u102 102),Z2241,Z2241⟩,⟨Z3194,(R (R Z6803 u88 88) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z519 15),(R Z4815 u90 90),(R Z7695 u94 94),(R u15 Z519 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5281 u38 38) u102 102) u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2509 49),(R Z6046 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3325,Z6994,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z732 15),(R Z4922 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1765,(R Z5499 u112 112),Z1765,Z1765⟩,⟨Z2755,(R Z6363 u88 88),Z2755,Z2755⟩,⟨Z3574,Z7156,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,Z7168,(R u1 Z6 1)⟩,⟨(R u79 Z744 79),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1791,Z5507,Z1791,Z1791⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6379 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z173,Z3761,(R Z7423 u94 94),Z173⟩,⟨(R u82 Z1010 82),(R (R Z5032 u76 76) u112 112),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2104,Z5660,Z2104,Z2104⟩,⟨Z2981,Z6603,Z2981,Z2981⟩⟩,⟨⟨Z365,Z4357,(R (R Z7549 u88 88) u116 116),Z365⟩,⟨Z1292,Z5147,Z1292,Z1292⟩,⟨(R u44 Z2249 44),(R (R Z5810 u38 38) u102 102),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3199,(R Z6817 u122 122),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z555 79),(R Z4825 u90 90),(R (R Z7709 u94 94) u116 116),(R u79 Z555 79)⟩,⟨Z1452,Z5292,Z1452,Z1452⟩,⟨(R u49 Z2518 49),Z6067,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3353,(R Z7021 u122 122),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R Z7314 u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z765 15),(R Z4964 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z5535 u90 90),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u63 Z2826 63),Z6411,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3810,(R (R Z7487 u116 116) u122 122),(R u65 Z225 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z5054 u76 76),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2134,(R Z5704 u112 112),Z2134,Z2134⟩,⟨(R u127 Z3049 127),(R Z6691 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z401,(R (R Z4737 u76 76) u90 90),(R Z7575 u116 116),Z401⟩,⟨Z1351,Z5180,Z1351,Z1351⟩,⟨Z2328,(R Z5843 u112 112),Z2328,Z2328⟩,⟨(R u63 Z3238 63),Z6865,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4855 u112 112),(R Z7751 u116 116),(R u15 Z622 15)⟩,⟨Z1507,(R Z5419 u90 90),Z1507,Z1507⟩,⟨(R u49 Z2546 49),Z6130,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,Z7075,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,(R Z7346 u94 94),(R u65 Z68 65)⟩,⟨Z922,(R Z4984 u76 76),Z922,Z922⟩,⟨Z1923,(R Z5571 u90 90),Z1923,Z1923⟩,⟨Z2871,Z6486,Z2871,Z2871⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3847,(R (R Z7509 u88 88) u116 116),(R (R Z272 u22 22) u38 38)⟩,⟨Z1188,Z5090,Z1188,Z1188⟩,⟨(R u44 Z2150 44),Z5736,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u44 Z3091 44),Z6732,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4761,(R Z7635 u94 94),(R u65 Z447 65)⟩,⟨Z1394,Z5220,Z1394,Z1394⟩,⟨Z2361,(R Z5871 u112 112),Z2361,Z2361⟩,⟨(R u127 Z3261 127),Z6920,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z679,Z4887,Z7828,Z679⟩,⟨Z1617,Z5453,Z1617,Z1617⟩,⟨(R u113 Z2636 113),Z6254,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3500,Z7095,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3726,(R Z7387 u122 122),(R u65 Z126 65)⟩,⟨(R Z967 u81 81),(R Z5005 u76 76),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2029,(R (R (R Z5621 u38 38) u102 102) u112 112),Z2029,Z2029⟩,⟨(R (R Z2911 u88 88) u116 116),Z6543,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z328 79),Z3884,(R Z7527 u88 88),(R u79 Z328 79)⟩,⟨Z1242,Z5116,Z1242,Z1242⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z5793 u38 38) u102 102),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 Z3152 127),(R Z6779 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z503,Z4800,(R Z7672 u122 122),Z503⟩,⟨Z1411,Z5257,Z1411,Z1411⟩,⟨Z2401,Z6014,Z2401,Z2401⟩,⟨(R u127 Z3295 127),(R (R Z6958 u88 88) u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z712,(R (R Z4907 u76 76) u90 90),Z712,Z712⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5484 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2727 113),Z6334,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3547,(R Z7126 u94 94),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3596,(R Z7172 u122 122),(R u1 Z10 1)⟩,⟨(R u79 Z749 79),(R Z4934 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1799 100),(R (R (R Z5512 u38 38) u90 90) u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u86 Z2788 86),(R (R Z6391 u88 88) u116 116),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u100 Z180 100),Z3765,(R (R Z7441 u94 94) u116 116),(R u100 Z180 100)⟩,⟨(R Z1046 u22 22),(R Z5039 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2109,(R (R Z5674 u38 38) u102 102),Z2109,Z2109⟩,⟨Z2987,Z6631,Z2987,Z2987⟩⟩,⟨⟨Z376,(R (R Z4519 u38 38) u102 102),(R (R Z7554 u88 88) u116 116),Z376⟩,⟨Z1300,(R (R Z5160 u38 38) u102 102),Z1300,Z1300⟩,⟨(R u44 Z2258 44),(R (R Z5814 u38 38) u102 102),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3211,(R Z6826 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z573,(R Z4834 u112 112),(R (R Z7717 u94 94) u122 122),Z573⟩,⟨Z1469,(R Z5299 u112 112),Z1469,Z1469⟩,⟨(R u113 Z2527 113),(R Z6090 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3372,(R Z7036 u122 122),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R (R Z7319 u88 88) u122 122),(R u1 Z36 1)⟩,⟨(R u79 Z786 79),(R (R Z4968 u76 76) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1893 u38 38),(R Z5541 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2841 127),Z6442,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3816,(R Z7494 u88 88),(R u65 Z233 65)⟩,⟨Z1135,(R Z5059 u90 90),Z1135,Z1135⟩,⟨(R u44 Z2138 44),(R (R Z5718 u38 38) u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3057 127),(R Z6702 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z405 u88 88),(R (R (R Z4742 u38 38) u76 76) u102 102),(R Z7584 u94 94),(R Z405 u88 88)⟩,⟨Z1366,(R Z5189 u112 112),Z1366,Z1366⟩,⟨Z2343,Z5851,Z2343,Z2343⟩,⟨(R u127 Z3248 127),Z6870,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4868 u38 38) u102 102),(R Z7758 u122 122),(R u79 Z645 79)⟩,⟨Z1516,(R (R Z5427 u90 90) u112 112),Z1516,Z1516⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6155,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3437,(R Z7082 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z88,Z3689,(R (R Z7352 u94 94) u122 122),Z88⟩,⟨Z941,(R Z4990 u76 76),Z941,Z941⟩,⟨Z2003,(R (R Z5577 u90 90) u112 112),Z2003,Z2003⟩,⟨Z2880,(R Z6495 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u86 Z281 86),Z3861,(R (R Z7513 u88 88) u94 94),(R u86 Z281 86)⟩,⟨Z1192,(R Z5098 u112 112),Z1192,Z1192⟩,⟨Z2154,Z5741,Z2154,Z2154⟩,⟨(R (R Z3120 u108 108) u122 122),Z6738,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z455,Z4767,(R (R Z7640 u94 94) u116 116),Z455⟩,⟨Z1399,(R Z5224 u90 90),Z1399,Z1399⟩,⟨Z2371,Z5959,Z2371,Z2371⟩,⟨(R u63 Z3266 63),(R Z6931 u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z690,Z4892,(R Z7832 u122 122),Z690⟩,⟨Z1631,(R Z5460 u112 112),Z1631,Z1631⟩,⟨Z2669,(R Z6283 u116 116),Z2669,Z2669⟩,⟨Z3517,(R Z7107 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3732,(R Z7397 u122 122),(R u65 Z130 65)⟩,⟨Z976,(R Z5009 u76 76),Z976,Z976⟩,⟨Z2040,(R Z5639 u112 112),Z2040,Z2040⟩,⟨(R u49 Z2930 49),(R Z6558 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4065 u76 76) u90 90),(R Z7531 u88 88),(R u79 Z340 79)⟩,⟨Z1260,(R (R Z5129 u38 38) u102 102),Z1260,Z1260⟩,⟨Z2215,(R (R (R Z5798 u38 38) u102 102) u112 112),Z2215,Z2215⟩,⟨(R u127 Z3163 127),(R Z6794 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4806,(R Z7684 u122 122),(R (R Z509 u76 76) u90 90)⟩,⟨Z1418,Z5265,Z1418,Z1418⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6023,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,(R Z6979 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z4912 u38 38) u76 76) u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5490 u112 112),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2738 113),(R Z6347 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3557,(R Z7134 u116 116),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R Z7306 u122 122),(R u65 Z19 65)⟩,⟨(R u79 Z757 79),(R Z4953 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,(R Z5520 u90 90),Z1817,Z1817⟩,⟨(R u86 Z2797 86),(R Z6395 u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z194,Z3773,Z7451,Z194⟩,⟨(R u86 Z1053 86),(R Z5044 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2115,(R (R Z5679 u38 38) u102 102),Z2115,Z2115⟩,⟨Z2991,(R Z6643 u116 116),Z2991,Z2991⟩⟩,⟨⟨Z380,(R (R (R Z4608 u38 38) u102 102) u112 112),(R Z7562 u88 88),Z380⟩,⟨(R Z1309 u18 18),(R (R Z5164 u38 38) u102 102),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u44 (R Z2267 u36 36) 44),Z5820,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z6835 u94 94),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u44 Z580 44),Z4842,(R Z7728 u94 94),(R u44 Z580 44)⟩,⟨(R Z1495 u94 94),(R Z5303 u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2534 113),(R Z6098 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,Z7058,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R Z7332 u94 94),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4973 u76 76) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1911,Z1911⟩,⟨(R u127 Z2850 127),(R Z6450 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z244,Z3828,(R (R Z7500 u88 88) u122 122),Z244⟩,⟨Z1154,(R (R Z5064 u38 38) u102 102),Z1154,Z1154⟩,⟨Z2142,(R (R Z5722 u38 38) u102 102),Z2142,Z2142⟩,⟨Z3068,(R Z6710 u122 122),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z423 1),(R Z4748 u76 76),(R Z7604 u122 122),(R u1 Z423 1)⟩,⟨Z1375,(R Z5208 u90 90),Z1375,Z1375⟩,⟨Z2348,(R Z5858 u112 112),Z2348,Z2348⟩,⟨(R u127 Z3252 127),(R (R Z6882 u116 116) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4872 u38 38) u102 102) u112 112),(R Z7766 u116 116),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5432,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2596 49),Z6163,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3456,(R Z7086 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3694,(R Z7359 u116 116),(R u1 Z101 1)⟩,⟨Z950,(R Z4995 u76 76),Z950,Z950⟩,⟨Z2009,(R Z5585 u90 90),Z2009,Z2009⟩,⟨Z2885,(R (R Z6522 u94 94) u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u86 Z290 86),Z3873,(R (R Z7518 u88 88) u94 94),(R u86 Z290 86)⟩,⟨Z1202,(R Z5102 u90 90),Z1202,Z1202⟩,⟨Z2169,(R Z5749 u112 112),Z2169,Z2169⟩,⟨Z3124,Z6764,Z3124,Z3124⟩⟩,⟨⟨Z475,(R (R Z4775 u38 38) u102 102),Z7646,Z475⟩,⟨Z1403,(R Z5232 u90 90),Z1403,Z1403⟩,⟨Z2381,Z5978,Z2381,Z2381⟩,⟨(R u63 Z3270 63),(R (R Z6948 u88 88) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z694,(R Z4898 u112 112),(R Z7849 u116 116),Z694⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5473 u38 38) u102 102),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R Z2673 u36 36),(R Z6294 u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3524,(R Z7117 u122 122),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z152,Z3742,(R Z7402 u88 88),Z152⟩,⟨Z980,(R (R (R Z5022 u38 38) u76 76) u102 102),Z980,Z980⟩,⟨(R (R Z2053 u36 36) u38 38),Z5650,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2955 113),(R Z6566 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4088 u38 38) u76 76) u102 102),(R Z7537 u88 88),(R u79 Z346 79)⟩,⟨Z1280,Z5136,Z1280,Z1280⟩,⟨(R Z2237 u108 108),(R (R Z5802 u38 38) u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3175,(R Z6799 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z513 15),Z4811,(R Z7690 u94 94),(R u15 Z513 15)⟩,⟨Z1438,(R (R Z5278 u38 38) u102 102),Z1438,Z1438⟩,⟨(R u44 Z2465 44),Z6031,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3321,(R (R Z6989 u94 94) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z728 15),(R Z4918 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1752 100),(R Z5495 u112 112),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2745 113),(R Z6355 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3566,Z7148,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R Z7310 u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z761 15),(R Z4959 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1857 100),(R (R Z5528 u90 90) u112 112),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u63 Z2811 63),Z6402,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3795,Z7470,(R u1 Z201 1)⟩,⟨Z1063,(R Z5049 u76 76),Z1063,Z1063⟩,⟨Z2122,Z5695,Z2122,Z2122⟩,⟨(R u63 Z3031 63),Z6667,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z392,(R Z4712 u112 112),(R (R Z7566 u88 88) u122 122),Z392⟩,⟨Z1341,Z5175,Z1341,Z1341⟩,⟨Z2319,(R Z5834 u112 112),Z2319,Z2319⟩,⟨(R u63 Z3232 63),Z6842,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z586,Z4848,(R (R Z7732 u94 94) u122 122),Z586⟩,⟨Z1501,(R Z5309 u112 112),Z1501,Z1501⟩,⟨Z2541,(R Z6114 u88 88),Z2541,Z2541⟩,⟨Z3397,(R Z7067 u122 122),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3665,Z7341,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u86 (R u82 Z903 82) 86),(R (R Z4977 u76 76) u90 90),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R Z1918 u102 102),(R (R (R Z5558 u38 38) u90 90) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2860,Z6459,Z2860,Z2860⟩⟩,⟨⟨(R Z268 u22 22),Z3832,(R Z7504 u88 88),(R Z268 u22 22)⟩,⟨(R Z1177 u88 88),Z5070,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2146,Z5731,Z2146,Z2146⟩,⟨(R u44 Z3085 44),Z6719,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4754 u90 90),(R Z7617 u122 122),(R u65 Z437 65)⟩,⟨Z1389,Z5216,Z1389,Z1389⟩,⟨Z2354,Z5862,Z2354,Z2354⟩,⟨(R u127 Z3257 127),Z6894,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4876,Z7801,(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5443,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6238 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3464,(R Z7091 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3701,(R Z7380 u116 116),(R u65 Z115 65)⟩,⟨Z961,(R Z5000 u76 76),Z961,Z961⟩,⟨Z2024,Z5606,Z2024,Z2024⟩,⟨(R (R Z2907 u88 88) u116 116),Z6535,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z305 15),Z3879,(R Z7522 u88 88),(R u15 Z305 15)⟩,⟨(R Z1208 u22 22),(R Z5108 u90 90),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R Z2184 u108 108),(R (R Z5789 u38 38) u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3128 63),Z6769,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z483,Z4781,(R Z7659 u122 122),Z483⟩,⟨Z1407,Z5245,Z1407,Z1407⟩,⟨(R (R Z2396 u102 102) u112 112),Z5991,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3274 63),(R Z6953 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z704,Z4902,Z704,Z704⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5477 u38 38) u102 102) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),Z6309,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3542,(R Z7121 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3756,(R (R Z7408 u88 88) u116 116),(R Z164 u36 36)⟩,⟨Z990,(R (R (R Z5026 u38 38) u76 76) u102 102),Z990,Z990⟩,⟨(R u100 Z2063 100),Z5656,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2972,Z6587,Z2972,Z2972⟩⟩,⟨⟨Z356,(R Z4199 u90 90),(R (R Z7543 u88 88) u116 116),Z356⟩,⟨(R (R Z1286 u81 81) u90 90),Z5141,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u44 Z2243 44),(R (R Z5806 u38 38) u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3195,(R Z6804 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4817 u38 38) u90 90) u102 102),(R (R Z7696 u94 94) u122 122),(R u15 Z524 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5282 u38 38) u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2510 49),Z6054,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3326,Z6999,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4923 u76 76) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1786 u36 36),(R Z5503 u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2764,(R Z6364 u88 88),Z2764,Z2764⟩,⟨Z3575,(R Z7157 u122 122),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37315 ok37315)
