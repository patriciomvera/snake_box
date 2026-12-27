import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s37485 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326229) (lf 129756331606111) (lf 57349)) (node (lf 6509830173) (lf 1080966176089964602) (lf 127555295051826) (lf 6509830173)) (node (lf 11953940565910645915652) (lf 1116978477548699676) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712016101) (lf 1117009263874277460) (lf 16712016101) (lf 16712016101))) (node (node (lf 11342520455) (lf 3457359) (lf 9002893888271801679880) (lf 11342520455)) (node (lf 102815948431499) (lf 756683908678221840) (lf 1044949475108126776) (lf 102815948431499)) (node (lf 114912858300559) (lf 1134999473396383784) (lf 114912858300559) (lf 114912858300559)) (node (lf 1657386792662171752) (lf 1004411577950584844) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224988445433233416) (lf 89619861864464) (lf 9002758786880050085908) (lf 1224988445433233416)) (node (lf 31339638579221) (lf 94562295316504) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134423) (lf 1116988373153087534) (lf 14430134423) (lf 14430134423)) (node (lf 9298276040563618382004) (lf 1004411579695415334) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14429642887) (lf 1080956280485314600) (lf 882803388063301668) (lf 14429642887)) (node (lf 16644513960) (lf 7895963154052764991516) (lf 16644513960) (lf 16644513960)) (node (lf 1925351) (lf 136347495432246) (lf 1925351) (lf 1925351)) (node (lf 1153060609606975724) (lf 1062972119552196658) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1335435) (lf 3162407) (lf 7453115184498247565320) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 113260637192270) (lf 15570108476) (lf 88253503491431971867082756)) (node (lf 118211393151111) (lf 6641611585233067819048) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726091) (lf 122606687084582) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 3473761) (lf 909804095509135372) (lf 11476787339)) (node (lf 33538124849165) (lf 9297969740255699828752) (lf 1098993765584617532) (lf 33538124849165)) (node (lf 50033618231379) (lf 94562295398444) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986913395) (lf 105013293056020) (lf 7986913395) (lf 7986913395))) (node (node (lf 1812111379) (lf 10939187224) (lf 7231952420594004721684) (lf 1812111379)) (node (lf 64325524299797) (lf 837768490630152216) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003407790235) (lf 9298276001523035996206) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926621122665) (lf 1062972119015325738) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12550643867) (lf 1135001675037114412) (lf 1044942872669356068) (lf 12550643867)) (node (lf 1126004372998078618) (lf 9150359765465805717532) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852630117) (lf 927843783054721082) (lf 7852630117) (lf 7852630117)) (node (lf 2105591) (lf 1062972119954849848) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9463472261) (lf 3277107) (lf 1044909887320260616) (lf 9463472261)) (node (lf 1035923583082487970) (lf 131952334995552) (lf 14094565458) (lf 1035923583082487970)) (node (lf 1712265) (lf 837761893560401960) (lf 1712265) (lf 1712265)) (node (lf 139104127639725) (lf 860288693024784392) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95117487743115) (lf 3482023) (lf 7231952416195958210572) (lf 95117487743115)) (node (lf 25841409253391) (lf 9150539902853831098384) (lf 9003074068540780544074) (lf 25841409253391)) (node (lf 8929188018558074372242) (lf 1080958476085624876) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9224480056519836713138) (lf 778276) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944596496403) (lf 138549404860440) (lf 9002902902068126203924) (lf 15944596496403)) (node (lf 65424633258023) (lf 954865381221548056) (lf 65424633258023) (lf 65424633258023)) (node (lf 794709) (lf 954862082686713908) (lf 794709) (lf 794709)) (node (lf 16712114409) (lf 14966898758) (lf 16712114409) (lf 16712114409))) (node (node (lf 4093878285) (lf 837768497676632116) (lf 107763280150566) (lf 4093878285)) (node (lf 35738221912093) (lf 85766202376220) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047274567) (lf 9298276008120105762874) (lf 7047274567) (lf 7047274567)) (node (lf 8658067553) (lf 1004413780731969604) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 129751499767816) (lf 13355786375)) (node (lf 128105521160359) (lf 981863889643962384) (lf 936856486578520114) (lf 128105521160359)) (node (lf 614469) (lf 981877083783823400) (lf 614469) (lf 614469)) (node (lf 7449960527) (lf 1098983321566609416) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301739535) (lf 3416479) (lf 7748542315054057996300) (lf 5301739535)) (node (lf 92484965266054652776169490) (lf 1080949679992307736) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16443416787) (lf 9150666019036560490540) (lf 16443416787) (lf 16443416787)) (node (lf 136905641320629) (lf 13959421988) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 99516339626117) (lf 89620667432988) (lf 11408850980) (lf 99516339626117)) (node (lf 35737953542185) (lf 1135023662652096536) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827031) (lf 9298140896832749518900) (lf 1827031) (lf 1827031)) (node (lf 16846315707) (lf 15839518828) (lf 16846315707) (lf 16846315707))) (node (node (lf 86441664369572614215221262) (lf 117660831105078) (lf 108863060230186) (lf 86441664369572614215221262)) (node (lf 11806208975238779568160) (lf 1080949679992602652) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66528037642341) (lf 131948912312384) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293443) (lf 945864786217418822) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155659) (lf 3490073) (lf 1062972121699680338) (lf 155659)) (node (lf 4362346513) (lf 113262784528448) (lf 108863999754296) (lf 4362346513)) (node (lf 1630279) (lf 9298275991627431346204) (lf 1630279) (lf 1630279)) (node (lf 136905372803241) (lf 1080981565830070358) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11342585993) (lf 3293523) (lf 1044949471886901256) (lf 11342585993)) (node (lf 6862972516324592599178) (lf 774698305040252944) (lf 909834881834975292) (lf 6862972516324592599178)) (node (lf 113813078204559) (lf 783720897457799212) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192107241) (lf 945860934504169484) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79724190736521) (lf 89619862126608) (lf 107762072190996) (lf 79724190736521)) (node (lf 64325524299827) (lf 1116987273641295896) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798001593970114710) (lf 7896161322331974303790) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147495) (lf 1062972118746890278) (lf 8121147495) (lf 8121147495))) (node (node (lf 31337759285257) (lf 810742501865848876) (lf 101159096746020) (lf 31337759285257)) (node (lf 67624059232307) (lf 9150341751067296202780) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990891) (lf 116554675683382) (lf 1990891) (lf 1990891)) (node (lf 139105000128748) (lf 122607895019576) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 7158066364012550996100) (lf 3260715) (lf 6789068426640514777096) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 116559172075604) (lf 111063828348996) (lf 88255274414894044026257412)) (node (lf 15637995717) (lf 783718700582027304) (lf 15637995717) (lf 15637995717)) (node (lf 16846250187) (lf 860264503768612872) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624500363) (lf 3162467) (lf 101164465455116) (lf 13624500363)) (node (lf 11068532865973856059428) (lf 1116971880478588944) (lf 8707773037675025088580) (lf 11068532865973856059428)) (node (lf 102157552558725185994768402) (lf 1135001672419295276) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986896947) (lf 1004411578487455764) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570453523) (lf 13086752792) (lf 7748461254658811691028) (lf 5570453523)) (node (lf 134702591025331) (lf 1080962874132037656) (lf 134702591025331) (lf 134702591025331)) (node (lf 1126021967331803290) (lf 98962489393204) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 13872496543863466164280) (lf 12819300408) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627467) (lf 95668450885678) (lf 1062960569982205988) (lf 12550627467)) (node (lf 35738222026797) (lf 7822203199355556839452) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564517) (lf 1080966172667019322) (lf 7852564517) (lf 7852564517)) (node (lf 2056439) (lf 122608700391484) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221601413) (lf 3473719) (lf 747672308961034248) (lf 13221601413)) (node (lf 1384489) (lf 138549404860512) (lf 129756465823826) (lf 1384489)) (node (lf 6107553867) (lf 92365419626536) (lf 6107553867) (lf 6107553867)) (node (lf 139104127590573) (lf 882810539452432392) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95118293082253) (lf 3277173) (lf 9002839847275296391180) (lf 95118293082253)) (node (lf 11142328850567594819598) (lf 9298140877041540218896) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5704933445) (lf 927836087681400876) (lf 5704933445) (lf 5704933445)) (node (lf 68727597867109) (lf 105015708942372) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 46731190542357) (lf 756690503801831452) (lf 9002920916466635718676) (lf 46731190542357)) (node (lf 93696104730988573316399126) (lf 1135009369000722456) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 794653) (lf 1116991671687970868) (lf 794653) (lf 794653)) (node (lf 141303956185273) (lf 1703999) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 720662262378037388) (lf 98966986031156) (lf 129753513033766) (lf 720662262378037388)) (node (lf 68723570810925) (lf 1134992876326273052) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040927463) (lf 1135020364117164096) (lf 16040927463) (lf 16040927463)) (node (lf 8658034753) (lf 1044942878508122180) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355901063) (lf 3195205) (lf 828737102253850632) (lf 13355901063)) (node (lf 127555698237606) (lf 6198808649475800924176) (lf 9003056040948131495986) (lf 127555698237606)) (node (lf 614413) (lf 1134999473396121640) (lf 614413) (lf 614413)) (node (lf 16175194319) (lf 1004393985764278284) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956875) (lf 3506559) (lf 1062963870664851468) (lf 9731956875)) (node (lf 102816485367955) (lf 783718697226534936) (lf 102816485367955) (lf 102816485367955)) (node (lf 134704470319253) (lf 810743594733699118) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028069) (lf 127550328922148) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 810733704834072708) (lf 1116999920441557020) (lf 12348489764) (lf 810733704834072708)) (node (lf 66524279119913) (lf 136347495694360) (lf 66524279119913) (lf 66524279119913)) (node (lf 876645) (lf 9150666023434607001652) (lf 876645) (lf 876645)) (node (lf 9298289549712696230074) (lf 1004403883919212594) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1564833) (lf 131952334995510) (lf 134151828045866) (lf 1564833)) (node (lf 11806492703664705568800) (lf 9150512887853136592924) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196222757368004648) (lf 1135039055815114816) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293449) (lf 1098987173548294214) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 1099005865245966440) (lf 1204357)) (node (lf 10805805200) (lf 13087014976) (lf 127555697705016) (lf 10805805200)) (node (lf 12027736546106338197510) (lf 6862963506918730334248) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 1117012562409160794) (lf 1925227) (lf 1925227))) (node (node (lf 2885804043) (lf 3424599) (lf 81373255860236) (lf 2885804043)) (node (lf 8633913991695749628042) (lf 783705506442493968) (lf 1098986069003108412) (lf 8633913991695749628042)) (node (lf 8781650092566125265038) (lf 6862999537914772619308) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419347153) (lf 1098983321835044876) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 114909770817677) (lf 1134996725959720976) (lf 127553281785876) (lf 114909770817677)) (node (lf 33538930286629) (lf 837765192095219736) (lf 33538930286629) (lf 33538930286629)) (node (lf 2040021) (lf 9150539919346505515054) (lf 2040021) (lf 2040021)) (node (lf 16712130803) (lf 14966669354) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330428900450345598984) (lf 107213926957100) (lf 1098979471933243428) (lf 10330428900450345598984)) (node (lf 94905178124558541550665754) (lf 6862963500321660567580) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990819) (lf 117654187327542) (lf 1990819) (lf 1990819)) (node (lf 1056879) (lf 891817741928415288) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483101701) (lf 3506477) (lf 747672307484622856) (lf 2483101701)) (node (lf 56628540203047) (lf 1135023667417153620) (lf 129755526299716) (lf 56628540203047)) (node (lf 1630345) (lf 6862999535715749363752) (lf 1630345) (lf 1630345)) (node (lf 1941613) (lf 74773166325768) (lf 1941613) (lf 1941613))) (node (node (lf 1140957195) (lf 3178857) (lf 111060070252556) (lf 1140957195)) (node (lf 130303739125901) (lf 963849490866372624) (lf 8560235113882099269700) (lf 130303739125901)) (node (lf 120410953392339) (lf 8043618180232095678508) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846332147) (lf 1062954525352886292) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161191059) (lf 117660831105048) (lf 7305793440084505690132) (lf 14161191059)) (node (lf 134152768102578) (lf 4295409688) (lf 134152768102578) (lf 134152768102578)) (node (lf 8389402715) (lf 837768491032854580) (lf 8389402715) (lf 8389402715)) (node (lf 16712130805) (lf 778300) (lf 16712130805) (lf 16712130805))) (node (node (lf 1286173) (lf 95663954444323) (lf 1098993765584617508) (lf 1286173)) (node (lf 33539064504349) (lf 6862999529118679597084) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638241477) (lf 8043735281518988918842) (lf 15638241477) (lf 15638241477)) (node (lf 2023647) (lf 122609640030268) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 7231889363602151653384) (lf 1006706695)) (node (lf 31338833174537) (lf 1135043456478969976) (lf 134156257230956) (lf 31338833174537)) (node (lf 99740291233317385788735498) (lf 837761893963087912) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135039063399415980) (lf 909832137216704520) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 774698310208405636) (lf 3375481) (lf 1098955282677465100) (lf 774698310208405636)) (node (lf 1071961176664260774) (lf 783712100156669976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 9298113870836938735660) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329300533) (lf 107764957872164) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 83418980732527781374738436) (lf 878300893853155356) (lf 9003056024455457079316) (lf 83418980732527781374738436)) (node (lf 31339772813337) (lf 131948912050200) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389304349) (lf 8043735278220454035508) (lf 8389304349) (lf 8389304349)) (node (lf 2056315) (lf 14094426194) (lf 2056315) (lf 2056315))) (node (node (lf 86321998758028) (lf 1116999922052169780) (lf 1044926379994873894) (lf 86321998758028)) (node (lf 95509714830349899516968988) (lf 837755299040804892) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16040911047) (lf 1080980466318344256) (lf 16040911047) (lf 16040911047)) (node (lf 17249050873) (lf 1062972120760156228) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13745036271621) (lf 3162439) (lf 882780298319200264) (lf 13745036271621)) (node (lf 127555698237576) (lf 7822122127965194256400) (lf 1062950674377441336) (lf 127555698237576)) (node (lf 7315431437) (lf 9150539916047970631720) (lf 7315431437) (lf 7315431437)) (node (lf 16040911055) (lf 14966423564) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222795) (lf 89619861536784) (lf 801722100888141844) (lf 11745222795)) (node (lf 837768498751226002) (lf 927833887449874456) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 134704470204565) (lf 95661807026222) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641205941) (lf 134155384815652) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 954862087519248516) (lf 783718705078321192) (lf 13556596772) (lf 954862087519248516)) (node (lf 66524816023577) (lf 6346436651858344083484) (lf 66524816023577) (lf 66524816023577)) (node (lf 843811) (lf 102261024309302) (lf 843811) (lf 843811)) (node (lf 70926889558077) (lf 882803389875388466) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1826971) (lf 138549404860470) (lf 945870282366271530) (lf 1826971)) (node (lf 614467) (lf 9150539909450900865052) (lf 614467) (lf 614467)) (node (lf 16175145191) (lf 963883576398102606) (lf 16175145191) (lf 16175145191)) (node (lf 3440913) (lf 122609506795594) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 630578717038575624) (lf 1204359)) (node (lf 417827) (lf 136352529055808) (lf 13288128572) (lf 417827)) (node (lf 13893165191) (lf 774711501327269928) (lf 13893165191) (lf 13893165191)) (node (lf 8255266859) (lf 1135039055815114848) (lf 8255266859) (lf 8255266859))) (node (node (lf 9597722763) (lf 3318163) (lf 9395535884) (lf 9597722763)) (node (lf 59926403964965) (lf 7896017190651223769104) (lf 1098989367538040892) (lf 59926403964965)) (node (lf 132505178595473) (lf 810742497369554988) (lf 132505178595473) (lf 132505178595473)) (node (lf 1153054011731837136) (lf 12819005460) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 936836693155233932) (lf 107213926793240) (lf 7231925398996240449556) (lf 936836693155233932)) (node (lf 64325255864357) (lf 1080959575597105176) (lf 64325255864357) (lf 64325255864357)) (node (lf 6107586587) (lf 1080959575597514798) (lf 6107586587) (lf 6107586587)) (node (lf 16577781975) (lf 891817740988891178) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107144219) (lf 94568939520044) (lf 127550328635428) (lf 6107144219)) (node (lf 138001260109979) (lf 7895981168451274506268) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315726437) (lf 138546787385398) (lf 7315726437) (lf 7315726437)) (node (lf 974959) (lf 114361558097976) (lf 974959) (lf 974959)))) (node (node (node (lf 4630618117) (lf 3506479) (lf 74770817515528) (lf 4630618117)) (node (lf 127005338443943) (lf 119859854442586) (lf 129755660517446) (lf 127005338443943)) (node (lf 14027366537) (lf 8043591156435308150824) (lf 14027366537) (lf 14027366537)) (node (lf 7584194605) (lf 12818907144) (lf 7584194605) (lf 7584194605))) (node (node (lf 3020038157) (lf 3285391) (lf 134149814779916) (lf 3020038157)) (node (lf 129753983303820) (lf 1116971880478670864) (lf 945870284245319750) (lf 129753983303820)) (node (lf 133605092909203) (lf 954857684640202796) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880243) (lf 1099000914557960212) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161240211) (lf 131952334995480) (lf 8560172037099036901396) (lf 14161240211)) (node (lf 31339772796967) (lf 131948911968280) (lf 31339772796967) (lf 31339772796967)) (node (lf 6107602973) (lf 8855274923874838855732) (lf 6107602973) (lf 6107602973)) (node (lf 16712130745) (lf 13154115652) (lf 16712130745) (lf 16712130745))) (node (node (lf 33537319477269) (lf 1080959579020197934) (lf 93469628776486) (lf 33537319477269)) (node (lf 68723570860061) (lf 810733701276532764) (lf 68723570860061) (lf 68723570860061)) (node (lf 1099008067021611204) (lf 981886979791339578) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 9445859000902036996286) (lf 891820491177246788) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 9127297032) (lf 4765048839)) (node (lf 57728185999397) (lf 810727101253746704) (lf 882803388063383602) (lf 57728185999397)) (node (lf 981897982089117834) (lf 9297996775047603634216) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211051) (lf 1044940126038065160) (lf 7584211051) (lf 7584211051))) (node (node (lf 1171471) (lf 3539321) (lf 7748515293456293724172) (lf 1171471)) (node (lf 1466419) (lf 85766202163224) (lf 1466419) (lf 1466419)) (node (lf 7852433429) (lf 9298140892434703007788) (lf 7852433429) (lf 7852433429)) (node (lf 112434676543674628493180980) (lf 111063492804644) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83418980840616371656237060) (lf 89620667170844) (lf 91263491948580) (lf 83418980840616371656237060)) (node (lf 66524816023607) (lf 981901273039798296) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 9298113875234985246772) (lf 778331) (lf 778331)) (node (lf 16980599019) (lf 15570108511) (lf 16980599019) (lf 16980599019))) (node (node (lf 778273) (lf 10939269174) (lf 9002956955159259398182) (lf 778273)) (node (lf 516151) (lf 927827290380304412) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 1080981565829988416) (lf 15503777959) (lf 15503777959)) (node (lf 3162371) (lf 1004413780866187334) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740061028098951421958) (lf 3162443) (lf 7453367386077380771848) (lf 9740061028098951421958)) (node (lf 90068884532266470469812234) (lf 756683905859649552) (lf 8560172056890246201400) (lf 90068884532266470469812234)) (node (lf 61028197556295) (lf 981877084186689576) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 122604942229516) (lf 1974385) (lf 1974385))) (node (node (lf 13892968591) (lf 783715955024183312) (lf 945837291111481364) (lf 13892968591)) (node (lf 1089973376418857106) (lf 1116985074618007576) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12618104422856248672278) (lf 837765192497971246) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664330421) (lf 1004400584578973734) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3691192343) (lf 92365419511843) (lf 15838576676) (lf 3691192343)) (node (lf 12416614568) (lf 6862945485923151052828) (lf 12416614568) (lf 12416614568)) (node (lf 1925349) (lf 116553870213174) (lf 1925349) (lf 1925349)) (node (lf 8389500989) (lf 114362028539954) (lf 8389500989) (lf 8389500989))) (node (node (lf 1318945) (lf 927843788759089210) (lf 11945869362) (lf 1318945)) (node (lf 1663171) (lf 8855419025868775440412) (lf 1663171) (lf 1663171)) (node (lf 15638257833) (lf 981901273442500692) (lf 15638257833) (lf 15638257833)) (node (lf 3178773) (lf 115462681124946) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 90117) (lf 3375385) (lf 129757339058284) (lf 90117)) (node (lf 2214797329) (lf 1116994973108994106) (lf 129754318340146) (lf 2214797329)) (node (lf 15369674949) (lf 1134992876326617116) (lf 15369674949) (lf 15369674949)) (node (lf 136904835899561) (lf 1135023662652194900) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 92918464454789) (lf 3490127) (lf 8560181037701221892104) (lf 92918464454789)) (node (lf 129205167038635) (lf 9297915697060171284496) (lf 1062963873617641528) (lf 129205167038635)) (node (lf 131405666967751) (lf 9150666016837537234984) (lf 131405666967751) (lf 131405666967751)) (node (lf 1657395039200723052) (lf 909832137485139980) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224996691971784716) (lf 954870333050617872) (lf 97866467393556) (lf 1224996691971784716)) (node (lf 64325255864371) (lf 954857684640038936) (lf 64325255864371) (lf 64325255864371)) (node (lf 16577650887) (lf 1135002771931004974) (lf 16577650887) (lf 16577650887)) (node (lf 9150688575524852891828) (lf 1004413778718703654) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 117657878806662) (lf 1116985077504344104) (lf 114361155076132) (lf 117657878806662)) (node (lf 136351858458792) (lf 8043537106642709839900) (lf 136351858458792) (lf 136351858458792)) (node (lf 1990887) (lf 138546787123254) (lf 1990887) (lf 1990887)) (node (lf 1153060609606975724) (lf 1098983324385181746) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1597579) (lf 3326247) (lf 8707493781512778776584) (lf 1597579)) (node (lf 88255274414894044227608610) (lf 113262784675918) (lf 15838576700) (lf 88255274414894044227608610)) (node (lf 8486466157489704943750) (lf 783718697763455016) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 122608834625599) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 3490145) (lf 114358604824588) (lf 13624270987)) (node (lf 59927477723173) (lf 79169132609552) (lf 7453376426261984362564) (lf 59927477723173)) (node (lf 63227757764691) (lf 954857684640120876) (lf 63227757764691) (lf 63227757764691)) (node (lf 8255348851) (lf 882810540257738772) (lf 8255348851) (lf 8255348851))) (node (node (lf 3422724115) (lf 13086670872) (lf 7305739396888977145876) (lf 3422724115)) (node (lf 64324987297813) (lf 98960341893144) (lf 64324987297813) (lf 64324987297813)) (node (lf 1126021967331868874) (lf 837768490630168628) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 66528306077753) (lf 1098983323848310826) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698127515) (lf 810743601377476654) (lf 1062957271447273508) (lf 14698127515)) (node (lf 1126004372998013082) (lf 9297933718055750565916) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7315693637) (lf 954865381221597242) (lf 7315693637) (lf 7315693637)) (node (lf 2105583) (lf 1098983324787834936) (lf 2105583) (lf 2105583)))) (node (node (node (lf 10000343173) (lf 3424565) (lf 1098953083654012936) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 131954482479200) (lf 15570960488) (lf 8486285992611741450374)) (node (lf 1908873) (lf 92363272142888) (lf 1908873) (lf 1908873)) (node (lf 139104396091621) (lf 828737104602660872) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95118293049483) (lf 3506545) (lf 936849886958518284) (lf 95118293049483)) (node (lf 61026049810471) (lf 981863890047156240) (lf 1044950576230367314) (lf 61026049810471)) (node (lf 8929206032956583854226) (lf 1116987273641459756) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2007157) (lf 1826852) (lf 2007157) (lf 2007157))) (node (node (lf 46730922074131) (lf 138551552344088) (lf 936859783100186644) (lf 46730922074131)) (node (lf 93696104730989123407855654) (lf 102261024309272) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389402709) (lf 963869282075672628) (lf 8389402709) (lf 8389402709)) (node (lf 136905641238713) (lf 13557555274) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85835946946058649289785356) (lf 98966985769012) (lf 108862791794726) (lf 85835946946058649289785356)) (node (lf 68723839311917) (lf 954848888547098652) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047274535) (lf 954876376337989696) (lf 7047274535) (lf 7047274535)) (node (lf 8658067521) (lf 114362363404356) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 134149546344456) (lf 11208351879)) (node (lf 128104447402121) (lf 79171279847440) (lf 9002893911361545863218) (lf 128104447402121)) (node (lf 7315480645) (lf 92365419708456) (lf 7315480645) (lf 7315480645)) (node (lf 7449731119) (lf 860268902083624972) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723147) (lf 3539325) (lf 8560199054298754662412) (lf 5301723147)) (node (lf 92487031319406406334308386) (lf 1116978477548142616) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14295916693) (lf 9298239971626505338924) (lf 14295916693) (lf 14295916693)) (node (lf 139104664576213) (lf 14966980644) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108525670533) (lf 107212853477404) (lf 882798990016725028) (lf 117108525670533)) (node (lf 35737953542169) (lf 119853210615832) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827023) (lf 1080962874132398132) (lf 1827023) (lf 1827023)) (node (lf 16846250203) (lf 16376127604) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319067) (lf 119859854393398) (lf 13960036394) (lf 1319067)) (node (lf 11806492703664705601592) (lf 1116978477548437532) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642281) (lf 136347495694400) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 1004418178912763974) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 1098993770618060882) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 119857706909760) (lf 111063023042616) (lf 6509830161)) (node (lf 56630687948871) (lf 6420241649148895789096) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175145129) (lf 1117010363385905238) (lf 16175145129) (lf 16175145129))) (node (node (lf 756683911430455428) (lf 3342675) (lf 1098992667415445512) (lf 756683911430455428)) (node (lf 8633913991695816810658) (lf 7822194185559232315408) (lf 114362363183164) (lf 8633913991695816810658)) (node (lf 8781650092566125297862) (lf 7822203208151649861676) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107217) (lf 1044940126306500620) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114908697059469) (lf 107212048171024) (lf 108861583835156) (lf 114908697059469)) (node (lf 29140480991253) (lf 1135001672419213336) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761493) (lf 8043735274921919152174) (lf 1761493) (lf 1761493)) (node (lf 8121147479) (lf 1099000915765919782) (lf 8121147479) (lf 8121147479))) (node (node (lf 84626873552489231146975240) (lf 94568939175980) (lf 882806686598234148) (lf 84626873552489231146975240)) (node (lf 67624059232299) (lf 9297915703657241051164) (lf 67624059232299) (lf 67624059232299)) (node (lf 1925315) (lf 1080980466318344246) (lf 1925315) (lf 1925315)) (node (lf 140754468897004) (lf 882810542673657912) (lf 140754468897004) (lf 140754468897004)))) (node (node (node (lf 1089541) (lf 3375405) (lf 7231790284410349322248) (lf 1089541)) (node (lf 1368103) (lf 116561319559252) (lf 13960249412) (lf 1368103)) (node (lf 1712327) (lf 9150368779262130241576) (lf 1712327) (lf 1712327)) (node (lf 16846250155) (lf 1004379691844468744) (lf 16846250155) (lf 16846250155))) (node (node (lf 7453250302387237781643) (lf 3195235) (lf 9395732492) (lf 7453250302387237781643)) (node (lf 11068532857727317475340) (lf 1134986279256506384) (lf 9002920942854914785348) (lf 11068532857727317475340)) (node (lf 102158438002440724053245970) (lf 837764092986343468) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332435) (lf 909832138022010900) (lf 8255332435) (lf 8255332435))) (node (node (lf 10134659219) (lf 113262784528408) (lf 9002839851673342902292) (lf 10134659219)) (node (lf 134702322573461) (lf 1116991671687872536) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956382669815962) (lf 1080962874132054068) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872528070710259417144) (lf 12348809272) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14698111115) (lf 927848737299611694) (lf 115462680231972) (lf 14698111115)) (node (lf 35738222026781) (lf 783712103512260636) (lf 35738222026781) (lf 35738222026781)) (node (lf 6778560549) (lf 1116994970222854202) (lf 6778560549) (lf 6778560549)) (node (lf 2056431) (lf 108864469516348) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221666949) (lf 3506487) (lf 936839991085285384) (lf 13221666949)) (node (lf 31338833174565) (lf 138551552344160) (lf 134154512400466) (lf 31338833174565)) (node (lf 7181295691) (lf 1080956277062287400) (lf 7181295691) (lf 7181295691)) (node (lf 1135039063399416036) (lf 882780300131205128) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 95118293049477) (lf 3309941) (lf 882782497342455820) (lf 95118293049477)) (node (lf 96218744414351) (lf 1134986279256850448) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852433491) (lf 954857685445673004) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867093) (lf 101161445556260) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46732801155093) (lf 774708756574732316) (lf 945870280889876500) (lf 46732801155093)) (node (lf 1515577) (lf 113254932676632) (lf 1515577) (lf 1515577)) (node (lf 8389402653) (lf 1135006070465888308) (lf 8389402653) (lf 8389402653)) (node (lf 17249018041) (lf 1704127) (lf 17249018041) (lf 17249018041))) (node (node (lf 720662262378037388) (lf 107214464090164) (lf 936849888703348774) (lf 720662262378037388)) (node (lf 68723570810909) (lf 837755296893321244) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577798375) (lf 963886874261880896) (lf 16577798375) (lf 16577798375)) (node (lf 8657969249) (lf 1044942872669577284) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13356032135) (lf 3260741) (lf 7231952413996934955016) (lf 13356032135)) (node (lf 127554691580040) (lf 6346382602065745772560) (lf 882806686598266936) (lf 127554691580040)) (node (lf 7315480589) (lf 927833888658145320) (lf 7315480589) (lf 7315480589)) (node (lf 16175194287) (lf 860280996711710732) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956871) (lf 3539327) (lf 1098992667683880972) (lf 9731956871)) (node (lf 133603213615283) (lf 810740295393411096) (lf 133603213615283) (lf 133603213615283)) (node (lf 16443416773) (lf 7822230230848925761582) (lf 16443416773) (lf 16443416773)) (node (lf 139104933028053) (lf 129749620613156) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 954848892909928580) (lf 1134996726765027356) (lf 491556) (lf 954848892909928580)) (node (lf 66524279119897) (lf 138546787385368) (lf 66524279119897) (lf 66524279119897)) (node (lf 942181) (lf 9298239976024551850036) (lf 942181) (lf 942181)) (node (lf 2072701) (lf 105015306321970) (lf 2072701) (lf 2072701))) (node (node (lf 1269911) (lf 131954482479158) (lf 936849888971784234) (lf 1269911)) (node (lf 1597507) (lf 8043735265026314502172) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044840) (lf 1135043453861691456) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3326217) (lf 1099000917913403462) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 1099008064269221996) (lf 1335429)) (node (lf 303139) (lf 131952334995520) (lf 129754720993336) (lf 303139)) (node (lf 12027736550504384708614) (lf 774711499179786280) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742795) (lf 1135026961187078234) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885902347) (lf 3473751) (lf 7231790286609372577804) (lf 2885902347)) (node (lf 1417261) (lf 8855220860888101011472) (lf 114362497417276) (lf 1417261)) (node (lf 8781650092016033906830) (lf 810742495222071340) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818464107210014928) (lf 81370236092436) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 720655664502898824) (lf 89620666875928) (lf 129752305074196) (lf 720655664502898824)) (node (lf 33538930286613) (lf 95661806960664) (lf 33538930286613) (lf 33538930286613)) (node (lf 16644751572) (lf 9298113871936450363438) (lf 16644751572) (lf 16644751572)) (node (lf 16712130791) (lf 860285396771553322) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330428900450345582600) (lf 927836092177694764) (lf 107756703416356) (lf 10330428900450345582600)) (node (lf 94905178124558541550600218) (lf 774704902110019612) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1597603) (lf 119853210615862) (lf 1597603) (lf 1597603)) (node (lf 1056863) (lf 1004411580903374904) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630585349) (lf 3359023) (lf 9127100424) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 981902379597906006) (lf 134153572876356) (lf 88859811084653856798556166)) (node (lf 15637995657) (lf 810740296198815784) (lf 15637995657) (lf 15637995657)) (node (lf 7584194667) (lf 122604673597448) (lf 7584194667) (lf 7584194667))) (node (node (lf 1140957189) (lf 3211625) (lf 13959790604) (lf 1140957189)) (node (lf 11611226252) (lf 981863889644290064) (lf 8707908145663846449220) (lf 11611226252)) (node (lf 133605361361107) (lf 837764095133827116) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662547) (lf 1062930883168428052) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 119859854393368) (lf 7453367392674450538516) (lf 12013723795)) (node (lf 1098979476296319124) (lf 113254932594712) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510305309) (lf 7822257255745224917044) (lf 6510305309) (lf 6510305309)) (node (lf 136905775554745) (lf 1826876) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15944730714125) (lf 95668451147822) (lf 1062977062656868388) (lf 15944730714125)) (node (lf 68723570860085) (lf 810733699129049116) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443613413) (lf 954865382027067450) (lf 16443613413) (lf 16443613413)) (node (lf 2023615) (lf 127556167467068) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1543577607) (lf 3178813) (lf 7453250292487068925960) (lf 1543577607)) (node (lf 57728185999399) (lf 1135043458626453624) (lf 828760191998033970) (lf 57728185999399)) (node (lf 129207314800843) (lf 7822257249148155150376) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135037413930598572) (lf 114362028195848) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 774704907479523466) (lf 3424633) (lf 7305793435686459179020) (lf 774704907479523466)) (node (lf 1071961176664260750) (lf 810733698323546136) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158293) (lf 963864884700430380) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329169461) (lf 107758515421220) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840616371656237074) (lf 89620667088924) (lf 11140382756) (lf 83418980840616371656237074)) (node (lf 66524279136309) (lf 136347495432216) (lf 66524279136309) (lf 66524279136309)) (node (lf 1024029) (lf 954862083492184116) (lf 1024029) (lf 1024029)) (node (lf 8389615707) (lf 14093639762) (lf 8389615707) (lf 8389615707))) (node (node (lf 87971467526284) (lf 1135006073083625524) (lf 7748515307749944885286) (lf 87971467526284)) (node (lf 1564735) (lf 8855274910680699322396) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 1117009263874179136) (lf 16040911015) (lf 16040911015)) (node (lf 17249050865) (lf 1098986074036666436) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 22541666230281) (lf 3211591) (lf 114358336585736) (lf 22541666230281)) (node (lf 1400875) (lf 702640713149677584) (lf 1098979471933276216) (lf 1400875)) (node (lf 892941) (lf 9298113868637915480104) (lf 892941) (lf 892941)) (node (lf 16040911023) (lf 860285394758287372) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706443) (lf 734172510832263184) (lf 81367887282196) (lf 13892706443)) (node (lf 1089973376486105250) (lf 954855485616750616) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1098995421161226388) (lf 954858784151748654) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641074869) (lf 1004396186532397094) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1237015) (lf 837761900606865448) (lf 1703972) (lf 1237015)) (node (lf 66524279021593) (lf 6420223628153316507676) (lf 66524279021593) (lf 66524279021593)) (node (lf 942187) (lf 1116994970222805046) (lf 942187) (lf 942187)) (node (lf 8389566573) (lf 891817741525762098) (lf 8389566573) (lf 8389566573))) (node (node (lf 1237135) (lf 138551552344118) (lf 1062963872678117418) (lf 1237135)) (node (lf 680003) (lf 9298113862040845713436) (lf 680003) (lf 680003)) (node (lf 132506789404841) (lf 981897974907617358) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457297) (lf 1062960575552520266) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 76974940848136) (lf 1335431)) (node (lf 1368227) (lf 138549404860480) (lf 13556596796) (lf 1368227)) (node (lf 15503909063) (lf 8855211866882985787432) (lf 15503909063) (lf 15503909063)) (node (lf 7181262891) (lf 1135043453861691488) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403029131) (lf 3375457) (lf 828739301008506892) (lf 10403029131)) (node (lf 33538124898317) (lf 8043591143241168617488) (lf 115462680231996) (lf 33538124898317)) (node (lf 16174948497) (lf 8855247897879028072492) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011731804368) (lf 9932890132) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 936836693155233928) (lf 95668450738200) (lf 7748434233061047418900) (lf 936836693155233928)) (node (lf 64325255864341) (lf 1116988373152940056) (lf 64325255864341) (lf 64325255864341)) (node (lf 67626072694811) (lf 1116988373153349678) (lf 67626072694811) (lf 67626072694811)) (node (lf 1117028513516142806) (lf 1004411579963850794) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 6107389979) (lf 107213927219244) (lf 134148203708452) (lf 6107389979)) (node (lf 138001260044443) (lf 8043555121041219354652) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852597349) (lf 1117024657037197366) (lf 7852597349) (lf 7852597349)) (node (lf 909407) (lf 945860937456959544) (lf 909407) (lf 909407)))) (node (node (node (lf 2483200005) (lf 3522863) (lf 882780298319003656) (lf 2483200005)) (node (lf 127004935774343) (lf 1117012567442522202) (lf 13960298570) (lf 127004935774343)) (node (lf 1908933) (lf 810740298346299432) (lf 1908933) (lf 1908933)) (node (lf 8389500973) (lf 9127583752) (lf 8389500973) (lf 8389500973))) (node (node (lf 3020136461) (lf 3375473) (lf 801717703512834060) (lf 3020136461)) (node (lf 129753983303820) (lf 1134986279256588304) (lf 1098992671576195142) (lf 129753983303820)) (node (lf 133605361344659) (lf 963864884029161516) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315731) (lf 122606686879780) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161436819) (lf 131954482479128) (lf 8707745989688981749780) (lf 14161436819)) (node (lf 31339772796951) (lf 136347495350296) (lf 31339772796951) (lf 31339772796951)) (node (lf 1024091) (lf 9150422829054728552500) (lf 1024091) (lf 1024091)) (node (lf 141303956283625) (lf 14966882372) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 33537050976269) (lf 1080971124630487086) (lf 97867675353126) (lf 33537050976269)) (node (lf 35738221977645) (lf 8855247889082935050268) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892455) (lf 9298140900131284402234) (lf 1892455) (lf 1892455)) (node (lf 2105473) (lf 891820484734795844) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 107761266884616) (lf 9597689991)) (node (lf 57727112224777) (lf 79168461275152) (lf 909824986230259762) (lf 57727112224777)) (node (lf 1053955576127045770) (lf 927833887450071080) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211047) (lf 1044909887320743944) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973579) (lf 3187075) (lf 8707745985290935238668) (lf 1140973579)) (node (lf 32439284441139) (lf 927827290380009496) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 1080958476085887020) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187076642734132) (lf 111057050353700) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 99516339626131) (lf 107212853215260) (lf 114360349671460) (lf 99516339626131)) (node (lf 31339772715033) (lf 116554675683352) (lf 31339772715033) (lf 31339772715033)) (node (lf 778327) (lf 963869282746941492) (lf 778327) (lf 778327)) (node (lf 16980599003) (lf 15571083368) (lf 16980599003) (lf 16980599003))) (node (node (lf 221199) (lf 13086752822) (lf 101166478721066) (lf 221199)) (node (lf 516143) (lf 954848888547180572) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 1117010363385823296) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3187075) (lf 114362498408518) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740061028098951421956) (lf 3391821) (lf 936856483759947784) (lf 9740061028098951421956)) (node (lf 102816082665643) (lf 756683906530738192) (lf 9002893914660080746552) (lf 102816082665643)) (node (lf 12322920488879339945998) (lf 9298140890235679752232) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129856946281) (lf 882810539720867852) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7600842263877932630150) (lf 810737552788455440) (lf 1098959680723779604) (lf 7600842263877932630150)) (node (lf 1482805) (lf 1134999473395925016) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248573974) (lf 7822257252446690033710) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 134705544077493) (lf 1004403883113906214) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5838675991) (lf 92369916264488) (lf 16375513124) (lf 5838675991)) (node (lf 136351858458792) (lf 756690503600504860) (lf 136351858458792) (lf 136351858458792)) (node (lf 1990885) (lf 117653516058678) (lf 1990885) (lf 1990885)) (node (lf 114852675792889672658419772) (lf 945860937054306354) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2214830105) (lf 981886984287633466) (lf 107764085456946) (lf 2214830105)) (node (lf 1728707) (lf 9150566931048665137180) (lf 1728707) (lf 1728707)) (node (lf 136905372803301) (lf 8855419056655101018196) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195157) (lf 122609641062482) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155653) (lf 3424537) (lf 134154378797172) (lf 155653)) (node (lf 4362346521) (lf 1135009371618508858) (lf 12348522552) (lf 4362346521)) (node (lf 14295801989) (lf 9150666010240467468316) (lf 14295801989) (lf 14295801989)) (node (lf 15638241449) (lf 9150666041026793046100) (lf 15638241449) (lf 15638241449))) (node (node (lf 9731907717) (lf 3162451) (lf 8707773004689676255240) (lf 9731907717)) (node (lf 102816082649227) (lf 6420241635954756255760) (lf 1098992670636671032) (lf 102816082649227)) (node (lf 131405666967695) (lf 9298239969427482083368) (lf 131405666967695) (lf 131405666967695)) (node (lf 1657395039200723048) (lf 114362028228620) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224996691971784712) (lf 981874338628845584) (lf 101165002326036) (lf 1224996691971784712)) (node (lf 33538661834789) (lf 94564442800152) (lf 33538661834789) (lf 33538661834789)) (node (lf 14430036119) (lf 7822347324439237607470) (lf 14430036119) (lf 14430036119)) (node (lf 9298262528114529304756) (lf 122609506500646) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 13745439023113) (lf 1134999476013858856) (lf 1044932977064558628) (lf 13745439023113)) (node (lf 1531963) (lf 756690505747988508) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 1117005965339246646) (lf 1892547) (lf 1892547)) (node (lf 140754468946164) (lf 1099000916571226162) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 1335443) (lf 3162411) (lf 666607514057605128) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 963886881576763476) (lf 16375513148) (lf 88255274378863047984037892)) (node (lf 14027382981) (lf 783718698434543656) (lf 14027382981) (lf 14027382981)) (node (lf 16040943819) (lf 108864469721158) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476885643) (lf 3514795) (lf 1062926485121433612) (lf 11476885643)) (node (lf 59926403915789) (lf 954842291477331984) (lf 8707755023276515573828) (lf 59926403915789)) (node (lf 47834460741651) (lf 94564442882092) (lf 47834460741651) (lf 47834460741651)) (node (lf 7852679251) (lf 882786897200971796) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 102265520603160) (lf 7453313349478921994260) (lf 5570207763)) (node (lf 93091568025198314593222676) (lf 954862082686615576) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 999919527894007962) (lf 98960341909556) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 113643749955258445950943288) (lf 12819251250) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550627475) (lf 95668450803758) (lf 1098986069003108388) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 6641611578635998052380) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693605) (lf 981886979388473402) (lf 7315693605) (lf 7315693605)) (node (lf 2105567) (lf 107764957872188) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 91268592222216) (lf 13221568645)) (node (lf 1035920284480454790) (lf 136350381572192) (lf 15839395948) (lf 1035920284480454790)) (node (lf 1044949476048404616) (lf 927833887449989160) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 132507057823917) (lf 105012487749640) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 86321394720901) (lf 3539313) (lf 7748461250260765179916) (lf 86321394720901)) (node (lf 11142112669538808283150) (lf 8855419019271705673744) (lf 1099005866386817128) (lf 11142112669538808283150)) (node (lf 8929206034056095482002) (lf 1135001672419377196) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306159701) (lf 105015306240036) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 15944596496389) (lf 756690501989851164) (lf 7748542319452104507412) (lf 15944596496389)) (node (lf 93696104730989123407855638) (lf 1080966172666970136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510256157) (lf 98962489475124) (lf 6510256157) (lf 6510256157)) (node (lf 16712114361) (lf 13556768842) (lf 16712114361) (lf 16712114361))) (node (node (lf 86322065875085) (lf 107214463828020) (lf 13960003622) (lf 86322065875085)) (node (lf 68723839311901) (lf 981870486713974812) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986798631) (lf 113256140750912) (lf 7986798631) (lf 7986798631)) (node (lf 8658034801) (lf 122609506746436) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 7231925392399170682888) (lf 13355835527)) (node (lf 128105521160329) (lf 1116971880478343184) (lf 9002902918560800620594) (lf 128105521160329)) (node (lf 5033730061) (lf 1080956277062369320) (lf 5033730061) (lf 5033730061)) (node (lf 16175194347) (lf 105012755988492) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301723143) (lf 3359103) (lf 8707773006888699510796) (lf 5301723143)) (node (lf 92487031301390908245950482) (lf 1134992876326060056) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470319301) (lf 9298276000423524368428) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576181) (lf 122609640030244) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136348821) (lf 1080953531236483100) (lf 114360618139684) (lf 117110136348821)) (node (lf 66524816023605) (lf 1135026961187029016) (lf 66524816023605) (lf 66524816023605)) (node (lf 1585337444088922144) (lf 1116991671688233012) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 16846250171) (lf 16375513183) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319063) (lf 10939531318) (lf 127554758180906) (lf 1319063)) (node (lf 96718788228421268288241696) (lf 1134992876326354972) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108807751488355205487820840) (lf 138546787385408) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178761) (lf 1044943978019749958) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 1099000918718709842) (lf 1106053)) (node (lf 6510092321) (lf 119859854393408) (lf 13960151096) (lf 6510092321)) (node (lf 12027736550504854511682) (lf 6641602578033813061672) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712016041) (lf 1135024762163822678) (lf 16712016041) (lf 16712016041))) (node (node (lf 2885787659) (lf 3424597) (lf 9002956938666584981512) (lf 2885787659)) (node (lf 8633859947400709554314) (lf 774698307187736592) (lf 945863679390810172) (lf 8633859947400709554314)) (node (lf 8191291231262545068174) (lf 783720899605282860) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419347177) (lf 1062954524816015372) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 88520417976457) (lf 1080953530431176720) (lf 13959856148) (lf 88520417976457)) (node (lf 64324987412517) (lf 810743593928343576) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711868629) (lf 954858784957300782) (lf 16711868629) (lf 16711868629)) (node (lf 8121147447) (lf 12819185706) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428900450345598996) (lf 837764099630121004) (lf 114361557778468) (lf 10330428900450345598996)) (node (lf 32439015923739) (lf 6641602571436743295004) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925283) (lf 1117009263874179126) (lf 1925283) (lf 1925283)) (node (lf 1056891) (lf 882806688410271800) (lf 1056891) (lf 1056891)))) (node (node (node (lf 872488965) (lf 3391789) (lf 7748299118475156291592) (lf 872488965)) (node (lf 30239724216359) (lf 1080980469741125716) (lf 115461874925636) (lf 30239724216359)) (node (lf 15638077639) (lf 9297942731852075089960) (lf 15638077639) (lf 15638077639)) (node (lf 15772246187) (lf 666607518017028104) (lf 15772246187) (lf 15772246187))) (node (node (lf 1155085) (lf 3309923) (lf 107761535320076) (lf 1155085)) (node (lf 11068532865973856059404) (lf 8043618164838932889616) (lf 945870284111102020) (lf 11068532865973856059404)) (node (lf 102158438020455122562727954) (lf 7600896322462261133356) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7718199347) (lf 114362028294164) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403094675) (lf 116561319460888) (lf 114359141892116) (lf 10403094675)) (node (lf 134702591025301) (lf 1135006070465789976) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510305365) (lf 1116991671687888948) (lf 6510305365) (lf 6510305365)) (node (lf 13872528070710125199416) (lf 14966784056) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14698373275) (lf 954870335063883822) (lf 127557308317732) (lf 14698373275)) (node (lf 68723839311931) (lf 9297942725255005323292) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906709733) (lf 1135009369000771642) (lf 15906709733) (lf 15906709733)) (node (lf 2056383) (lf 122608834625596) (lf 2056383) (lf 2056383)))) (node (node (node (lf 882786900221427845) (lf 3522871) (lf 8560036922513145774088) (lf 882786900221427845)) (node (lf 22542605918217) (lf 1117024659922944112) (lf 129757942218856) (lf 22542605918217)) (node (lf 5302214667) (lf 1116985074618122280) (lf 5302214667) (lf 5302214667)) (node (lf 9298240007368016167084) (lf 891817738707189768) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 6346382602072256233604) (lf 3342709) (lf 945832893065166860) (lf 6346382602072256233604)) (node (lf 131403384971431) (lf 756690501989793816) (lf 131403384971431) (lf 131403384971431)) (node (lf 5704933397) (lf 8855392013067104190508) (lf 5704933397) (lf 5704933397)) (node (lf 68727597867061) (lf 12818284580) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801187861) (lf 783715955829489692) (lf 1098992668220751892) (lf 46732801187861)) (node (lf 35737953558581) (lf 116553870213144) (lf 35737953558581) (lf 35737953558581)) (node (lf 1024085) (lf 927840485727911988) (lf 1024085) (lf 1024085)) (node (lf 16712016057) (lf 1704031) (lf 16712016057) (lf 16712016057))) (node (node (lf 87971467575444) (lf 1080962877555081268) (lf 8560118003799113007142) (lf 87971467575444)) (node (lf 68723570745373) (lf 7600896313666168111132) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638257863) (lf 981901273039798336) (lf 15638257863) (lf 15638257863)) (node (lf 8657969217) (lf 1062957277017636932) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 936849886690082824) (lf 7305658333200028598407)) (node (lf 1044936279962468488) (lf 6420169578360718196752) (lf 114361557811256) (lf 1044936279962468488)) (node (lf 892997) (lf 9150512894450206359592) (lf 892997) (lf 892997)) (node (lf 16040943823) (lf 12818939916) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745239183) (lf 94568939282476) (lf 9003074034455920082956) (lf 11745239183)) (node (lf 133602810945683) (lf 92362600939544) (lf 133602810945683) (lf 133602810945683)) (node (lf 14295802005) (lf 810743596881182766) (lf 14295802005) (lf 14295802005)) (node (lf 139104933028021) (lf 129757338239012) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 954862087519248530) (lf 1135014318951071772) (lf 13153894436) (lf 954862087519248530)) (node (lf 35737953443865) (lf 1117024657037197336) (lf 35737953443865) (lf 35737953443865)) (node (lf 942183) (lf 9298276004821570879540) (lf 942183) (lf 942183)) (node (lf 68727732084797) (lf 122607492366386) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1269903) (lf 136350381572150) (lf 114360618287146) (lf 1269903)) (node (lf 565315) (lf 954848889352650780) (lf 565315) (lf 565315)) (node (lf 13282196226605860028456) (lf 8043735292514105196622) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3178765) (lf 114362766843978) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 1099008066416705644) (lf 1597573)) (node (lf 319523) (lf 131954482479168) (lf 134152767569976) (lf 319523)) (node (lf 14430101703) (lf 7600833269868454576168) (lf 14430101703) (lf 14430101703)) (node (lf 7315742763) (lf 9298276025712291807322) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033385995) (lf 3490135) (lf 7453151215494289850380) (lf 5033385995)) (node (lf 33538124898341) (lf 9297942718657935556624) (lf 114362765885500) (lf 33538124898341)) (node (lf 16174948559) (lf 7822230229749414133804) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011731837160) (lf 1004393986301149204) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7674566190327676371080) (lf 107212852920344) (lf 134150351650836) (lf 7674566190327676371080)) (node (lf 64325524332597) (lf 954858784151683096) (lf 64325524332597) (lf 64325524332597)) (node (lf 1794139) (lf 963865984212058158) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 105014769451050) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 954857689941966892) (lf 111055640952868) (lf 1269787)) (node (lf 102816351084699) (lf 7600833263271384809500) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 1135026961187029046) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1007735) (lf 1004413779926663224) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1409392645) (lf 3440943) (lf 801715503818375176) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 117660831187030) (lf 13960265798) (lf 88859811120682653817520134)) (node (lf 1712325) (lf 7822230227550390878248) (lf 1712325) (lf 1712325)) (node (lf 8389533805) (lf 1004393985495842824) (lf 8389533805) (lf 8389533805))) (node (node (lf 24740957921293) (lf 3309929) (lf 127552744914956) (lf 24740957921293)) (node (lf 15839109290) (lf 79171280175120) (lf 9003056050843736145988) (lf 15839109290)) (node (lf 120410819158163) (lf 8855274919476792344620) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662515) (lf 1062972117538930708) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 10939531288) (lf 936856484565254164) (lf 14161207443)) (node (lf 134152566751380) (lf 116553870131224) (lf 134152566751380) (lf 134152566751380)) (node (lf 745557) (lf 8043618184630142189620) (lf 745557) (lf 745557)) (node (lf 16712130793) (lf 13153894463) (lf 16712130793) (lf 16712130793))) (node (node (lf 33537051025429) (lf 95663954616366) (lf 1099005860212703268) (lf 33537051025429)) (node (lf 33539064438813) (lf 7822230220953321111580) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906676933) (lf 9150539925943575281722) (lf 15906676933) (lf 15906676933)) (node (lf 1958111) (lf 129757338239036) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617319431) (lf 3277117) (lf 97865662087176) (lf 2617319431)) (node (lf 57727112241161) (lf 702640708586242064) (lf 936849889508655154) (lf 57727112241161)) (node (lf 120410416439435) (lf 837761896110571560) (lf 120410416439435) (lf 120410416439435)) (node (lf 1135039063399366828) (lf 114358336872456) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 774704907278172292) (lf 3449251) (lf 7453367388276404027404) (lf 774704907278172292)) (node (lf 1071961176664227982) (lf 85765531074584) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433477) (lf 9298122878036193493036) (lf 7852433477) (lf 7852433477)) (node (lf 112434676557187077582389300) (lf 122608700391460) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 83418980840614172431630340) (lf 107212853133340) (lf 801731996492808228) (lf 83418980840614172431630340)) (node (lf 35737953558569) (lf 138546787123224) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826911) (lf 8855392017465150701620) (lf 1826911) (lf 1826911)) (node (lf 8389615675) (lf 14966997074) (lf 8389615675) (lf 8389615675))) (node (node (lf 270359) (lf 1135014320561684532) (lf 9002893904764476096550) (lf 270359)) (node (lf 532543) (lf 9150422815860589019164) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 1135023662652096576) (lf 16577781959) (lf 16577781959)) (node (lf 17249018097) (lf 1099000917779185732) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9740061023700435124228) (lf 3293511) (lf 1044909887320457224) (lf 9740061023700435124228)) (node (lf 32438747504683) (lf 6346436645261274316816) (lf 936856486981173304) (lf 32438747504683)) (node (lf 1495254454881517580) (lf 963862685677174824) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 16040714415) (lf 860288693293219852) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222791) (lf 756694357259911184) (lf 882786895388770324) (lf 11745222791)) (node (lf 1089970077883973778) (lf 92365419511832) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1761367) (lf 95663954509870) (lf 1761367) (lf 1761367)) (node (lf 139104664461525) (lf 12819152934) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1677910035) (lf 92369916002344) (lf 14093533220) (lf 1677910035)) (node (lf 94300641436780481642561560) (lf 6641584557038233780252) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 106994141370981130044981282) (lf 1135009369000722486) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 68727329366077) (lf 1004411580500721714) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564815) (lf 102265520652346) (lf 1098992669697146922) (lf 1564815)) (node (lf 1614019) (lf 8043744272225569259548) (lf 1614019) (lf 1614019)) (node (lf 16712016103) (lf 1135020364117311566) (lf 16712016103) (lf 16712016103)) (node (lf 3490065) (lf 1062960569982378058) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 6789032397843495747592) (lf 1597575)) (node (lf 1400995) (lf 138551552344128) (lf 1703996) (lf 1400995)) (node (lf 14430036103) (lf 9150359772062875484200) (lf 14430036103) (lf 14430036103)) (node (lf 16040960235) (lf 9298276037806919712880) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476770955) (lf 3408225) (lf 76969840771084) (lf 11476770955)) (node (lf 59927477723179) (lf 810727104206766096) (lf 127557308317756) (lf 59927477723179)) (node (lf 131955422773392) (lf 9150395803058917769260) (lf 131955422773392) (lf 131955422773392)) (node (lf 1153054011597586640) (lf 14966489108) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 936836693155217544) (lf 107214061027352) (lf 9002812830075578630164) (lf 936836693155217544)) (node (lf 33538661720085) (lf 1135002771930857496) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003407855819) (lf 1135002771931267118) (lf 138003407855819) (lf 138003407855819)) (node (lf 2039929) (lf 909832139498405930) (lf 2039929) (lf 2039929))) (node (node (lf 10537361555) (lf 1080958479508570156) (lf 909834881834975268) (lf 10537361555)) (node (lf 855786745484361882) (lf 774704904257503260) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047258181) (lf 1135039055815114806) (lf 7047258181) (lf 7047258181)) (node (lf 115457138689183988937637950) (lf 1004418177973239864) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 909801896485879816) (lf 4630683653)) (node (lf 127005338427527) (lf 1135026963804553306) (lf 129755928952906) (lf 127005338427527)) (node (lf 1613961) (lf 8855247895680004816936) (lf 1613961) (lf 1613961)) (node (lf 139104396091627) (lf 14966390792) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 80999653353768227677749252) (lf 3441009) (lf 9002812825677532119052) (lf 80999653353768227677749252)) (node (lf 15839109260) (lf 8043735258429244735504) (lf 1062963874825601098) (lf 15839109260)) (node (lf 8929206034056162730178) (lf 981879282807078956) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315699) (lf 516132) (lf 16846315699) (lf 16846315699))) (node (node (lf 7748434236364146507923) (lf 136350381572120) (lf 9002893894868871446548) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 138546787041304) (lf 65424767508519) (lf 65424767508519)) (node (lf 745501) (lf 9297996781644673400884) (lf 745501) (lf 745501)) (node (lf 17249018101) (lf 13289119814) (lf 17249018101) (lf 17249018101))) (node (node (lf 1946329101) (lf 1116988376039227438) (lf 101166210285606) (lf 1946329101)) (node (lf 35738221977629) (lf 9150395794262824747036) (lf 35738221977629) (lf 35738221977629)) (node (lf 7449944167) (lf 1116994970223116346) (lf 7449944167) (lf 7449944167)) (node (lf 8658067577) (lf 1004411581708681284) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 13959757832) (lf 10134560903)) (node (lf 57728185999369) (lf 79169132363792) (lf 114361155158066) (lf 57728185999369)) (node (lf 1053962173196812426) (lf 954855485616947240) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 1062954524547579912) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973575) (lf 3219847) (lf 9002893890470824935436) (lf 1140973575)) (node (lf 32439150206995) (lf 954848888546885656) (lf 32439150206995) (lf 32439150206995)) (node (lf 12544308434414017740820) (lf 1116987273641721900) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 139104933028083) (lf 122609103093796) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 117108525670547) (lf 927831143905607708) (lf 1044926379994693668) (lf 117108525670547)) (node (lf 66524279136297) (lf 1080980466318344216) (lf 66524279136297) (lf 66524279136297)) (node (lf 778319) (lf 981883681256456244) (lf 778319) (lf 778319)) (node (lf 16980598971) (lf 15839256684) (lf 16980598971) (lf 16980598971))) (node (node (lf 188431) (lf 113262784528438) (lf 11408998442) (lf 188431)) (node (lf 1564859) (lf 981870486714056732) (lf 1564859) (lf 1564859)) (node (lf 1908841) (lf 119853210615872) (lf 1908841) (lf 1908841)) (node (lf 3219847) (lf 114362497622086) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92918464454791) (lf 3490125) (lf 7748515291257270468616) (lf 92918464454791)) (node (lf 96218878664843) (lf 7822176171160722800656) (lf 936859785516105784) (lf 96218878664843)) (node (lf 114912858300615) (lf 1080956277062631464) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132323242088) (lf 1004410478438940684) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1187857) (lf 89619861782544) (lf 7231871355800711905300) (lf 1187857)) (node (lf 33538930286643) (lf 810742494416699416) (lf 33538930286643) (lf 33538930286643)) (node (lf 14430134471) (lf 954858784151830574) (lf 14430134471) (lf 14430134471)) (node (lf 9298276040563618513108) (lf 122606687060006) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5838921751) (lf 92365419733032) (lf 828760191729549348) (lf 5838921751)) (node (lf 16644513972) (lf 7600815248872875294748) (lf 16644513972) (lf 16644513972)) (node (lf 1876163) (lf 6442975286) (lf 1876163) (lf 1876163)) (node (lf 139105067245805) (lf 1044940128856637490) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 2214830097) (lf 102265520914490) (lf 111062620389426) (lf 2214830097)) (node (lf 1613893) (lf 9298140883638609985564) (lf 1613893) (lf 1613893)) (node (lf 16175145189) (lf 9298140914424935563348) (lf 16175145189) (lf 16175145189)) (node (lf 3277077) (lf 127557309030504) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155655) (lf 3473689) (lf 134155385569396) (lf 155655)) (node (lf 6509830169) (lf 1135014320964337722) (lf 107764488110136) (lf 6509830169)) (node (lf 1026937276495052932) (lf 9298239962830412316700) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712081641) (lf 9298239993616737894484) (lf 16712081641) (lf 16712081641))) (node (node (lf 11342520453) (lf 3195219) (lf 945870280084570120) (lf 11342520453)) (node (lf 129205167055019) (lf 6641602564839673528336) (lf 9002956965054864048184) (lf 129205167055019)) (node (lf 131405532717255) (lf 9298275998224501112872) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200706664) (lf 122609506287628) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224996691971768328) (lf 981891930814890000) (lf 9932603412) (lf 1224996691971768328)) (node (lf 33538661834773) (lf 1080958476085461016) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116066455) (lf 927837187193028654) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298276040562678857908) (lf 1004418176765280294) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 18143619751945) (lf 783720904101576748) (lf 1098976173398310948) (lf 18143619751945)) (node (lf 33539064487979) (lf 8855193845887406506012) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892515) (lf 981901273039798326) (lf 1892515) (lf 1892515)) (node (lf 140754468946156) (lf 105015708975160) (lf 140754468946156) (lf 140754468946156)))) (node (node (node (lf 1597587) (lf 3244331) (lf 81372987424776) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 981901280086278228) (lf 108864805060676) (lf 88255274414891845003001860)) (node (lf 1630405) (lf 7822203205952626606120) (lf 1630405) (lf 1630405)) (node (lf 16040943787) (lf 127556167467103) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624369291) (lf 3539297) (lf 93467883945996) (lf 13624369291)) (node (lf 59927477723149) (lf 981863889644208144) (lf 936859786321412164) (lf 59927477723149)) (node (lf 102158438020456222141603906) (lf 1116987273641377836) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679219) (lf 891817739512496148) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422740499) (lf 10939269144) (lf 936849887495389204) (lf 3422740499)) (node (lf 101716973740181) (lf 98962489376792) (lf 101716973740181) (lf 101716973740181)) (node (lf 1126021967331868826) (lf 954862082686631988) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 13872528070710259515448) (lf 14966734898) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698111123) (lf 837765199141748782) (lf 114362765885476) (lf 14698111123)) (node (lf 35738222026805) (lf 783712101364776988) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852564549) (lf 102261024358458) (lf 7852564549) (lf 7852564549)) (node (lf 2105535) (lf 107758515421244) (lf 2105535) (lf 2105535)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 6789149491433807593480) (lf 10000375941)) (node (lf 1035923583015338118) (lf 136352529055840) (lf 16376266868) (lf 1035923583015338118)) (node (lf 1663051) (lf 954855485616865320) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 122604673794056) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95117487743109) (lf 3178869) (lf 8560117989505461846028) (lf 95117487743109)) (node (lf 11142328850567594852366) (lf 9150566924451595370512) (lf 9003056058540317540434) (lf 11142328850567594852366)) (node (lf 1744981) (lf 7822347323339725979692) (lf 1744981) (lf 1744981)) (node (lf 68727329415221) (lf 122607492284452) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29139004497941) (lf 756694358065217564) (lf 8707773011286746021908) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 1116994970222805016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1024097) (lf 1080962874132135988) (lf 1024097) (lf 1024097)) (node (lf 17249018089) (lf 14966931530) (lf 17249018089) (lf 17249018089))) (node (node (lf 88521223348365) (lf 981891933230809140) (lf 127554489745446) (lf 88521223348365)) (node (lf 33538661785629) (lf 1116978477548355612) (lf 33538661785629) (lf 33538661785629)) (node (lf 6912794663) (lf 1117005965339246656) (lf 6912794663) (lf 6912794663)) (node (lf 8658034785) (lf 945863686705791044) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 9002812823478508863496) (lf 11208417415)) (node (lf 101166412513416) (lf 1134986279256260624) (lf 9002920932959310135346) (lf 101166412513416)) (node (lf 893003) (lf 1116985074618204200) (lf 893003) (lf 893003)) (node (lf 16175194343) (lf 122604942032908) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301985295) (lf 3383707) (lf 9002920912068589207564) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 774711497837576216) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 117112149942421) (lf 6862999539014284247086) (lf 117112149942421) (lf 117112149942421)) (node (lf 134706483601589) (lf 127556167467044) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136283269) (lf 1116982328255512604) (lf 11945787428) (lf 117110136283269)) (node (lf 31339638497305) (lf 131948912312344) (lf 31339638497305) (lf 31339638497305)) (node (lf 843877) (lf 1135006070466150452) (lf 843877) (lf 843877)) (node (lf 16846119099) (lf 860288695843356722) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319055) (lf 13087014966) (lf 129753781469226) (lf 1319055)) (node (lf 11806492703664705601568) (lf 927827291588378652) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282160193960349040680) (lf 1117024657037197376) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211529) (lf 1062972120894373958) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 1062977062656868447) (lf 1138821)) (node (lf 10805813393) (lf 10939531328) (lf 115461069619256) (lf 10805813393)) (node (lf 12027664488512300269574) (lf 774711498508697640) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9150666052579048063144) (lf 1080983764853325914) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5033271307) (lf 3359063) (lf 666609713080860684) (lf 5033271307)) (node (lf 8633913990596238000266) (lf 9150359758868735950864) (lf 1062957271447273532) (lf 8633913990596238000266)) (node (lf 8781650092566125297806) (lf 810742494550982700) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057856721) (lf 1062972117002059788) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 114908697043081) (lf 1116982327450206224) (lf 115458653700116) (lf 114908697043081)) (node (lf 64324987412501) (lf 95661135872024) (lf 64324987412501) (lf 64324987412501)) (node (lf 2040023) (lf 8855392014166615818286) (lf 2040023) (lf 2040023)) (node (lf 7986667575) (lf 11409285162) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330428896601853558792) (lf 94568939257900) (lf 1044936275599491108) (lf 10330428896601853558792)) (node (lf 67623924949035) (lf 774704901438930972) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990851) (lf 1135023662652096566) (lf 1990851) (lf 1990851)) (node (lf 1056887) (lf 1004410481391730744) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1409359877) (lf 3457325) (lf 9002677715489687502856) (lf 1409359877)) (node (lf 30239724199943) (lf 1080980471888609364) (lf 127556503011396) (lf 30239724199943)) (node (lf 1908935) (lf 810740295527727144) (lf 1908935) (lf 1908935)) (node (lf 9224444023324234301610) (lf 105012487553032) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740152582155) (lf 3342691) (lf 108861046964236) (lf 24740152582155)) (node (lf 11068532865973856010252) (lf 954842291477413904) (lf 1062963874422947908) (lf 11068532865973856010252)) (node (lf 102158438020456222074355730) (lf 7822257251347178405932) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577896691) (lf 114359142178836) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 117658683621400) (lf 1098959680723976212) (lf 12013707411)) (node (lf 101167217918100) (lf 102258474139672) (lf 101167217918100) (lf 101167217918100)) (node (lf 794715) (lf 1135006070465806388) (lf 794715) (lf 794715)) (node (lf 136905775554793) (lf 1564732) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8043618171440365453450) (lf 981880387217866798) (lf 134154378182692) (lf 8043618171440365453450)) (node (lf 33539064504365) (lf 810733698457960476) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443580645) (lf 9298086856935755857978) (lf 16443580645) (lf 16443580645)) (node (lf 2023663) (lf 14966980668) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1105927) (lf 3277113) (lf 93467615510536) (lf 1105927)) (node (lf 57727112241189) (lf 1117024662070427760) (lf 134155988795496) (lf 57727112241189)) (node (lf 58829979639883) (lf 1134999473396039720) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080994218402152620) (lf 1004411577682149384) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 702640716170477700) (lf 3252619) (lf 1062926485121630220) (lf 702640716170477700)) (node (lf 855780147877691534) (lf 774704900767711256) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158341) (lf 9150539918246993887276) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528305913909) (lf 14965768228) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 83417800140907063963435012) (lf 810737553593761820) (lf 8560235087493820203028) (lf 83417800140907063963435012)) (node (lf 31339772813353) (lf 6442975256) (lf 31339772813353) (lf 31339772813353)) (node (lf 696349) (lf 9150512901047276126260) (lf 696349) (lf 696349)) (node (lf 9445854497302812360888) (lf 1827024) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 87971467575436) (lf 1116991674574110772) (lf 114360349851686) (lf 87971467575436)) (node (lf 95509714816837451367415836) (lf 7822257242551085383708) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15638257831) (lf 116554675683392) (lf 15638257831) (lf 15638257831)) (node (lf 8657838145) (lf 1062957271447494724) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1122313) (lf 3342661) (lf 8560117987306438590472) (lf 1122313)) (node (lf 1044936279962468488) (lf 6641530507245635469328) (lf 1044936275599523896) (lf 1044936279962468488)) (node (lf 565261) (lf 954855486422417448) (lf 565261) (lf 565261)) (node (lf 16040943791) (lf 9396019212) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892722831) (lf 13087014947) (lf 9932406804) (lf 13892722831)) (node (lf 133603213598867) (lf 92363272028184) (lf 133603213598867) (lf 133603213598867)) (node (lf 16443416725) (lf 9150395804158429397038) (lf 16443416725) (lf 16443416725)) (node (lf 136905641205973) (lf 134153237332004) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 954862087049461892) (lf 774711505823563816) (lf 13288128548) (lf 954862087049461892)) (node (lf 66524816023593) (lf 1135039055815114776) (lf 66524816023593) (lf 66524816023593)) (node (lf 843843) (lf 954865381221548086) (lf 843843) (lf 843843)) (node (lf 68727732019261) (lf 882810542271004722) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1564827) (lf 136352529055798) (lf 936856486041649194) (lf 1564827)) (node (lf 581699) (lf 8855392004271011168284) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 954876377143345230) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375377) (lf 114362766057546) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 5460866824533992112136) (lf 1138823)) (node (lf 352291) (lf 136350381572160) (lf 13153894460) (lf 352291)) (node (lf 15503843527) (lf 7822194198753371848744) (lf 15503843527) (lf 15503843527)) (node (lf 8255266891) (lf 1117024657037197408) (lf 8255266891) (lf 8255266891))) (node (node (lf 5033517067) (lf 3539287) (lf 8707529812508821061644) (lf 5033517067)) (node (lf 24741897609229) (lf 7822230214356251344912) (lf 1062960569982206012) (lf 24741897609229)) (node (lf 14027448465) (lf 8043591158634331406380) (lf 14027448465) (lf 14027448465)) (node (lf 1085498367919587536) (lf 860280997248581652) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 936828446616682632) (lf 94568939094040) (lf 801722101559345172) (lf 936828446616682632)) (node (lf 31339638464533) (lf 95663954444312) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107586635) (lf 9298140893534214635566) (lf 6107586635) (lf 6107586635)) (node (lf 16577880279) (lf 882810541734133802) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959660571) (lf 981879287706239020) (lf 13959135268) (lf 3959660571)) (node (lf 138001260109995) (lf 7822194192156302082076) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 136347495694390) (lf 1876069) (lf 1876069)) (node (lf 1007727) (lf 114362028589112) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483134469) (lf 3457327) (lf 828737101985251336) (lf 2483134469)) (node (lf 96218610196615) (lf 1080981571400237142) (lf 127556637229126) (lf 96218610196615)) (node (lf 15638077637) (lf 7896017203845363302440) (lf 15638077637) (lf 15638077637)) (node (lf 68727060930605) (lf 860280996443275272) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1946296333) (lf 3342697) (lf 129751768203276) (lf 1946296333)) (node (lf 129753983303820) (lf 1080943082922835984) (lf 9003074065242245660740) (lf 129753983303820)) (node (lf 133605361377491) (lf 927836086473326636) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 1098983322371915796) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013756563) (lf 13087014936) (lf 7748515297854340235284) (lf 12013756563)) (node (lf 134152768102548) (lf 6442893336) (lf 134152768102548) (lf 134152768102548)) (node (lf 8389353557) (lf 837768493180338228) (lf 8389353557) (lf 8389353557)) (node (lf 136905775456441) (lf 13154902084) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 4093878299) (lf 107214061436974) (lf 1099008059235991588) (lf 4093878299)) (node (lf 68723570860077) (lf 8043591149838238384156) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443547845) (lf 9298113878533520130106) (lf 16443547845) (lf 16443547845)) (node (lf 1958079) (lf 134153237332028) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 101164197019656) (lf 4764803079)) (node (lf 31338833158153) (lf 756683904919994384) (lf 9002839868166017318962) (lf 31338833158153)) (node (lf 1053962173398212802) (lf 9150422822457658785832) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 122609506254856) (lf 1957999) (lf 1957999))) (node (node (lf 774704907479523460) (lf 3506553) (lf 936856484028383244) (lf 774704907479523460)) (node (lf 8781505959233624260750) (lf 837755296490422296) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704818709) (lf 981879283209945132) (lf 5704818709) (lf 5704818709)) (node (lf 112434528969722038816768052) (lf 122608834625572) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83418980840616371454885892) (lf 837759151358033948) (lf 828753594659684388) (lf 83418980840616371454885892)) (node (lf 35737953558553) (lf 1117005965339246616) (lf 35737953558553) (lf 35737953558553)) (node (lf 794719) (lf 9150539922645040398388) (lf 794719) (lf 794719)) (node (lf 16980599027) (lf 15570821224) (lf 16980599027) (lf 16980599027))) (node (node (lf 270351) (lf 102265520603190) (lf 1044949473900167206) (lf 270351)) (node (lf 516155) (lf 9297996768450533867548) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 117654187327552) (lf 16577781927) (lf 16577781927)) (node (lf 141304157634800) (lf 909835989198389318) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 9740061028098481635332) (lf 3342663) (lf 1062924286098374664) (lf 9740061028098481635332)) (node (lf 90068884478223274941366282) (lf 6641584550441164013584) (lf 7748515317645549535288) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 9298122875837170237480) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 105012756185100) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706439) (lf 774708755769425936) (lf 114359141695508) (lf 13892706439)) (node (lf 8929061900174174208146) (lf 1080956277062172696) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 65426781003847) (lf 1116988373153005614) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461493) (lf 14966636582) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1677910023) (lf 954870334661230632) (lf 15570108452) (lf 1677910023)) (node (lf 136901614280873) (lf 756690502929416220) (lf 136901614280873) (lf 136901614280873)) (node (lf 1892581) (lf 113254932676662) (lf 1892581) (lf 1892581)) (node (lf 8389566525) (lf 909832140035276850) (lf 8389566525) (lf 8389566525))) (node (node (lf 8191210140627507527822) (lf 107214866481210) (lf 101167015591986) (lf 8191210140627507527822)) (node (lf 1630403) (lf 981870487116922908) (lf 1630403) (lf 1630403)) (node (lf 136904835915945) (lf 963886874932985940) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522833) (lf 1062972121162809418) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 7231754255613330292744) (lf 1204363)) (node (lf 1466531) (lf 963883583041880142) (lf 14093533244) (lf 1466531)) (node (lf 127008023109831) (lf 9297933724652820332584) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 14965792804) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624254603) (lf 3440993) (lf 882782497342259212) (lf 13624254603)) (node (lf 59926403964941) (lf 9150395787665754980368) (lf 134154378182716) (lf 59926403964941)) (node (lf 1728595) (lf 9297969755648862617644) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 860285395295158292) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 107214463729688) (lf 828743699323617300) (lf 1204243)) (node (lf 64325524299813) (lf 98959670804504) (lf 64325524299813) (lf 64325524299813)) (node (lf 120410684874907) (lf 9298239972726016966702) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528440393833) (lf 1062954526829281322) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537361547) (lf 1116987276527599660) (lf 945863679390810148) (lf 10537361547)) (node (lf 1126004372998078634) (lf 8855211860285916020764) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047258149) (lf 1135043453861691446) (lf 7047258149) (lf 7047258149)) (node (lf 2105595) (lf 1044940129259290680) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630814725) (lf 3227955) (lf 114358336389128) (lf 4630814725)) (node (lf 783718705347707014) (lf 1135026965952036954) (lf 134153975529546) (lf 783718705347707014)) (node (lf 1908945) (lf 9297969753449839362088) (lf 1908945) (lf 1908945)) (node (lf 132507057873069) (lf 860285394489851912) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 86321394720907) (lf 3457393) (lf 828739301277106188) (lf 86321394720907)) (node (lf 1433647) (lf 954842292282884112) (lf 1098992671844630602) (lf 1433647)) (node (lf 8043744303020015894674) (lf 94564442964012) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16309182643) (lf 1564708) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220629) (lf 136352529055768) (lf 7748524305053594992660) (lf 1220629)) (node (lf 30239992635415) (lf 102258876825624) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389353501) (lf 927840484519837748) (lf 8389353501) (lf 8389353501)) (node (lf 141303956283577) (lf 13288333382) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 4093878293) (lf 1135002774548742190) (lf 11140562982) (lf 4093878293)) (node (lf 68723839311925) (lf 9297969746852769595420) (lf 68723839311925) (lf 68723839311925)) (node (lf 7986815079) (lf 1135009369001033786) (lf 7986815079) (lf 7986815079)) (node (lf 8658067569) (lf 909834889686761540) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 127552476479496) (lf 11208302727)) (node (lf 101716168335497) (lf 954842291477086224) (lf 1098976173398392882) (lf 101716168335497)) (node (lf 8634058124478159274122) (lf 963862685005905960) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 1062972116733624328) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154255887) (lf 3391869) (lf 936859782563315724) (lf 3154255887)) (node (lf 63225878454323) (lf 85768349646872) (lf 63225878454323) (lf 63225878454323)) (node (lf 14295916741) (lf 1135001672419639340) (lf 14295916741) (lf 14295916741)) (node (lf 136905641320661) (lf 13960208420) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 117110136283283) (lf 981874339434151964) (lf 1098969576328445988) (lf 117110136283283)) (node (lf 66524279136281) (lf 1117009263874179096) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 9150566944242804670516) (lf 1827035) (lf 1827035)) (node (lf 16846315739) (lf 15838576735) (lf 16846315739) (lf 16846315739))) (node (node (lf 778255) (lf 116561319460918) (lf 107763548586026) (lf 778255)) (node (lf 1564847) (lf 85768349941788) (lf 1564847) (lf 1564847)) (node (lf 66527500754985) (lf 1135026961187029056) (lf 66527500754985) (lf 66527500754985)) (node (lf 3285391) (lf 122609506762822) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9731907719) (lf 3359055) (lf 8707745983091911983112) (lf 9731907719)) (node (lf 129204361732267) (lf 8043537100045640073232) (lf 945870283305795640) (lf 129204361732267)) (node (lf 131405666967755) (lf 1116985074618466344) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577380161132323242088) (lf 891817738975625228) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10035172900632860393480) (lf 837759150552727568) (lf 7748380189865518874644) (lf 10035172900632860393480)) (node (lf 31339638579237) (lf 94561624227864) (lf 31339638579237) (lf 31339638579237)) (node (lf 16577650899) (lf 95663954591790) (lf 16577650899) (lf 16577650899)) (node (lf 9298276040563618513076) (lf 1004410480183771174) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14429642899) (lf 107213658783784) (lf 97860561813540) (lf 14429642899)) (node (lf 136351858458792) (lf 7822176177757792567324) (lf 136351858458792) (lf 136351858458792)) (node (lf 1876131) (lf 131948912050230) (lf 1876131) (lf 1876131)) (node (lf 141304224719085) (lf 1062954527366152242) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4362346525) (lf 107214866743354) (lf 13960101938) (lf 4362346525)) (node (lf 6778691653) (lf 1080949679992864796) (lf 6778691653) (lf 6778691653)) (node (lf 132506789388457) (lf 1080980466318442580) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293461) (lf 127557308317791) (lf 3293461) (lf 3293461)))))))
set_option maxRecDepth 524288 in
private def p37485 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c129dcc4db09a64ac29dbc75d073d4ed6143839ea71f4e3c8cf84cd21e915962ab8564a767199c3328594a763227c469c8d511a5318663093b115de0d6457653b186e20d7c6214c6186e60d741b78b3098bf317462f84a118c14ebe2e7860ea3b3017c021808aa3ab118c23890e6a2031ea43c04b3b87da00f40aa937f0801130635f84c095f32cec57c500d8fa6191c3c14fd5a202476426891d49d733ae480684d11fa94a8689792a109a24a429d6d233222a134492544c1827613025a9c54f0a8230025a3cb53168e0ea458453ab8fa64d049cc859498cf0fe43168594989b161400e824487430f741d04b3b96760db41ab8c4c9677319c1ad8d8095f32cec57c835516a54ea609884c2a74f005400e808aa74b006404553a38ac2144a9d0c2f900520a149cfc1a907454e7602f8244a737157c2b084bca733175c2e987b8a72f09ec1cf42e584320b929cac2a721314e4e1fd813109814e463ae83a0a71f135c26490f8a6831f4c9a052f187f61302457c8b50fd322643f448338436173c12047e3a5e220ca354c0df059117162e286a9068215d411a87e3115d0e8e1ee83a2a71b0f743ae83a2a71706840e753898c5a02a41475387841e032408c42d587be0b529c2c59d0bd14e0e16890db8ce619bc2ca50d5842e023413c4d2d9a5a435423090daa1cb167420050d588ce34b6872846d21a92cae96f8b2b270634941b88d2ca7070d5c1af8d4896574b7c5958b1f06b22c8a9c0c217012e09e2436c89910d91ffe44c87fea6ff21bc400c85710014df62c085830ed14abe2ec92aea6f7197c1ed80df058d4de632f86370d054dde3e183e48f170324061878b00c600a29bac825102d4dce9aa87d10f711d261fb85630ac2108a39bc7370e921ee213bc09704ed20f646d883c823b18e431a8cde822f04740f38116a6e303bc08a536fa6de16a42d292b6a6df468c2d091a4a6db04ec262434587b20d129b5c7e710d14d1e1ea9346a6d30fdc03280f908454d9e04f8458a6cb068c0cf8458a6c7158432a8029033a07da9b0c85926bf239c419535da5e221fa9aac7590eae1652970c0ed0235035e8b991c5049a4172069c0d3001e035a121c21b04854af604f845aa55f086c97050e9a48a118c91d50dfa1be4abc9aa92a6a1bf437c232846321d1437e95e847121bd4d6e314845b08ae00843af8594a6b316bc3a1860ea6af1d6c3c3535588d6118c86b448f8ac603e42475353813e11729a8c75f0966149a9a7c5ad0c42193a9a6c0ed022d4d2e43088a3914a228a9a4c3d906aa4d1e10683e8a68b011c9768028a6870f743b293418cca1ee299fc55f07ba1d9c3dc533d8dd61e1299dc6bf02760bd20e9c6af0b2a1c4c38141d183a2078c0e95339861e136c0918156a66f167c11353358b8e01642095333849a4cc6112932f80ea237640c87e791ba1f9a996c66b0d314cae18f82a304514ca6109881710ce22c411384010d9e17a2993c75d0f714c9612d8224a6471f6c433532184260c7c14a8228a63f03340e281c703ed4c7618f87750db11f7e3ef88c90db121e643c88db102d4c6e34686890f714c6635e876705ed4c5e269812502ad4c562d4832304514c4e0ab931190361ff645c87fca61f1cbc39d87b8a61b05ec38581910e564c2e40488a511ad4c26277816ca60f19a434c53058cd60b52981c3d902f21c341a3872b2603211447388d082e31d6c293416d82e200440b652ff813a033297ec7350e8e1ee297dc3f925f51a762e7826100ce091234bc6970f461a7297dc62d0152116a97cc765073d4bb6096812b03ed20869768820891f19d424752f787be0b4a966c5630cea124a3c5c1c5038e030c0fb812b25991e263c4879f0f154b3610d80cf005207140e392cca5b7087c19592da9047158c24747e38fc6208a43ac89910e94bd62339228a5e71e7434288e525e3239c45d487191b621e23edc7db10e14bbe43892ed91b622c2467c3f5119d209646d88249167170420847dd8fba22ca420c7df108121ce3ee8872919f16dc2788406859f0f7c167483f91b62082413c83f119e209a975c5c30bd14ba645087f391821fca32ac17f030200a2328c6550af21942973c75b0346149a972c0df02094b8e34c85ad0d354b86035824487cf0f541f34707864e04bc17a470180fa020c01443698e0e15ec380435386a60d941a6836118990d4e1a98d81069e319a1a9c35306d2310a96fd2df25c20dac1a98b30a5c34b7c6c0835116a54b7e1b2834d06c62cea6d2d0a7054a479a65ed09922f20a7c8b04cb1997a0eec1d38cb1196614b46574cbda5be36941d78cbd0a5a32fa6d2cda70a5a369296fccb925bb0ebc6d152db825e1ad417a52d983ca07ac0e752d7833e068c22e52d583ce07b40e750cf88da11bc86742258426089292bc21b0b06091a8c8d19125aa495a92ad25525ae0bf41889182a5af497417f9196a17742ec84e830d21a14b5696a919b05fe497a8c8d191062a0bf41889186a5a74b4c18a831122f54b56181831922fd49ce8b5830d23f1495e9399191a3220c2418f917ca32346441829256a5a745a418f9214a4e74624929830d24e54b461b18365127d495692a918d060a49b2967c063259b019c0fb508f8092101a80bd2cd202e00b4018908ea02f4b348128037202d4b36017803500764062965c29d05464582964c20d07c9) (ReplayFast.packedGroup 6 0x197c9d0546384f650b40f6938ca8c30f143e183e6a7ef4fdc081545f977a15246b2545d81be040aa2dc7ab07455166311828aa8a319ac076869b28a2046aa2bc20d0f9e1592a2ac8b910b5514e10480b9286151461319304a7bf15949ef8190a89f08ac135544d859e0b54337828e8fe320143f8544b844e512640f886ea88f4ba42b2462f84fe18baa22c083018e045aa21c3e528834fec0c8543f8ece14aaa1ec60b0d3550ee3228594a873031c0608028a86f1c3c0be84faa86b037ca185433808e033aa18c3e72822040aa17c0eb023550ae32f942aa85b09ec97b542ba83250043415429835a14a2a13c089022d50963058696a84703bc08d542181da4e1aa0fc05f048510ce07784910d3610cc08d541d82f60642a0dc1a30a5104560f68114a7fb10c408d53f9896205c298ad3fd0d051e463aa93150cbe09d445d935f10a24fe41634687835a1d9c29446818d0e1e44340541983fe504aa0bd40b282b21844518564a8271f341f354118fea2182a07c56109624b9aa06c0ed25ed0abe1f382af105e217aa05c7cf07cd502607693f2a80f22fc3425405813e0352a01c75b0a51500643188c4a7ff02ec31c82aea7fb230c2b253fb901221829fcc1db0725230e45188c2a7ef21fc3f753f581da09ec9f9c66b25ed4fc633a92f6a7df198c16453ed815a4fae31882b68fef04143fb8684a7d3224427c53cf84aa45da9e4d213240e11c4854405d8346357a02dc05b00ba07da409c00b10254ed62d6860ea757078445553a182061a0c3fbc7f711894e5e3348490a72b005c04553838b4e4f329bcc5ad275d4dde0708104a6b745b42d3917aa693133c884534189361a5a99ec66b05a14ce609d86bf05ed4cde10d93aaa667087c9d0478b808e1e2a994c5a726514c7e023931e85a7086c16945c5842a1712995c3df27054c860189332a63b086c9e453158f7e4de2981c5a926394b961af9302a5930f749e750e587be4ed257cc03321c923ae3ac934091d30a8c9ca46a987b61aa2473c3df272d23966308af891c30f549bb42778c3609da459c3ef1165237e01d931491b716a499048d584264cda464c7cf269123061fc935a914b00f499c48998fa24cf2170c21905c10886109822087d30f541f442c787b60b1a13cc21704f111461f8845091070824972440d87de1032209c3ef08250d1e1ec8346846b085411a4233842a08ca164c3db05910b161ed82c486930f641a4434387b20d0a113c213044d088e10982228453084c11442e784320b9a171c21905c521961ea92c887cb0f541f243e387aa0f8a1f0c3d507c112ae1f984aa881f0fbc207441187de1042253c3f3094d12be1f984ae89530fcc254447b8aba11ea407c865101d218e4328862909b2194426483b90ca20ea3fbc8650fed078645281e090172294405487d914a21f242bc8a511051fd645287f490132294404481f90ae207a3f5c8570fd5002e44c800a9113226444448bf918222fa440c8c1110120de4608836905f2304417488d91aa2232421c8d51085224646a88909173238446f487b91c221ea416c8e1105922a647388a88fc3239c3f0488f91ce223a43fc8e710fd21464738850908b239c42248ad9172232242ac8b910a9213e45c884e902b236c40a47d991b61f62442c8db11091e76475879c915723a43ce48a991ca1e722bac8ab0ae920564548574902722b42ba41e190260782408c81103c1203e40a81e0901b203c0f047e1901a0782005c7e100151f663ec800a87af084c2d0932a87230f5c1c8439387ae0e4a27cc55b09f113ee2ad84fa895b0fcc25653c787ea4f1a9e1c55f27854ede1ee93b682e3157c0b8539d84364e72847c3f5211d319e10e8c66a7230f749c853a987f64ea29a3c7cf268d4e0630d9380a6cb0fe49b2536787f24d9a9b6c6bf26d94d4e1fc9352a633087c98c52bd87f24af299ac3ef26694d462af9350a60b0f7c98252f987ba4be2168c3df05a10b5e1ef82d68927158c2494289843a0a22146c21d05190a2e10e828aa7830fe484745238abe148a203c3f5080d117e1fc845e88b30fe422c445787f2115a383c21f0e0d12362b1848c8917158c24544918ac6124225ec3fb09790e961ee83a4873f0f741cf439d87ba0e72122c21b0489090610d8240848f086c123428f843a0a3a178c21f05e10bd610f82f4898b0fec26244bf87f612fa11fc21b047d14262b0850885f3087c17c42f3843e0bca17bc21f05ed0a4610e829088470fdc211445b87f2116a22ec3f908b9130e1fd84c28a57157c29545278abe149a292c55f0a4914a62af8528a5af0fe496b539b87ee4f029c4c3fb2735313610e93888b27164c626533b843e4cea34ec21b0d39233e02588cea7cf010c9d28168a7cb45ec26d916ca7c719ac34d53e18236018c12153df913e201646a8804a7bb076c0e142d3847e09142e982d2a7b70b3c07a80ed01154f6601e8400a7af055c9bf8400a7ab13bc1b453d3909622564528894908f235442353d18cd61a529e7c27b07394f3636b90fd880221b44654fd5a1fa3f529e5c7ff11954f2603193bd04854f1e2da8406a78b18f43218594a78706ac0b853c180d6176421153bf843e1d743ab82f8a77b03d4078802888030fb420051d38b0a007412150ff8eb61e12260c3fb098143f687e90ff09b6474a87ec4d3099e43f29ddc3df01da)) (q (ReplayFast.packedGroup 6 0x546e07480eb00515046a0883e887231d541c842a784160a9aa8cc70f02fa0d1aa8bc17b0e1613e2a8ac2d90d860cd2a89c54b18e5544612b9176aa1f16ac200550da2f20964926550ba0ae484412d9168aa13227c45088d3117e1cac3cc867caa0f04d401455058aca53f442688a6aa070ba41d05345813a08749a254fb813a035208ed4fb023a336aa80c53f0a72380aa7fc43f04e153d61af94f4a9fb0d7c0bc870d068d53ee08e863b1c312e6e298854b173553e61038190a9ef1c2c39354f582f253aa09cc19d039104d609c813503ed53ce31c863519c953c62a385490a5e2ff2583cb0b0c6a2c1a5b7c63b0c722dbaa77c5470a922b92a76c5470a9215045f954eb8f8e4f7e10393dea9d3003400b80d4a9cf08141df87c306c60f92a72c3dd034207daa34c0f70cd251a2a71c1a10745538692b82f4a9bf19d407c8490a9bb0a5c75f54dba2d642ac14b91dca96305f4a5854d985f652fc8c8482f813a20ae311828c858f197c1d48275055a20ac417935f10be0b1c0eb9412a8170834a0554d783424e42278c4f10e05535635a8702a9a708249bd87cd26be21641f448bb915222eaa3cc1a128f135963e5820b1ac953460be870f03c2212c1a248119022040aa67c20b288e0412a61d4c3034e0bc2a66c5b30dfd532e02a8234a96f19d4a5b54c3a676530c17954c9893a4fc407c8675189a531e2158492a98b151c2a98c00a6330bdc98c86bf0a4d530e35e8526a98311ec44088a0a97f04bc17854bd898a13caa5dd3bd05a952e61fd83f90a4952de07c82d4a96b06840e654b383ba0412a58c70f068952be2478c4d27e152b600c8168a5ff011c97f40cd808e0332a55c27d25ed15d63ee8574a95309ec9f8c0f927e1527e037822b0bba09baa3ec7ad0f0d517e02493c69adb0f74a3e4d578086016c0144d49808634ee02d808a993b07b408d49d1900a273e42e83e8918b191c34c405d80ba517c10788c513a2273c7a78f4b243a527c64e8d4907860ea46b68d3b03421d741d0938d295202fc0628d57051a03b408d81f700b604cc01454a9841e4e2aa53c12f02dd527ea4f805ca94b06b41d054a3a1d248aaa44c5790b121c0aa14c28d051218b4a1454759122227a9fbd3f708f551a620c8490a3e7459415191f29ad3422481f824f20952ef6974945c953f01cc08242a781c2040a02eca9f118a27444e78d4900ba32747a78f4b243a0f041e183a9177a35b469d81a10eba4e349c882a7013a355c1468d690cd61f4c996869b0f721ae42e593c49ad3231402e8c9d1a922a7c90e83c1177a0ea469d81a1078635b49c682a71aae02746b480d10c7200ac0208049008e49148b9905d2456443432785ab0b5a16cc921924704b6235426d9449a89210026b2c65d1abf03849d04d578c4633be92282a322e50a9e4628c9d017242ca02eca9f28be359402e80c3019602b46a49469118a27444e787cf0a8e52242a0852f1ada35a46ab8d5f034605c49a884b500520a9c92294650c9219041588cef0b2a08f499542a78c6211b43c484e5245501766b288c5216648746a482a719de51c469d83ad1ada1504297805d08de07446ab8d5f03c648ac2738170854f23148599469054e35a4a3a87d30c8e1a64a50c7ab0f0d4d863e98647265923169b0849b11895236447889b0ac9067e0ce819f0e0151e613d938ca6c703149b14d4f827e0632462cd65118a08346a448c5a6c235a46b28549177a35243e594a1193a18e4a468d6d1a9e2314431940b0a5e0ea46af8d3b0abe068c973875b28f152869b0949f9aca15245de820f01920172a4ec19d033e00a2a4dc1a503ed0176297805c9a9f1a0c32e84971a9d52660bc819090231fcc40848bb91761a0aa4bc1910fe31fc4082549583424e3214fc65f01be226c450935f0fe622fc9bd829f0205524e3d087a90f0d52463058694a91f1f0c1e19452a91b1dac1e186512445522e3ae8786a8e71f0c1d69430a16342b423090b0a8e309ec1595361953e51a4a2f89d1139e35949b08d490f9e51cca4594710a8e35b43e9948d07be15042978d571abe157c97381a30eb64d5c29484b30c7a4af49e280f927324c12a46c7d3193a33bca1a83a91a7606843ae938d0f0e027431e828ca91735949b094898a8e14bc6b68d5f290f1f4c3239356a8e339c4a3854758a8e35b2a39ca9f28ea51caa42c27523b951d6056936128ea35b432382bca9071c5c3dc5481889251fe331847aa8fb1d841d0947b8d721ee2a37c663058d4d866b28a9f28d2517c9b0946f093a158c33a80f925ee151c2978d6d1abe4b9c0d1875b0a523134a3cd33b074151de113946b270951be54f946926c23594a2f89d1139e51d46b6849d0ac619d407c82d525ee09f4a3780cb05621e242a0852f1aae357c37a86e325ce068c3ad852918ce12d411e8028a8eb151c6b254738172327214fc29f0d0551c62a38d6d28df07442a0852f1aae357c27192e6a8db17a4a35c7dd103151a61048d48a6c34d84677522988de11a491454678c560a429f5c76507454d866b48a9f01be35943e58d49054e040ca3294350fde18c49af937b04e60a7415a8c9c854f35243e5865f015a4fac64e82a70d0622ec462935f10c64dec14d940a854f0a9c14f940b26c24dea9f5c7cb27d6159202ec05d039d4fae32f889b11424d7c45f937b0d0609cc9f5546581be) (q (ReplayFast.packedGroup 6 0x56743d387b307be39447778fe51f723fa41f6803f1e261c743a78f7d1c9a096c113881d103221b43ee8af9270a131c26784db0b763f847538247026200340b74f13ab3a0174391837d1f213bbe7778f571e260df438e8fd704920de27ebc03f2b46089a7cdc05700ed3c4e3d387b30e9e2cac7944eef8f4e1ecc7e48fd31dde39247be8f8b0e9e1c8c02e4e5d8076062412b95249ca31b0c7918ec51e6e3c4c7288fd71eae00fc1f685b304b6089c72e881915f21f7426395530e3a0df43818b2b0d6613247cd4fd78d863c4c762959d1f0e3c64ab2959d1f223eac1ee83871a62348c1ab8b209f0f55bc15885b11cfe11947eb4e51ab3a3d5c79e8f371ca2092412c95412aca3902728cf1f007e0fb42d982130f5a07bc1ef8227102e207440c87db10da1f742009553098e1c7438185830d3e16243598247102a149c027801700be104422e844b1ca13bbe2e0825b0062089c40c87dd0bd21c74595837d1f153b7e2c486fe9d8b0bec9fb8ec51da23b7c7b74ec585f64fdc7c38ec52b4a3bbc1848eccab4b3e1c17d93f71d8a5694ab28ec8ab4f1acc09884e925e1569617e8ecc9f0f0becad28f13060a0bfc7c38fb69fb7003400c816e9f0f55947c34f7d84be5502789d3f72b3a3e0c7ed8f7d1e26092412d95411c7d3c4e789803f2b4e0892789c2932ade3c4c14a8f6aab4f16cc40e881910da1f742009553098e1c7438186b309923deaad2c2fb27ee0c3479255a390321f74aa955a1a892089a714c3dd07be08fc12080191c5119ee33d8226ab3f015caccc18900ed55ae2689448a7ef0f741ef901185e60bc42c18ffd8032091a7f9c3dd1fa655ac7b74fdb87ba3dccab58fe89eff02741484f239e6e11b47ae48b3ab3a0f7c11f82412a82013c00b85811c9a394422d847711653c7eace83df0b761704123805f1c993c762c082468cf700cc23884630cf53b7e1828fa49cbb00c42e0886f10d2207c3ee88d50bd20bec17f871d06fa3ca233dc5c100ae205c40e88190fb61fa43ee88b300ee01d42f3820301c219ec9fb4e598e3a144a2d8c3dd07be11e631680a90521086677a959d07ba0f7c23c85770b2e15e42bd85b10b6e16d412082470492013c00b801900be0a4417c8e59080639747f490111f063bbc8098f2307de170410c80310c2a0a6411288170fb6205420986ad09ea4bc48054e5d87ba0be41ef82911cba3dcc7628f7d1e263dfc1f785c1042600c430a8299044a205c3ed881508261a94ad04e5dab4e397421a8ffc9cbb0fbc353821907ba0f7c14885c11dbe1f6c40a8e5d11663c7c23b861308b63c7276fc8171dbe3e5e018830d11a939762e083ef0fb62054459861b0c2a11dc22d8ff29cb3398472e8e4d1cb238bc71b8e3f0c2a0fbc2e0821305321a9c1868815102e088a2bac5750bd13b6630a88149d5b00342034e858022101a714c58305f111e677a8e291db210f421a84789ca7167ca3688d4911716a4186822688f311e428888e507023e5a23cd59d1fb6394c02b81f50f6e124474284c7049210ec26f84ed09d6567c7fe8ff91d5a40149b385c1024a1a94017859b1fda145c23384ad1116221c3f588730fba01dc03a88b30bce17a40c380e108f21f149d04ed99dea3b6471448dd91ba08927bbc55d01ce078252dca5b06b2297276cd59d0f6e07d421a959f092256642348fec9c5356741ee87b703ea0f7c203800d001e0044015804b008a012411f8247049216042c185bb0bf20a44714845b086a1242714c3dd05f238a476c83f1011e568cad28f772b4f10d47ed55a5886a394aad1c4351d593dde7bb8edf886a3b7a7bbc05707ba0be41098f770fb61f6420981250246568627a92f11ef53dde3f2881700ea02e4a9882250616167c7be4ed99d563f5c78e8e511db23ddc1f78217052e023402b830b02465684a984e299d16398c73f8e731d0638a47328e6b07de0864185812300ae025c46a95a180162072acfc7ad03de137c293559d87be566e2ec806b048d4c4601d831703124c42accc3df2b2f115c22c95958b02564e00b8246ab2318849a9558f802e033aac6c2b501a911f623e92faab17512411455898b821032aa4c5b72a91561e4258809031956161ef958399e20d7c58955818d661bf2abfc7bd25c955f61ee957b82761afc17c55798c42192aabbc5b1211d55d66f3835f1afd20ee41d879caae7126408d557187ba0f7caad4ca799860d5c653556f87ba0f7ca2c556d82aa4f2c36b556b8d6a0bca69ec3ab1a7955a624b92bcaacf0e1c30a90d4aacb1d141be55638d6655862d78702aabf14441be555d97662ec41d68bbeaab70274144531182aa4c4446a55598b82555e02b8412aaab00ec0aa9311044d554e2e09384aaa313f49c9554f826205baaa6c5b709d65522aa5c8ad103555260228406aa8f1a9c36b55458d664ea2aa1d54306aa0d6c591554395d60d5c619554187be54fe02f823eaa7b197c341539789324e5aa9dc3bf11c154e64228858aa6f1f34a18c209286154d610e821b05a112e625c8508aa671f543048694a8f71af4a3d54ab80524ef4a55553180760882a97c6e30dea436aa96d2f705aa09fc11c8594aa57188c325547f81ce51faa94c7a10f5e1a52a93c70b02f613eaa60c20b01c253042b2552580ee2374113552382f61f1ca90c2072a3f0634402889f0ac954760d687670a4d) (ReplayFast.packedGroup 6 0x6e46b782290526389eab88f0c9adf048c17d8d23903a1ffc118c1bf02ad06e6091834b05f616ac01f812707ba0f7c14a8387045235bc67d8da3103a0d0411687ff18a6055c1bb81b91f9a36d2049c3dd0126348c74f83051a660e1c1184d238b5600fc1ee831d1a6635041d4958a8127024c74f84db1f06348cab28f669a473a7c18e85ab007e049c1258227103a1fa47bc84411c7e0154acc40938126135c1184ce78e8a1c0a1e9c74506d108c674b822f8b623eac75584631d61024e18285ab007e0a5411488171036206442a87dd1d320e1c1ee8d23024e0f7c673833f06720b0411783ed042a048c3ec80931e520f74691812707be339c1168c31046234c41e9837d16421c741028149079e1f0c1f488610bd207843068e269fc3218c46c4fd3840a0fa27e6c7c91f931c9c7e3c8d910c60fa27dcc7c907d13e9687e86d89f1715e478cc5890df93c5e28b84ac9d470824a3948b391663afa724c189167522ceabe82d9024e22cc36285ab0b52169473d8fc71fe63f4c7e682fb06520cac7d58f8b1f4a3a8c78b824b00763c6414a9531103a1ffc26681550312110c7244fb3802e03427c3c011003e033a78ac055049a5492459c8b31d323c5479b957d1f0e13447a84f87824e00fc12583172b413c6608f8f189e2b3cdc4598f149efb1d341c04f159d3239b47be83231e293df61ee8f631e521ad419482f29e2b00fcabe8f7d04523c547a84f7d852655c478682951e5d3c5635284d3024a233640b881d103622143ff88ad1f0d22ce4598f3707ba52fc19382fb024e00fc78a88cd103e089c1258f289e2b00fc1ee94bf064e0bec96d957d024e3c547448e911cea133c7f44f1587ba52fc19382fb2b4a162434f92db2afa0b647dc8fc91fc23df436c8fb30eee3c527d9cfed08863eca587c35906e22c3a7f6c03f2892236a7bec03f024e3df47f4c24b2b413f861ee83df1efd3ee61ee94bf064e0bec96d957d1f723f267b184cf1ea13ee601f95a1024e092c1268e409167049c10a83dd049e170c79b83ed007e3ee496d95a5297e1a7c2c4857b05f6235440b881d1032205443687dd024e170c3d687a70802179c31986790f0a192c4594fb99d323cdc7dc803f024e093c46a957d2ad63d427dcc3dd05f60c8c17986b51ec53eae1ee83df0c463dfa7d1c075115e179a741ce6b0b623a0a7cbc5c10bcd3e4635992f09f0f4c5c36c853f09593df67d192db1ecd3dbe1ee83df1cc1049e7b781269ee71a3c9a74f6f887e3d2a78fc58905213c6609283dd2afa0be435a900a9deb00fca2482249da300cc200936b00e93b162d383191d4f00fcad04e61857a0acc31182909ca30f7c41982611e51393627092f09c6f0974019886f10d21fac3ee807706be4e12712c35f06e23282459c4d5202521362c086528f3b0f741ef828b8516565414442198fd23e6a093c219024e1b16362859f0b3a3b42362cfc90b563b9a093c1271ead1796423880c824f3bd410c8ebf1ca23c8c76287a70f66049c38e86c50e9e16cc376879d1f721e741ef803f044e3f5c40c87dd0bca01bc42685bb04e209022f2d59d07be3c7c72685e500be19e412388818b02192a3cec24904b2096caa08e408d8b3bd410c86c50e3a0f7c7be8377048216ec3ce884d04b61d14730484d807e51da3cec3df1dea0ddc12085771efa08647e98e490dda096c7dc46c58e3a1e9c3d983df0d861d3c7be8377048238a42dd86c51c923dbc12d946d1f2d1b1601f88b328ed049e77a82191d7e084c7288f231d8a3fa47f683ed007e22cc1138817103a20643ed883d0fd221b43ee8e3715f2131c26d84cf1f223f849c285e70e3e1c8436288150cb2049c02b8f9b0822104c03a844b01c2545c23d86199102224a093c34b1dea56741e98e251f0e3a9c78c83270c323dcc7d5879d070e213417382e3024e0d1a7f0d59d0b823cf27c8c6c32b3a3e442e08fe12afa0cc27c8d3850e463e4402b84132b0b13d42894e379ca21b0c1ef8e3900be3df412385831f7d22ce01f83ed04260f741ef824904b608fc12095411c523c7c00b85811c7e0a443538e372b0a205c3ed88150c3622caac2c3dd07be0a4471b88db1c893efe19b95a506613ee677a959d04323ee42e082130c620f7cac28817103a206441287e90fba17a42f386790f8a192c32885810c42188c14982471f7e3c5c027805f04ee392432f80310fc601d2ac2c3df044e088c01882931c92194c02f8f1c9fd33bd410c8ebf1e463b14ac28fe9116e207c1138223007e0a4cab78f17052a3e92ac2c24904b2096caa083811c813fa67f48fecaa8716cc37e85890c953fb610c8f369fd33bd410c8ebf1ca23c8c762959d007e089c40e881b10da21542008fed1fd23e1c78c84d71d4e0cac7b98fab070e0a542a7854d079d3fb677a82191d7e00fc7918ec5044e207443684010b82179c26b8ef504323c8c7628ebf1fae170401f8227103a1fa440b87db1ca218c4aa18e991fda3df41968e609fdb19e41ef958500be091c2bb85810c9e0f7c02f82470b0256747f655a587ba568e09782f89fdb1edc0fa846108de568c2208491257a3fb2ad1ce830b620acaac2c46104e222caaa1c7c500ae3e6c03a84110826080c32e87e327ee0dc4ac253f782f653dc7f2d30b03191f8ea9e87e30d513c4e31092bc9ca3394475f4eefaa8630ba728cf231d8a)))) (q (q (ReplayFast.packedGroup 6 0xdd48ec812509a239221bac5610ac63c1c9cd8fe2811b023474e433b829e53542e084311fc6023474a83750676170c77d8567087a3ef4a24833b0ace3aec427c259044d1f862b185331a990dd62e085c3098e13442698fbd2a923faa19dc03d087a3ef20a7c08d1d2a053c01d8eba829f3aec0468e950b86170477d85670b7615842b18259044e20743f4814f273610c471a81891c9d053e2e185c11df609642b3822710321f7440d884f103a1fa43ff8817107a023474a856d0aaa388c7ba812305ce0b9419d8e810f624c440c484c7029e4e8c0cb871d0bda0dd403d8e5d0f9a0eac0ff80dd0fc20f9a740c5c108823f7a727c749009e01da3d8c5610ac6393c9cd8e34811b170c2e085dd027e3aec01b8e810f623e5404685c11f2647667de90d5884e10d47ef4f938abe158c23193671fb11ec62ee8ebb0b86170477d85670ada1e942b087b11fd61d3c3918513098e13b47de803f27993bf62b0856327363bf277dc5610ac63e4c9cd8efa9d0315842b18e80a013097c9ce4f218b1215ec3294ebb8ac2158c75d4ec39e423b0a7b4c09d05193c6e3a28f1a9c7b096c71e4f219f2a3a7427780371ce2011c17d8f210e8a05bc0978f6905fe0c447b64f699f120c147b44fe78fd621da7cace9d1f2a233c79d4f959e421c7401b8f5b0abe39c4ac88fe704b2157cac8874508c23e527f3c03f0b3e089c40c87dd0bd211847ec4f219d3a3c6e27793a29e2313aca2f4ef391621f6c99a4ed9842e166476c4eb586c606349fd83e48fdb3d1c2338f608c2310d474343f389c24c9a01bd5b11ef611cc01b40bd9e364e6c77940379dda56c47ad95b71e2211cc75a808d006e5654804408d8ac2158c2e185c11fcd00de01b958b1e42167c109855f0ac60fcc3088456806f0234ac58f21006e167c2af85630fda205c11293cb264a092412782fb1cbe3c2402191d901fa02f40d88459202b007c0b443f387e6209440a90d50d5a1a941c28f8119ce4052990c05526413c46ad8958b1e213c8615282971e4156de7bd95b0ab6b04bc0b442338b86015412a8232a64b167c99255b38b3e08927f3cfe727363c2276bc623051d3aee2e185c11d764e6c76b4ea987e6133c57c4e958ac2158c2e185c11d2a4e6c75455b1ab6211a421a8ff0ab6311bc79d4fd98ac2158c2e185c11e064e6c7ec55af8b3a096c2f44fbd8ac2158c2e185c11dfe4e6c7de4feb8ac2158c785939b1fd556b609782f6ab57012c9e353cb8b3e00dc1144f798a2e3de2673c6b5025e0cac17b45738b5615ca208c6b519cd016602c85c708214c5e35293cb262d56a69d8872aab4b2244406530d86e64c329b5c4e326d5018603087489d0b15ec74255a189ca4c9a3efc7df10d521362bb884cab33169c59d55958ac2157c2b1845908ae007c2c484c4ab17157c2b1957d815218b422f556b8d6a0bda072c0e301ca1f62a98c8d30e555496a2a877aa9ab15842af9012a8ef012c276816ea7974f2c36c546f81ce51baa39d01309e551b624d869aa70b4e141f448c391861a12a03c7cd07c54e16a03885e9abf21bc3f58d5f1f354dae2b0855f21614c9e3599388a16304c425f501387f64db27dbc323044d357e43487dd10de1fac43387db0b8239ac02b85e700ea19741018d5e9d033a049cd8e689ef7157c2b18f6b8c42115a75bcbf30a622faa758c767035a0e8a755c3c507722cfa750d22921613a7e10d82689d3312542484e978fa64c9a726c1351c9904560f181149d1b01641194e8b887609c2744c75b0a453a0e311864e9cff188422d4e778c5a117273ad46b044939ae2e080570821398e3ae87829adf170ca654d238b8217a2420c6f70f051a7e05380a9074515ce01f822885c700dc018901e85c300ec1c3812304f220a44128841102e0b9c2b58228845f0caca6a41b9803e0352004ce7300120bec17f95651ce9002673b8231037200fc2d58229102e209441e822f001239ac741883f024e39d419c824b05c20b942b6869f0d5a08d474480592aa239fa170c21d024e001c09482351d1216ec2e183fb0d663a2c2d7859508c6188c7464009824e0e1c00483391cea08c6196956480130b8c1708573001209e2117c4e91d121ab4094846105ce0e1c74140939d7e22cc04984c71e6e00fc2d58e99045e39cc7318e7703720c2c0918d23045108be74f822f060a0c2c750422f9e5e00fc2d58d6f103a1ffc40b88251d3e08c41178e97052a0e1c9c08eab0f5a07bc27085272b223ac2118c4c7024608c274fc5ab007e3a7c7b5831d1ade20743ff81bf1ef53a662d5803f098e3adc9b58e9920263daa74cc5ab007e131c74c8fb7202751246b74e999d323cbc09186a70b5600fc8098d6ea6d73adc2d5803f1ce6398c73b81b91d22048c11486a72027205c40e881b107a1ffc45682e7114a0ee436c4f7b898e055c09284e11ef53e0e7f087269d6f3adc74f83231f053ac62368eb0a017007c0684ff38b521a9c1138fed85ca3fa641e88169f57007c14847e18fc2216275bc30d06163ada7bcc1290d5a12b2049c0931e5d3d9e7bb88aa9c7f16cc38240939d7e22cc0498e7b1ce6398c01f85ab060a06e4114881d0ffe048c0df84d702ad06e61498295054639acab78e8c81273afc4598f3701260cbc19a8f250d8606e426b8e989c4f00241734d6f84520a4c14a8e2683730bec2d5803f1d32) (q (ReplayFast.packedGroup 6 0x92c7cf4009801239ea71ec127049a38e2719c56301de07da498c205031924be49789310b2938ae23684672511388e7118e2b1a82051c5a64e2b829a05245914e2395b22ecc0a58bda9c3f0e9c1d58bb896b31a6c1358667048d2346336859490d318dc3df86828fd71ad437e47e1813a0a3a3d8c7a30f561e023a4c35906ae2da2355c7c729ed19ee74284be8bbf00ec19193168adf1f1c103948d2a2d155615880d08a37049478b44ab910a12aa27bc32905e9104e091830b1675054635a86fe817b00ec9898226806f00dc057cf3b086a3d3a030ceb717d900de2ee859d0bbe1f8403080af04b23b3c7338037006a06ec0a8812506264f5a057c0610fc2177c05e859d0bba104c01b8ec309ee399c73c8e8f015e00fc188867a882716740a8803d024a10044378801103e317c7678e670626104a27bc5dd006e110474340af8b3a17747158e33006e00d462f8151289101863f08f2d1e363a7409281510e8a018412485df015e0ca41bd40af807a1674200886f100202bc5ac8e7108263cca057ce671d9e1ec420940619e5a018401f859d0e921d1478d8e9d02a21004437881f044e0c740578e4705f615ba057c061007e167405e8f1b1d3a0544200886f103e089443387e1024a084c2ef83ef00ae3b443ec80af1ce101862ef80611ccd104e0dd815680c302f4030859d0bba00dc01a8151080221a43ee85e90bce1f1443787eb10ce22143ed87e1024a1b0c2aa8e1f1c4638cc02b8e6b1f36104c768865d030a061c27b94f701c2234446c880f1152146c35584ac9c4711047714e21a9ee223e44788d098bf0c5c11345df8bbe1f861f98f548bbf02f42ee846d0fc23a747618f1b1dda3e8412c85df06223ed23f0c46d1ec21f842af95911c411f862368c5f0fc21d2412c8e3d1e5a1d142b747e1807a02f42ce8151080221a43ee886f103e2004056874900c2157c2f485e70e3a1f1471195910fc2388418b831d1abe3e242b78e469c4702f4030859d007a054420088690fba17a42f387c50e3a21bc40f87491dda089c18b8d5f1f4215bc72f4e2188c23b723f0c1250fc1317e23680bd0b3a0bec62f82490bbe054401e8125080221bc400881f0fc3055c11387e08bbf16742b085dd1d3a3b0c27785df1dd9317e17d846d017a16742b0855f0bba388474e8ec31e3613bc1958eed1f423e0401f825918be1ab409482271fae0d647f64e2185f616740a8803d024a1004437880102ae06fc7994b5986163c9a46fc32906f91f860df8ece8f631ec4763831d1ed91ec618583071d9d1d263a48eff0abe158c2308f031ef64d9c78484731cd11d2621a8f048ae3084c46f937504ed15be12f837a82a315bc2b8874902a20c747d484c7264e13447d84151898e1d2499385710b3e02f42b0815109a2388c7ce82590bbd054626387490ae200ec2cf856f1c463e3c12c822702a220643ee859f00c217a23a4c56f1e7615c42cf856f098e04fc05e85610abe136c75c8f0b07f64db425f93891f0a00642c1830b048a09242efce591fad15c62b785711daa136c77845718ae2131c9938ee48ae315bc2688ed48adf15bc21a84cd1ff515be2639327086a136480345199cd60dd643a881c867700bcacf4199864206620a8c71d274502f62b085631e824e6c77b40918b6e423a046c867080101862dd85c30b8202343d880611d02018419d408d811a17042e180911fd63aec18f8efd1f5902463f085c10b861d247de80331c4216fc2b3856d0ade15c42b085550ac63c6c74a8e4f098e1384200837510ce049444284ab095a145c28c8fd92b1605440c3818509f6225c40780510fb2024405e41518b86170472784e106ea15b426387e11e363a5409287491f7a00cc2b3840110ce22142568519095621bc3f588010e8a38842df855502a214cc5ac85df16d1393e3f08e238e8a4e8a5acc07b00ee07f402980512b4a13ea3f0c5c10b8602342b085631df61f847f58b591d3a3aec17f8e2327364b6c77c4b598b82170c77d825d0e923ef4019808d0ace16ec189818916b2131c200886f0fd6393c7d64b59831217042e187e11fd61d247de80330ace157c993837509a204942008b5b16b221bc400853302a11d262e085c3084e1d24740cefb1c4702342e08ebb06223eb23f0c08d06323aea3a4c749084e023417d85c10b861f847f584eb0e8a16dc38186b51eea0c1c7d647e1811a17041908fac8e9310d404685c10b863a7475d8f1b1fd60c7c7d7408d8b8202348ec4199837e1ddc98b40e384b6089a046c5c10b863c1c04684c709b613447f5932706e90236783803d0b82170c046834b1c4216fc2b3856d0ade15c42dd85610aaa158c7118feb0e8a1004433886f110a2004780939b0e9210c402787b11d023be4a6a832906ea049425684ab1676055c3ec819902f613ec0c387e101c65692780cf07007a159c04685c10b86388c7f58745080221bc40f834b0b7e15b42dd8f0120121ec47408f75065201742ef82271d753a0601e840110ce221441e856102462cec1728185068e144c42584e1112a0dd427d84aa9c473c1c01e8e811d7538862b085631c464e6c7104e818ace15b47404f078b82170c04685670ada3a7475d936b1e3600fc1ba8feb099e3a069e684010bbe512a71ad54b044d0cee8048f00829f1f9c3fd408d8b86170477d8567029e535419d87b1011a) (ReplayFast.packedGroup 6 0x28641b58928ac730e9c1de83bf17ad57d60f295f4ac6f2d3c0fd8bdeac6b17242e9826aaa0f1edc3da87af00da14241fd95069a7358d45dd83ab1a7158d61de83a717a557be2c295eeac571edc3d587b50f4658aab19c62508b558c604d809903ed58be313828cac5b02940fb5313a626225ab15d399048d204e1ff8812ac53071406a4b598c161e8c20e8b58ac4f126ca12562595be05345934c9d83c63272b11c6252579588624f951cac3f53a4123561d808e0354b0dc01f02d558660f683a4ac2f05e46bc56158bba56927f9c0ef01123fcab09c3fb2a3a28fab08c89510c1583e2ee8fde9f7b0bac7de560d8696099ab05c6e50d814ec61af93b0a79705e438693ca93b724a41af89daab53570438595a8ac1308b4a8c5301a6023f7ab03c21b04cd12de25b86c0ac0b182c138560384161592b00c5830b1219da7f2c1790e1a3f92affc36300b957f637c8784a94b1eac3d1878499230baca524b9197222e341d58c9097230ef41d38b90abf71bfc8c853fd89364ff2afcc54b171d57de0d4828cabeb07cc08d53fd8ca650927c1c37129ce1b347c153b1840e57049d893fc9977142c65d55f39d320dd4aac418b80de062a9fec7c727f957c62158508abdf162c33b55ed808e05a2af5c61d0c9957a6044826eabcf189c7b455e58b92183aaf1c08904e15786018932f1d31234630e864e8ce319c446855df85d60e82aeec3571951576e1e58b92abb312cc73d52e582f2081c1a892e4aa0b011c0b54e258f461ebc1bb86e10e9d329e7128ca6a93f087c1fd86bf0b294ff6a8294f5293e3f7a7f5c43f04d5246648b89190b29266e4cc899b0b291e3e21593fc8d9f087410d8fac8327052c2f187c50d9e064a396cfeb15fa2c0c0a68ace8e531cb43c78728abaf1c2c39555d5801a091aae9c14b02922e92ae8d5d11a221b4c02e55d18d9a1b2c67555cf801a005c10780d4ab9b01bc2048444ab97572c1b8836515f9572e580836b1925572609280bcab8f0f145ce55c5893617f434b53e1a83e4f82ae1c50b19a53f967f28726ab831f1c2b255bf803e006407d55bd8d2e56ee2208270ab73507ca158444ab6f05f427c544d90425132ad8d5b72b622eeaadbc14702923552ad8c14b17dd3faead88feb171956c60a3814919295696037826aab3f081c1018a80ab2b015caac958b9fce01d26cdc37106ae366aab3c20f1c6519f6103867caaa304fc279554b82f23adaaa4c3bb10c955163e39505840e5412a98c7cb0ac954b629a8ddcaa230ef443255018b82394aa6ac057115e3e5aa68d2ed030552ae386835f0e5519f63e5867d0ac91bee20186fb0b71523620a8676a9031f3c9ef5469826e07daa30c1ad034a130aa2ec03f044d47c626791f09d1b1eac3d187868b8f171c7464841828e062a0eac7ab0f4621020c9c72d11ae20240c7c19303aa063a9b4d39b26d20b3a08cc4410231510e3e49442a8970dcc5a84c4b95ee31941ab8c4aa8870814a2151a9813e0342852d1a3214a11948d45435835a0e927eccfd9235211848d1542b80d6090a9ecc74507054b9e0338244904303c497342338b8608cc41085e6a6531f241029328a79b081c38681790f8e159444f93cb900a211c4698eb7031a0c3c39353a38fca01d289cd13909aa4542192c14b0d9e0c929cbc7bd0d9a1c9a9c4c7c7040e15929bac36318254db6235847aa6d7015c7685329a9fa54e41f2532786b22bfa992c02f20754c5e1f2953110b94c4e43183e4a62318d464f52e7813a0b3a972c1472a3d4b062e185e690cb083443252b7825e0bd28ecd2ed02d143b60f9811290cb1f3ca0a8864915f22bc03a50e58cea1272804c0ef1fe7125c08d4fed82f224c27f5c14b172d3f8e23f92fa9fbf1c343954fd988da119c8ce4fd7a76215927dec1a107413ed631a8c1e9f63330431a8cc4917b234c45e4fad81da0b3a33ec8a1117e19f27d4c2cd0ced3e86076820f02353e7e7cf919d08d6427a7cfc47108c642827cec09d01a13e5624b86769f27078c0f681129f1f4adc960846521d93e261d194e3035203527c2c04101a13e0610781c89eef306c31d8c849eeb05ec9ef4f6d841e044a7b0c57b0aee091400c82f88f17086c3c54e4d87da4ca2724c59d1c910fce1f98e4c85c30c1c1704f4faa6a52aa7a0d0db2a593cce2ad94d0801322cc0044199899a0662796c30d1fe51f8e32f87e29e4f16747eb4e5d862e397278dc7cd28551e461db87909e2f0824a1a4e718b9239c2071c59f01c5317e01d8c5e8a37133428d4f0b8b3a4f6274bc3dd1d2d3c261ed8f769e0f0a74ab34f058a665402781c0e729013c06104945c9dff1f1c9724efd8782506274cc031264935be12a8d6e8e2f19a474c42e3807e0b8a25cc71709713bee27195509df307fca304ef78eca439257cc3ed15f109de10b827690cb1f3c432482f856220ba778c4e92a893bb607793969dcb1254a344ee38abe4b9a76ec1e303da046276aced51dba28141d5896a9dbb0eb41e289569dab27d450d83b912b13b3e02494048bbf134c2ef4ec7808605ba427c59d007e213a75dc5c90b961ee275cc6b506521c0a75bc70d06893a5613d8eb09d0b027404c92f69d0312c473dc1a30a4d39e63d787ab0d824eca738c61d0b5a1652734c06503ed399e12e95109cbf083c07581f69cb30ddc1204e4f824602f2723c127049e))) (q (ReplayFast.packedGroup 6 0x6e600881b8a3a3096c1279044a2b31a9436c5049a2b241d481c824f209145668e8919904aa45628e8c24d04b64742b62d19f21ea134c8d256afa42646f482b9169049a5abab61d1bd20ae09348b456c1a48a0a648f156bf8bc6582ab32d1e524420a548bb55078b3e4c8299bcfad2cca541a8e5c6f72395474e3db87ab0f6a1ebc8e99336ad7b1eac3d1878303aa472e37293b2a2b7318c5c283ab18a9412e8e5915b209640fa8adc25104ae456a8e5d1cb231a093483651d78cda4d4cb284d69a3ae35a2825c24b2095541e32a9506a3af475c12a825b22b5475e8d6824d23ad2cce1ac8b32ad77015499756af80aa5abab5cc2cd2c5d5abe2d2932f80624cbc11356ad80ae01548e14aa98d7e2aa2b52c03b20555a7e2d28226acef168c9b7565bacb62f7ab39c2011fbd59b68b982a52165528696594a0aca71bdc2dc52cba596479c14a9178ac6b5ab4b1a54a1a3ba488c14c916a994f329c58040e98f4603a4a5055efabde125cb29565b9b4e0ed465f564386be35da993cca7264e2c225e3c35f1fc92b5656a8bc69fbf1f2c7ef5637840a0dc45e25635ac8258dab05c7c92d3e0fa2163c639058d32d62d2932097a732d45cf83a917a52b561b88ad4a82b004c01080d49fbf18e498a4d97841a293e10289348e931d246cb8371166d27be52789ee927f1eac3d7960a81d31874074866b01da1eac3d1893f011258f4a0a493f81d224fcb1a82b3059a02247f5934c978b1f341f4493f81d21b3c33a86730cd618743d792bd011258d406380c105623eb411b96a52c8610fc49f4a4face6276e1b889da927f18c47ef8271069624fa50cc70d068524fe32b8bc512d224fc5238a4f143207ec3e79314978b0fec3d587a30f0a148c36186f9178a2834508853312b52f16b568bc51f92279ab21c58f004e0fd41fb83fb01123274afa8445271a1424306826105f2144c37c8330ac6b03a430e866b0f461eaca0ad6430c9d35eea7e8d7aa69348ec230922a96b31f3434140e981d21a2c34486690cce1edc3da93492cb6022464e95f5022e397ca2f844516b2108a9a4c0e90c8e1a2c34496b88cfb4d2488740e981d2022433e4f95a82a4d1a33ec61d2c6a3e52074c61d0cfa59743279387019203a408b82b32cda0a42b2ec7ab0f46590e37b87848cfb1eac3d1867d2c771bb43c2467f825e05aa33ed6530f4618c43d586572c8658ec2ee867f0cfa39c437287848cfb249c33e8a12ac87594c30e87af2d7651140448c9d2bea045cb1a80c1056219dc9c680ef1fe607e4b1d967704ce086cb158e712c860064b44965d0d7e1422b3bc5dd0c62195c1a582612cee5a94b57934710be22fcb5a854912c95abe4b089fd14820eacb57563b8c3a0224b1a8677022e58ec20c84452cba142ca2f56bb8c3a193c2d696b9811209ac08b94e92c553f7e3d187af06ee5ac233fc5dd0c62195c6f08de3169e35f43e2835f0cfd22f63e593148cff3f7c45e867ead6f0834a0bc7cf282d5236a468bd107522e72b5ac7cd0cfd5ace3d187af2d631bb43a756af8f9a19fca009412996b0f041d58cb4a91b0f041d58cb287271e541c94bc58f920fa442e88d30e4e1c345e24fc98f921c7438687491f91361e222948d0a252f165e285330a8a361a5e2cbc30a5a2f12afbd3b72bee4e42b56d641040a07fc56f56abad560eb41e28bd0ad5736fc1d58c02ad5309ec17593b6978f2f1c1ab8ae2ad4f09ec15a56a18ce65a843729684ad4b1eac3d780292d0a1b9417683352d4704c436056a18f561e8c3c181d50dca436a6cbc7491b2d35ce1ab8d7293df27bc49f4bd5ad420eb41e28bd4ad4330241d58dc0ad3b119493e548d8ba25232a9dd69d2a753f5e3e38fd70d55599e312847f08ad4aa63db87b50c4e0a44b3380a103ed34b6696846908e611bc954569f9fc21ca2b4ecfe1272d5a6e10e82b2ad3305940e856978af65a2ab4ac4150a115a4e3728334ad230ec41d98be4ace31f24b38484981c2037c6834837906e2122b47c041019d5a3604e82b4a29b0c748a6568b8c3a192aae0c20b2b81447e88f925306164622b44c32f06621b9c0b55687841a1592b42c61d2d0719242ca56818f56271432381d5276556a63e395a8acff3e1caf6567d8886099a554c13b098529963868359262d296e5328a5b06e20d7c5514a65957229941ab8aa8acf7108403648dd91ba01dab3cc0130042033ab3bc41900d9563e006958eaceb056c0e44ad595b20d6456a4b2f967e0d64597567393b60d6449156718f7a37924f7ca1906ae27bab37ca1706ae27b2871c46108de438ab36c2b32ca63b749c8821f05020ba4380566b8b66192aa34c7b70f6a04cca3456698f9a0f92b33c0a52c7d59962c3858d0ced598e3e483e4aca70fdcb29566197be369c1dc8de4acbf04c40b5565d8c3a144cb2d864b0c0a16d4222565b8f561e8cafe56598ba2108ab2bc4652275595635a82f4aca70fe4af7965181de123269ccd391a8e36a41d88be0ac9f1f1c3e48de0a62f1f2498b564d81d601b2b25c7ab074258fab24c031266155d659c835916a1366e6cd9574ac8f00c49978220ac8b019cb15564384ce01acb154bf98a9214bc5fc5641841a08041038ad8ac7f189c148563d841e032408950ed83ca43b2b1dd62b04d54b463d587a30dc61e0a4e2c6e5201924a649492d100ba0dc448f4929938a) (q (ReplayFast.packedGroup 6 0x4becb97c0f125ed5cb6078828eae57173c12257298d621abc3dc5727a6a61d9431683a2ae4b08241e183e6ae47056c0b093bca65b1f5499653ef81ce4fbab90c663045a1aa2b82c7cf2e095c7e43088a32c055c7638987110b295c6e4e8818cae2b0db4b8a56838c825a0ab8cc60d06ee09c2b8bc7d5278a1c4436e874e8d071974341410584120412a08c20900e60416a088104ae2b01cca40571382f61c2c3e483e910ba201444888d31262545c2698726a7f74fec5e24fc78f96580a355c7c706ca3f1c35557118fa21e02b59c41529bd4ee63cc8684886719a424c87d3041e10ca03dc22d068d01e60e580ad0125000603d800100f12b1e56396b304b2094c8a945d58baa1ee2963c4c909aa4b1a8a8d53500524ef402f82d4a27345449dc9138ae1f086c16b570d84125972b84c3b3077e368a2ffc20907cd0b26331947f0bfe0b2241dc55d07b6198c41d82c8ae0f50440814f198b663c643265675a456135c88652dda5ba59d464a83a7195d59d61dd83a91a654b7665c92dd1a8145468a892b4a083135c9164ac7a42241048b44ac583ce07b40648f812cea0584a8d4ab38c52115a556c6eb0f11241e3ad890715652a6e3d5879f0d2929862f885fd26a9241e3ad9707120e2b1c3c497090d862b1454d8a60954f481c236921295371f341028bc510ba234c393870d154d29fe7bf82b4920f1d6c48289070f3e1ea453f970d155a0d2c3a786ed15360d8c530570d8c0617dc9aa4aad8eb65c2c54d875b0eba5c345564a7f8eb61d745568a7f2e162a6cb86c3a710ca2b0ab85c6ed0f1129fe3ad8a7f06da2982b83c75b120a241c3d5879f2e0e2b1ca378694ae0f5c1c3ad970986e22982b83c7c90eb62b0cb82c20d1f295c0e3d5879f0d3151be2fd85ef26a920e6a37947f0bff215c41c45f38be617fc9aa4037806e3d6ab80c6092dff1f5434d41598b561344092955482a7056400281528e6f16b42c0861f0e6e183a5bcc3ad16f106f60de81c1220d5bf62da864aaa0702a423c950300515bee1b68355166d5aae5bd8c6907723142b30d6ab2cc15be63e587c11bd114fe63c8c810a7e2e12895c54522555bde26d8572a1c7438c91745df8b52177a9cfc281273d3ea63138fa8adeb1a2c83745a38b56168ab3bc6312ced59c63e39670ac9f1f14b27554b86be552a648c7671921038e01880e2abb31d7caec4fbd8ec23ef2a15c75b283512e62ec942a82ff05fc25c56b3a38e092c8bb5041849e46f20eac36d06de2d7a074c1d520825acc07488e503aa1104820920cade7239490656b388865acab78c46f21855abe08786969b4b110c34b4cbd997a5abc6d28297216d5bbe651822d19155bb63128456ad535aa486d56eba2e615cc91556e98b5a193ab66c19107c34fec1f056c78a7a15246fc53c3840e3f7a8a8d2c709a2454287ed3c3213943e687c96cd21f543e626784db21f11b6e2d3803d09b643f436d53adad8e19f633e93acadcf413491056e588de48aab71d6e3222a135488456e389b2135c919504da2d6093c8df41d5a09a0754b70c49b022d5b7e1b78b68adbb11242509144adb703b408956d98ba60902b68c6ed07012d161d58b44a80350045e256b59afa0d6c5a755b982f205ec6c851d3841e073a826d6d103aa0af407496d10c9241048e996b52bca125c30e81d505f641328aed5b91789413607e82b31f524574826563b89be101a820c7ab0f4658ec8204fa98ba63ea28abd15720ad5b5e2cf8057265d5b566098ae706e23072b5ac43f2d655abe65e82991b49596e926906104b645e2241c5d1090619daa46d48d2cb55006a0096b4ad0b318c5c283c118315976adc9412abdf318c624835918fd56e6a008b5899832f4c660544999722e5c1d58caea787464c2329194a66f4f0c73f508d89aa132484651d383aa045a895c52d170541be2da88d09b0f087415a45738ae616ac01f9448938b169c8da41d581d21eac6c3866b093641bc32389c5201a075464e86ed23a644aa8e6d2072426118c905512b818244ac17d80fd239944ae194964b056944a6890912b099e44a28e6c8e52d5d46ce12b9044a0df3a346c3849b0cd603a417d80fd0d123274afa906f239a5b4ca2f85112365473624d86890cd619a433380e905f603f4adc84452cb2143c8d9d04d0702457647292110b3e45a2837c7b70f6a397ca74504d8702239482b91bd2d7645a26c3c7a30f561e1c074965d294a1bb4af296d1018e1be420380c1056241347d695ef1b0e125c085811108564cdc2894d878c3a361a826c0e90dca086c2e985932d09411e19b867f066141060748380a06f16a49285031a2ba411c820903104a640da823d04704b2092c8265047a08e41ba8aed15704ba094412b915ca31f4abc2225157a366455c12a918ea367096c12691cc8b47168c2ce91b2a567167c2d285ab25655b46b688e8cada7174c12156d1acba2342823c24f208d5b3e2e19383849e394a9adc03327054a1e271965ea4f74d6c2d485ab246549de32481d4a05f40bc26d84d1250d40be93d84d324ed40aeb67902b205a133c81756cfad9e136c268908cad9f4204269907cad9b13448d856bb849a5aea9e7c6a70db147462848512a0bf4f3c82f91d120654f3eb6693cf22a55b3612d824d238d5b2e82f825920655b261c08336a6d745bc9b5916cad8f4eb426984db2459) (ReplayFast.packedGroup 6 0xfdc1fc89908b27256c50e85930a5e2842504c20b0205256e508855312b614c4bff49f7815a040a4c8c4972ca1164ec038a0c80472844011854912b5008e011820f0b260324b6d84412841164e011857d0b1626449dd859327fa008c4c893bb0b26083c3e9849b28a126464c897fb141215f42c58a1513ee193c31c83f928562834224923c93ef5fec5048a15132215f42c583f907f628743268637244648f41db89f7287e1124506538781da58f42209386a22f445c88e4a9f84062a7a3fbc7c501c219742f187f6b01705e44f35809841622f2986c7c50bc64c32c03c3f907f63a22c02c65d1179008e0118a10b00709ec15c402380460054c0180cf297214bc506580387ea0fe4750580182ca13cabffd4b914195ff63f988a11f8d5fee33a83f707f203e424957f983d607940e657f78936181c22254b9834652e2bfaca270a5e28aa966c0f925995fceab59339026e05c2bf8c5770b0617bcbc457ef833a056c0e650a58d7612f25d0cce50a962e827cfcf9f21495fb61e2955c9a7b5574b1c8d3ca30f0dcc1b78b54a2574a148d78311253d43ee87d831f223943ee89590fb061243c2895c3070642461a29fd12b0a7d5fae3dc851d2fcd5fa62d997dcafcf1adc2614beb8a5e15242a08beaafcb151c2a08c72a27b14742795119a23244f2bf1c36306a2310abf0c61d0c3e1ee2befc17906be53e2440c57711013bd62d58ef4af8f19acbe3549b8596526c76b57dda1b6165431192f6965356c4570814d16515f6e1968382afb31874311940c96e330645b8854b183d5f5e37885b8a56752dcb1992b29dbf15e476f57d582b60cd2be7c46324f94ace97d82d096732ce4be7835706a2351a8d1c6b30985168e95985a3234616648d057d38dba1ba42ca57d196aa0ecc59f57cf96520d345a857cda96e4bea695c3cb1b592ce66958b3906c635fabe5c7d52ef55ebe2c497aeaf931fac19757c78fa61a6abe2ce8501a95f0e0ad80ceaf83030cb0d568dad1a0af20dac1b50242055abdfc7a10f5e1a6abdec6470569389e1c38e2704f13a9e2d58ea6af7719a4b2c57b981da0b52bdbc0ef0cd2126441157b58c460ac43f057b389361f5430393e286bb0d7469246198e1605ec32e80e108f6186427c48e991d245e415090b6a27b44f48d257b1882a125cbaf57af84fe4caabd6ce7727e2116292fc2451066018c97b421984322072897c7db1cd5445e186831f0646445a88ed11d06160c7492f511da25e0c1488e5621ac4213e22f2c1790bca552abd5c1fd016e5192bd4c3ab28315e9e1ab915c884319a42108490af4b15e42c48704aabb5574b1c96911795494e16d9252a90700dcb9445618ac2520abd1d47b05f15aa62bd864aa4ef49dcb5457a18b66193aab6c6a5024a55b2bcfc5b7080d5e768ed91f7070e4812ba5c63916b12db610781cc83af366c5b6410780865d2a080c10103ae041a9dcc7c510ba217c46988bf27721caabcdc0e12a6d5e660ee8102af2f094412a872aabbf1d84aef562d861e45eaa65d6d910661a6a9aec5770b061c12781d35d1e050a2614480a12c5946ce125824d20ad44a68d991bc9187197c3e588c31f8d0a7e3e5829f1f8d40be817912893a3063c10289d09fd304a47f494caaf2b42cc915846524755e4e2678572ae27188422e4e65840a5c4a004c0091cc95346a6881f6ad3b16342bf8652a187430cb4e9274a64f2aa47788330994f4c9c653513da232498c185913c938b16744e257918b5a5e34325544b86de512abc7cb6d06da379a70ec6390c76381a670d4f319c218ec70e578d8b0215e4307578b8b1a15fc325570f843a5c3abc4d3b30d295e1e9768ec694c708141048a62af0b1f1cb8f5091ad061e0a0dec1bd212206fc85551598b860ce412985e9116220fc41e8235000e0b9271ac5a91c6a4562bc1c59f04b63a64a358d22a6973f1c9a58bc4af03535c0d0938b039a011ca5346ef8dde1b7c2ca577f87be19cc3dc577d841e03240e7577ba7661a6abbccac5270d5d960d59764aea30104ba857778ebe232c29457758fb61032bb9c7d50fa61bf2bb8c513082a5d8ebb18490aedf051c6a944538ebe16542298528aedb1ac43598e7aaed706b43b383a08d2716cc2d786929fc33f8439257698afe164437e57678b5e1bf2465c3f90b66232abb2c1a700514dc61079370aec707cc284543f835a50fa3afc75f0ec61652bb0c5a909961ddc18f9158aebf03bc248575d814e1172b0dc00f2c355d6e024809f019d5d6630f86210a45232e31085949113222446544518aba156404b861b08a15d5e2c0864eaeab00640b5487990f21142ba9c32301c537c62ae855b0aae37c2ba8c09f00515d3e04c809f104556262ae855b2b11317e12c8c5eae9b15642ad812509515d2e0988028ae931f6caac440f80ae103aba3c81f1d315d1627695aaa9971ab4172533180620354067829301fa4cc271bc5c300aa219c71b883f29955d0ea98947509f50b2607382c8a87718fca1d530d840601cc98657418cd65c0273bc0a91ced17ee2fd85ef0b295cfe38a874ea0170044805573d8026008406852cfa59e091a88cd73d06460c3488c573da1ea0c3c8c053058cd64c14b96d72d05a15ceea3d82f2a27744ec2309146ae7303d41225737802e03c41229304ae6b4becb97845a8d6f1aec35b87b8ae67132c8cf57319cfe))))) (q (q (q (ReplayFast.packedGroup 6 0x24c40c8813f029201bc4b180c9041e5b6c4db8f09032a3e0200ac5930a2a24dc102980b003a00544e58955178a2174402819100de01ccb8c897e87eb164c49683f487ef08149fd893087eb277c00e93fd12aa164c102863922b90b7e2d3840085bb18e4b2e4027848a35a200aca53002a0b7428a851107f60fe4c0394b9287e163c17d857d0e0a25542c9963910ca4a7c51586d31495005616f8015146a28942968a32802b005401382fb02de0b74bfa801d12aa0fd42508a3912661f2c38a43f587ea0fec95684d722950fae105946485bf144428a42dd82fa00744aa851514a6144451a8a2b126e05ec0a582dd1216080c0c6880510ba2f142c942dd8a2a14445158015004e0bec0b7893702961fc45298a35087e1104477858f07d60fd41fb83f907f6256c51187ef147250fc17b89ff08961134205911b229e40b489f913705be0b742e080571005102e3f8844d089623bc4aa851507d60fd41fb84a50946204c3a290292246448402b840b1005204e25184a507f60fe43f78a39287e163c17d802705ee23bc1f583f52056245402b840b2232200e01988128fe3255428a83f507f20fec8a29133224a133c3a291488fdf0fe41fd96dc8e2b05ec0a5952080f71f549e8401d8a2a0074306824900f60ddc17d89550a2a1c741fa83f72422481c9048f2722d101ee28a851100f605f6496859280f70054013816f12aa14541fa83fb126e28ac4e593ad02961d148824023a85a07b4964401d80f625dc48180230b26294c00e8585048a0fdc38a8eed27761fbc4f389b7045a05f23f7c955041a4d1c42e8805108e1fbc4f0941d12451fbe4aa858f0afa162c2c287ef125e582448e47ef92aa526238ac92d121505f64aa851507ee0fec51193ef106a20144239519146a1c54284893702e608140c8402393d625dc481895514a628dc49d8a430e1e05f4a7c8803100a211442e8023068d01ee07e93a700f5008e11689bb1192008a03dc977120627743f789dd14a625dc4818955146e290c49d870f02fa5c54a7c8023100626ec422807a8fdf14542888a5312aa0fd41fb8607088a12543f79381146a24dc0be8203292d1fbe4aa820b125a008c3f789ab143e24ac06f87f129f11fbe496802304164ddc3f7935f2e4215044d649dd8a2a294c481895507ea0fdc4f589e113ce248c303817b041653e42228807092a1fcc9bb89dc925b2554b82490380de1454288897712062ef451785411485240e28a8511120624b42a08936920701cc4858541120525de28a851112ee15044bf49f38f9e3e524f1c65f1e062d624aac95513bf24dc28a85110a8224b24aac9551476279a4aac5150a22255428a85110b260d5c4ef854313e525561fd859306ae277c296854513c63b8c4aa4bbd8a2a0fd41fb97f694a7143c28a4a478fa25ac251fc60d04dd28ee1ab8592946345cc793922a944f46cc8944a078e1a0d6439349ef8f521e124edc65d1fbd24a61b796be8a2b276c28a89290a8e28aa4edc54d125127567c791d5255611ac86e496d84062f1a494c929149624a428a8a3112da14b451f496d92522754a5c896c93ab24a428a85530a9e28c24e3ce2b252e11849474929b00e24a24a8c2051789250e10595c101722ef2494c5151252289c2a08a38925314bc28a85351455247e9778d22922b0fd41fb9141099e44c2299c0e92f71145628a8a470b261f3cb4388a710c627bc9a345158a1624542998515300e14bc5194915ac2614ce48f8929122a1454c0389330a6624da494c929100a21744ed85930f923f4a494c51512521be40bd83f507f6276c2c99551126124a648f89430a2a601c4a889c70a66272a48fc9430a2a275448f89290a2a27544e5817b07ea0fec3e382071fae547c361955093ab0fd41fd86f93001250e4a189370a2a601c297893292d3083c06496da928705ec1b5870b0b261f241028943139e0dac40288d3031a0c843934943840a1f241b583f507f60f9475a885d027e234c39386c309e514564b4851513aa294c4a1836b140e163c2be86ff07ea0fec2c987c9040a13cc09f971a853f082c14f496992d224dc2a58915297214c449949698b263f9428a96511252163c2be86ff1f0628ec4b44fe58a2a163c2be86ff28b928eea5c8a3b0a62291a7c1c6cd0f7a0fd41fd8f8328ba0814a2894b909e604fc29d8fe4aca314544e585310a96271ca5c8950a8bb009c1fa801507f606c40b484f29a7b218c1f148d98f825c7cb92451591b251744b18515297228e228ac8d90a2a34f2b09c50b1469287e495817b143d517646c855314954e0607080df27012366a2e854b11b20fd41fd961330022452b09c8d907ea0fecb09980112d1584eb098805113e4e22b09c8d913de081c1fa83fb09e604fc0b2818d02f22552a2ec8d907ea0fec27981650a9225b2503c17913e523662a388d9297214bc51f48d98a8e294c4a186c312da164c3e3820706e22364393870d13e5236646c88630a660f94b0983ab140d514638689549ecf198c7b34fe59fca278aa10c65d2cb90b9e35682e6a7fb197432f938194465fec4db529988ca4a62933c2a10ae542f693390bd08ca498a0f8c1f10f71209e2d5945c85cf04a41c382e7104e4e02880c1a1073912be2ad8559095d34f6525853b14712876bf68d3c942b03a4a064a118b560892506d1010e9d264632f8fde92b7) (q (ReplayFast.packedGroup 6 0x5944a54169923603fc0b4840b1d3d1d962c8821f0afe0becafd440b8c16223a0b4c02500261d9420589d311c625ac1de816912fe2502471c9d32d3602b44958a05074e24cc524440b8eca102c49588e3077e24ba471d69b0816032449587c30eca0d2c10e82b50c6202b44798913129e1d543bd8d3d11c5253eb4d80c9125602b414c8f1711fd244e10f927291e70a644e088fb01be3a8a205c5530eca244c4bb894f12a60b6c4ab840b11e5244e1df83c5129d1d961a5821d056a5a6c14c83db043e0ddc4c289a90f860f144d187651daa244c4b3895308160e7c1ce81790e1a56444af8751032a15647b389a712b91d96b4d89a9078a268c1d687c3125624944eb8765140526a64f8894114a208143e48764934f59e4bdb978a930b26144f8894114a208143e49663134b1c9c42e4985843a0ad4318969b0f86154c4d188e110ba216c4d288b9130a1dea4d2c21f043a1d443aa839f124a275c3938a02930b5a6c2a989851347082410288f10192244a4c2c21f0d860cd42a989a312a627b436589849347238442e8805043e1b0c19a813f13463fb449e49a391c22174402821f0d860cd409f86cb130a3fb4489498582ca151c514497f828e441a4bbc21f23f125c6305826a92b7087c10d821d23720e1c8dd49119b2e283c1038926920b256c4c740ff920a03fc4c789a112de26341d68299043646fc116898a81ff241407f891b122229241d689fc9223246c4b887cf1daa0a6448a85471222037c48e894092e326141d6897281ff03fc48dca1b0a8e283a07fc91b01fe25ac524969b015a24ce3e7829901923c5c48840ff92360a6410d87c3126621843fa89712d3602b44bb80c90a8e242406f820901fe46fc126916a92ef151c4b0492186da0d5449049718a8e25ea499c3e72816293a48dc5531235223e10e888e923715245244905843e0874205839d0342241451e853d12d52416205821f043a0e740d0855311e7257c2988960919318c4a3243a5849a416214cc8c9043608747d68298871f1be43c442998532232448d897709390a664bf88c91266246c10f821b043a1b3ca9a933d059e195c3d5890d01b207b41d288ff0f960874480820d071e23dc1d491e322e60a64b2e438f9202083447f88fd0aae23cc1ec821f0436087492e91ed071e473a479c90111fe087447983ad2d360ad44888f13285614bc4824933926625c44ba893313b223244bf8933043e54d43d5821d04360b3c0f683a5267a284c4fa87cb134a268c4e182db23fd269610d82671d3e01bc49394f50c1a285a4d1c21b06960ddc4938a1729ea4e24037889f04d6234cb07493392fe082ca0b89331337087c10e8987a3fe0e1c8f14933919225fc499821f04360874a9a933d059e1eacb0c8a009267082ca0b891b043a24cc4fc8987131a5a6c15a80ad0c6235924c3c21d130e359414e82a322c9261e10e829b054245924bfc8c9123628844bb8a410cba157410f821b043a1b3ca9a82cf12121eac06c81ed074a27944fe8a0f07b2087c10d821d0f9a08248ff91e3238a0e3e1c6833f871e0cfc1a093aa92ef086c10e933c92e3086c464821d0492004c9ed80d692c725841d589fc91e7240447f83ab11e5256e1d6898c92ab25544a583ab131925561d483c112ad253607081049277267450983a9140124de1b785e302f924ce10f821d073a0e7c0f687ab2e1d24be4e189d3075a2702496c209284124761b69410923703e433a970e919324744648987043a248c48d94a092470874a6d491b919215fc2c6891b0c9d2476464898713520ea41e189a7106a26fa48dc8c90042163448d894d2d3a5cf421989b308b650ac29789ae923723240d8941491f301cc0c748c9936623242a3852f137e521c4d748c9936626a4491894d13722474464891b040a08749a588f89193087c1a588c913520d8c48d491d935224744df892d078a0eb44a6892b134d24b64dc891d137e1b0c4d487cd043a24b44a6892b134e18d43aa877b11c6218c49788e1041223e647c80c9056524be4d4891b06ae2692496c91d0aa626fa495c21f043a440248ec91d129a248e2a489b2923b26e448e89a90f9a245447c85ff10c2217c3fa88bf1246086c10e82b5056618c405686812c2a0402491c9a9137223e43e685ff10be22fc10d821d12e20ad482686310d0124764d4821f043a4edc4d383a70756268c4a686ed137a246c4d4820506e2245447c934b13652456064969a92170874bde4903843646fa477c7bf0c6e1dea464c3311345223ebc582b4908b0c3c8bf440b835a102a41ac21f043a4eda082c7c90209009e12480269027005493b4803af9a3eb23f8c015022a0314a4e47ef802a5de23b2c9cf0e4f1c340bc8805108e234c0c6954b0e4e04fca8a42638b9e098c9ce4715841a19740be46d381de55ca2fdd5d7111e549a2c9c7310e7a1ee22c7c09f2865162e34586912e5116162e1859f049e17a22bec5ab0b3a45da29cc7130bb514560f381ed0399128624a84a0894b00543b087650bf5128e29c85510a8a384a250c6070cd25bfa225c3b91a95102e10f821d0ece0e921fdd6792d350fe61fc83bf077a2fca1fccd59078a2ed21facc6f2a262dfa0bec7cd270900762d6864a802b05f42c983f50a2a144400e89550b1e15f42c58585133624dcc058a2b040a0054485895b14462f1442e8861100a) (ReplayFast.packedGroup 6 0x15fc1a086790c9e0cf4009820f05891d96082858d0afe0d0433c864f01fe0cf4009820f058a1aa42c6857f020a0d0433c864f043e087407f93b707f6263400980fd021e480c8b3895b196a4152354c105043e087407f93b707f6266c4c643fb868219e4082857f0b1a08741a1c64f29410d06082821f043a03fc9db83fb06820d0c14c857f0b1a0874500864f04ea47ca1a1c341067a03fc009821f043a4edc010858d0866116ca15834313fa102e29789fa87f7004c082821f043a03fc9db849b12750d0e1d48a0f0a5e282a1a0c10500260cf407f80210b1a2674219899908b650ac2978342858b07440e792d71a5a233c3c441058026245419e401b81de208a009c1050026006c162834107520e9c1fd85590336102c104829901be0f6c4b789891192245c4cf87c906e20fa443081e102f2262a1fdc01306820e9c1d4801b04120b1407f81050fa60d0c9ab90ff0c8e1b0c4b7898911921be44cf89950a823f244f243438816265a1a0c2c50036004c082829912ea283c205898f075e270c4648943142d0b160098299058a0d044ec42c59242004c1d4801b05320fec9a3885d10c2216442387f526be0b1478080ad2d36262a162c0df045a0b1435483870f320d0a1fdc013053227941a0c22d12b5006e00980ff020a087448083a92f7a23da009c21f043a03fc9db8341140623fc08282990036086c00989f5081626341dd89c1119225cc492808b13ae01cc11690448683087c10e80ff276e0d0449243eba14e0a5484c4341843e087407f93b706821f244fa4341843e087407f93b713ae087c10e80ff276e23fc101835f13ea0fa442e93cb0e4e27020c5c0b90c724e82082c341020a0fac1a08105043e087407f93b7053223fc50089c10412197c1dd898d03162f141a689d687d70a6410e83a9074e272447d8989139a23cc3b7438b8f960faa1a0c1051426087c10e80ff276e27d44e183af131e2404507820b0532197c06f821d1f8e22f445086310fe627dc15d41058682041447183fb12e9041610f821d01fe4edc14c81050716232449e890f149a280c101865f0752267c0c5966f17890e2e0828341043e087407f93b705320fec47a898112e6260c104865f07521bb44b78331056a0d2c318915c820b0d0410f821d01fe4edc08283fb11ea26041c5897287f7006c10d80130116417a1c5c2090f920a6410e83a90716178c3b2896e820b1f241fd810511e208141b88bc510ba1c9c47e4105820a0d2c74f41058532037c10d95a50209238e4648911141e249c50b88f311862762464c0ff043e1bb41bb833091874e241af8727113d1dbe1068765ad360ad405688c887f729043e780ff043e086c49c83fb04da0cc4197806f0dda04fc526837113a10fee49c820d0f9e0d2c1bb9347149a26944f4438b843e0874900838723c90d0610f80ff06821bb43a683308683177414c821f12220d04198834b07160fec32f817c87f7087c19e833502ca29042a08a2c868317741c586c31222177414c83412c160dc449a88f1118624e21c5c299141e24044618a1286830a64522890f1186293219ec765043e087407f93b711c6258c2a4821f043a03fc9db88e312c61f3c1fd89050aae240c3b7834105320f6c10d895712ca0e1c1c5865f056a46ec31888bb067a45723b7c913141e254c10f821d01fe4edc471896312061f3c48282990756280432f876f0c624c52481c40b07f5238e4718903122715244a9490391c6087c10e80ff276e240c2a489569207240c1a083fb11c624144bb829905820b0c2ab80ff07b608741c6833f2f7a23ca482c20d04022562479c7cf0f96284a471c3fb043a0a644b082b5081618c45078f1b1481223e32f965c8edf361c1fd440b921603fa1fdc341043e087407f93b704360fec4c6894b1332065c100840b12ee46fc4c5829905820b0c2ab83db067e1f3c4c7440b843e087407f93b712aa263a1fdc341043e087407f93b7053209d44ab83fb078227d21fdd41512450d06205821f043a03fc9db834107f61d964ac8549141d0fee07f821d056a191c31883fb0eca0a6410d876f111e08341d58965128e197c8b091b9049645723b7c765043a1dba1fdc765043a0fec507876f92c20eac8ee43fb88161d941fd80ff043a1dbcb4d82b50c8e238c2a4895891c718c414c821b041a223c1d589650cbe266c8ae810f2c19223e10e91dc8edf102c10f821d01fe4edc1a043fb843e087407f93b707f60d061a0898e8ecb087c10e80ff276e255c2a489fc8817087c10e80ff276e1d9420589f48ecb08743b283b523b91d96149821f043a03fc9db834112b1102e149821f043a03fc9db834192aa477207fc0ff05260874b4e94a08317217c45f88610fea0a6410e8b5927da3c020b4c3a7069a494a07fc21f043a246c0b489a101fe24141e2839d0342252a07fc34102d2268448d80ff0b2215fc2c68587081624644c5818b133e0d2c3e18205134a2382205c0ff123605a44d08341031616442bf89890dfe244c912418b8696086c1bb898b1312245c0bc83bf1226539c102897722d6489442e830b0e8620140c5826a8683246c0b489a10f8603fc14c83db043e086c74f85dd122e08142058609131626741ab865f178a4814a0091bd1e5647dc42c876f068222a2205c169122e268448d821f133e1d941b88989240a0cbc19883c52ed2))) (q (ReplayFast.packedGroup 6 0xd446be45638b520c349e7455f8a220e02226c03b27050fc62a1852d19b108560bd9520815f16242bd864e806f184401b80af087e3fc2057c461015d00de3088f4708c23cec86a8037086a10f472b40378f6a18447a384691eb6157c3f680371d86568410a8f111d0d08560178255042a015c1f88563093a03f403a87e50fb639ac22687d9024a3d523f6c7b50fda5d1474e47ed9eb61ed43088f4708d21fb421a802f200e3fec2cd81991f5d1fb626f843528be3a1a3dac7ed0c233dec30847a58b6a193a2afc7a513d2158c2af84571e8d1e964f684610f6a1e944fb49e98f6a1e944fa89e908c227de4fb8fc48d9b32043668c7e93d327a431089f51fe127de21d869a93eb27a431089ed1e8d27c60068fb293db10d42308f3a93d7151c68b49e98f4a18444f589e913da3fdc2308fd093db11b42338fc093d7400c2338ff093d315e42c68589086e256a308c55f0ac64d9c4f489eb08e618424f5c9e9086a400a4f4c9e91fa211cc73e49e988da11bc74749e78e261c443d789392a650d0e10282c114ca05e411585dd2b4a0d0a462c7d3118923ce72388f293cb3aac56b83ad15b1278638795b693bf003c9ca49dd808234ea4ecd3e12b9e090a497c6f10dc2165236cc7d30db1231eb8086091c4a242a36cc647125e1a622d0c6a70b421dd430a86d9118e209441e8e26923f556412e891e93af0c6c0c4956c93a716ac01f84cf1f49274627395aa939f3ac417c49cd8a8e14ec6ae49cb88e648c24e4c669092a50f24e2c7bf0c6a54f24e1d1ff248e0c348b949c182f223d24dfc86111463f1a4dec70b06d64e5a4ddd11522060c34877407983de07a403c49b980d239a24dbc6010bea16524d9c7bf0d9a0d943bd9455280d26be0d687672a3a13041d049ad815218b414649ab83422db24d4c3a92d6d269eac8845d0c521e1a00dc49700350b7632e82dc908b21148cd49a581ee00a24d1c0c51f012686a748112933f032c0618654933b51849c84555813a15524cdc5af09d21acc3a1832d0e05266627495628867027c02480d11d9e16d431086530866193a256c1250959265e2c385cf0b9a01b401449958ebe0e6c0d7499382f254824c7c09b2c51263695e943e8bdb1ebc3d1874e89cb1acc27292f08bd7173c10d85af0e764c3cb94862b0b29159e2f685670bd517562e885d493170d94a9d498986c2544200ac0152f95261600a950293070054bee4977802a5fa24bac0152fa525ce00a968292d70054bf84967802a52ea4b2c0152d41258e00a97ae820f005408346ef802a1bba4b0c0152eed257e00a975092bb00548484453802a114a3afc0150ebd256e00a978892b30054bb24957802a5dea4aac01522a1254e00a9362929f0054a4e494b802a2b122f9c0150be5251e00a946e92870054b8b4941802a5c7249ec0152e4524ee00a8a6092730054a1d4935802a472a499c0152d7924be00a9680833f00540cf4671802a19c2495c0151cf1249e00a8e70924b0054a974923802a3d3a490c0152a35246e00a8f40923300549a24917802a436a48ac0151aad244e00a9438921f005498e490d802a4f12485c0152765242600a9332920b0054995478b802a1e2a481c01526e5074e00a81d2920300549aa4655802a1952380c0150e0100a600a80288b2b00542ca48ffa5f65eb4b76972e91fb05eca4048fbac5a459a47bc5e3277123d610296cc91e7049c77382531d9123c63d5869a83e307bc0f848ed824e520a471c2511c6d23263ad87808edf08349a54765813a592a354c03f142118ce71e8ebe884303dc21045c58b5627122c8c59f18bd15fe1068a62889308245e2440b8f9e5be21fdc015057e0a649de43f3807e39321c6d1d72ebd0e2612d95e083270dcc0c9432586d60c921a1c37128850d0635983f285c30a54170433f87b23cca19ec54f2d8d0b1612d96d685870e9cb4842c186ae4ca2082d3f126d103fe1b593cc804b289c8a9916904a240ca010d6c122e5004e14c821d00260414a42802500260cf407f802108660b044cc88f70416505c4c742c181fe242c0124021804a03fc10e97bd01fe0cf42c6802108b650ac0098993132e112490d402585860b0419e8915133203fc2bf858d0c9e15042978995132e503c01242c3843a0b0419e89150afe16341a14025867a03fc2c880251dc6068c978878909d22db2160c21d058a0ad431882b300260a6410d91dd237e0b0c160890d12025974106890885830b041058209141d0b0610d8013237e08748ee89771e6202b4160833f0f961f34507433f94261f3c52042c185320b0408282c3071a0f6c19f93a113d10b160098977058a041414c83db0436087447b899d131e037c32f82090f9a47748df8f31071a0cfc4c542c5820a004c14c821d2909041610f821d01fe4edc08282c5131a004cb9e8922858b087415a821f043a03fc9db810511fe004c14c86310c8e280432f970d13e9041610f821d01fe4edc4fe8299043e087407f93b7020a28044fa865f067a083c009858d041a59743188639058a03244c64105843e087407f93b7067a00842c6843313fa116ca15840a802704141fd88ed043e087407f93b7131a0a641a0865f0cf2004c1ed857f0b1a086c32786a90eca0e241c3876f021e263c3e6895b209e458478791e700aa09342d2863312de171413585dd25e51dbe08280ff0b1a) (q (ReplayFast.packedGroup 6 0x2fc4a952cf815e0bd2955cb67028e2ffa94bd57b09e549de3b39434a4e729043b4525d8fa61a52929ca2d01a9445600b9114a49f1adc97841f5aabe101a0f4c1e903ea044a900c7d301d251b2478c79f11e12ca6ad88b2916b947ce336823ea3cf476451681aea3cb298469651dd9ffa0bd28ecc111021607da8ebc3df05a24bdc03191b2a3ab018c12251cfa39e111208ccf6d041e04628e7c50f2cb1472e0dc95ec94f30f7c3dc82d50bae091252bca7914ad435e33582bf05320f7c3ea89410f7129e61ab8a78a147428c75390d6a3770d5c6274ddf9bca14bc6ef51b99716152464051b3942209120fec20103fa2a028cdcdcd0a5e373a8cac13d005118466a28611169d45465578a5f06ae2a928a7c61f22971d842ca51498ac21c642ca4fe59fca37aa8a3c41b0bb5424624d8210957335f48488de294bb2ad45518ab92a8a29728a2d4af273545061038a5c9af7224442395271af544fe35b84f2a26f142c0828444a26325d42f650978e46247a25bc75f096d425609a92f0a127595c8a3414fa126425c23190948003053c000512d92b214a2894c50327354496147858905f1448e31487b8a243020c06a511d8eba429a88dc7330e7e1ee288cc0410aa9445e3118594a22b007c0c1418f8296063a54cca591532548c54e50f3814a3b5a86dcfd306f943561be90a78e721d2c3dc509186be2d3a337c66f122e3ef4147505581d257aa829c1e903ea046a828c0a101f536a65f083b51b5133de67b8357163541363d387b70d29411632987570b2940b63ea892f205325043a7500782b62482282c5050889400e21f81169ff73edc3d48a469fef1c6c5204ff180261f4c49d87829fdb17b4a994fe59b060d7c5aa4d5f9abe2be2499c0130fa624cc34a4fd3888a143c0824fd1a0a611848284f1b9e364a2a7e2c22b024e28a27e0d391051d3ede37697109f5f079c0e64fa58f521e7c3a74f4f809219ac7428f4f1f493e7600980ed1f3a260a7d2c0d11f4203527d1c50b29793d6e7ad83c307822fca7cec66b2812327450b97b49f2b3c0cbec87a49ed304447b44f8f81da0f7c06281a129ae287c33686551b353d6e6ea83cd17b5033604e8f5b0199290e2888406931b13f49cd49558cd63a14020895507be5ed452181a50266098c1d0879f0d35117e04e862d189a263422f4f8385d200a27bdd3d3286d3da60238a53131e19b27adc09d1426071c03389189eab060c0fb4f4f89363c0a7a3c5b31b8e194a7a0c12f1c4d371e32187d30b161df46e34f3ba8d6159a799c5b50ca53cae17785949c5738ac94f4f1b88c24a5278ac94112053c263bf8a2a9e0701240684ee788c2465276ac0491f393b3e51585949d87091c51481a129d13aee2cd8199805e0662755c50f08453a8e02a85c31f453a7602f8f1d1ed13a5e50882469d1f28b40684dc7942216526bbcdc71aee0d7c5a54e87825e00a271ec7730ef2489247dce3d11f539f673e8e8714b2053452a4e878292052c5374e7d94be2a5c0a38a708f0324043c04e79862e0c6c8bd4e71862e45ca734c6632981399eb3692449cbf25642934e57a2e642cc150921c9ca725040748902815702ac0144e4d8ebe148a6cdc1330305075e6cd957503ad36166e383571b09391e3d685289c7b0c8c88e4e378b5200ec7db4297a16645cc14b91e29c570c8c8964e2794420bd2290c5210c52117a712c75f0a5112961ee84a50f71365e99c86872025361e18e831f222935b68b4831321dd35a6902831d2209355e18882ff23f106a60d481a5005135262d695789a7b289ca74449989324c1a69dc3c11a95345e3ea860927a133667588aa8908b445c42290f2996b01cc101836d2882112262fc2850352516c97b483d8b6a260a336c06700c607da209c1ed26ca4b5c336849085cb136c01d82df10d622b4433883d02461a9c20985632afe0b92617c25b1d4d2f1e2cd92ea93f727ec45a4bbd872a07da209c5ab08252d0626d8ea6914b136c452937f05bd2bb600f816e948b010c5224ad781f21c5a420c7c729564c2cbef47298bc60dcc39441ff83fe0d8c4204ac586465bda532d17b14c7493c12d906294c3116c22c86290a4d294e088891894a30b34b1f4a4f83ee253c5224a4d835a0e8c1d092fb293e50fa4dcc353185e01741ac8c32806f00dc4dc4a4b806e34ea4eec03713b917ae01b85ea8bab00dc2ea458b806e162a2c9c0370b25292601b973a948b00dc8ec4a43806e526a520c0372fc128f601b97ea947700dcbf34a39806e534251bc03725f90a2601b8288946b00dcbd14a33806e5dfa517c0372f0d28b601b96308d6f00dc35b4a2b806e5ca2514c037259d1cde01b8736944f00dc72f4a25806e3aea511c0371d2d288601b947a943f00dca724919806e246209ac0370269245601b8914943700dc6a44a17806e35b202dc03700b5284e01b931e91d700dc4754a11806e4e623c5c0370f15240e01b8902941f00dc9874a0b806e4c6a502c0372685280e01b92ec8f7300dc3dc41f7806e07da500ce672d9510ce83c846f204106ce04f84331cfd048609081b302ad27fe1b89704859308b416449d38d4a274a4fecb4d16c20eb45a049fb807e21b4a8749f98af6183a4fbc0311ca527d60188f1486ff1c741bf49ed803e0a3a4f4c00d29591fb6576834d15dd1f9613784310a711ed602195b48c23) (ReplayFast.packedGroup 6 0x126c1165199909a083ca0480ed27765cdc9738a1f1dad3a761318e9c845b1f540288aff0c0e5ecc34d850f0cd208b257fc36d06aa2bfa8c7d2050e9a5b9a83aca2b2ac12e361e28b8c99a70db4b824cc7ae0a337241bc54716151c4e3898ffa845b331c6468cd3194a332411688372a31331e9a3885926be15046634f67832e3d9a66ad5c719bd32ce1d68cb297332e641e28cd4a0d3056c0b08028a0731f243e18ce48fe3083c0b287f09f3b07bc0f881a124e52e8e1df83bd17453b260da89af289215142a18ba2998f322c66396ef27dd3906a9283e69c5f38bc720919904ae41d2720c25904ba40e2717d26f2312096c83443e389b6134c94642518f920f8a125c1271c8209441258e2e9c83049c720824d1d913cd679a8cc306da2c2279ac36f06e62c0202dc05b03ee28e409983329737304c5738357181d28460088a34906f20dc9f7471392861c4c5234955aa7e10c42ed492f8cca199c49785ec92a7547426092768da708ac12083f1824e28420f0d1f30a7106d65cd83f119a1014e6d183b517b501464a98f35279a01449c180530c0e078441786d280a74e0c1498953093657d49e68f3500a6414c64e8d3d0fa6014407e93e30d3620bc334966512aa06d4a2f4955a39e1b4a4a9c95527a64f34087916083c31a342d6868f2776173c7ce40539e6a014c34781e10d1a16b49e685f11f3a20bc8b08f3500a61a3c90e46d391ca0e049b441e180a625549e68f3502120434020868d0b5a1a3c03f86070be248749bb82931e42194c30f8a411f1207844a9871a80a74f6c9e68f3500a20a4c24d8053105e4eec7a7918e80a74f6c24d8c9d11e24f3479a80510cf203f4a04966507464fb40f0820f018a1b4c78993fb088a16d40298406a7f7109c9a453eda2d64164406859f006212e475191bea7b74f6c4aad3cd021e043479a8293105e25549dd53dba7a64ddc03f93cd021e23c4084810d0082004c79a829327b6254c4a78a3903994f6e1498f8903c14f4e9e6810f24394f3e1758378a79b126c72b53cb92b21492723c1ef1c8d4f161f58bb307862efa5c1c52f0a922e0a3f8c0130fe207329dec3b51765451e2a39146a7571ccc9d54399873204dc17c4d359a6a14bc69b4bb187520f045d850cd87460694713839e80130024049509da196434486689d32139364688a81f690772564bae40e781ce20ea4e0cc6906b6360a47ac9c1166e23d46c853b38faa5efc00a85b30e9d4eae520892e9eab2bd463183571891311e62e8357188d016e02d8f54a74f4e649d0c5490a822dfa9cccc790a7a2e12732ca012a1531de6438afb18d231cc63b83711cc94e5e51586fca28f154c5c24c39987614bc61c47198e32451a25dc4bb02e123d60bd88f4a72b481c230920aa70b23941c0920c894b2504252537fa2e64714125920ca61f45b4919830d23f547a6997916c86bb53a4b95435386a60d7279ac49b1e6a1a5a8f0c01312ea1e0a5bbcb8916ee0d645bd51758a5a2ff2831c02f1d470954751504f8aee160c37e49d7805e275a79ac42f1dda10ec24d94a325f6528275ecfa113b11ffe8b9921d054649120f0c1e10ffe2f2c1db8be49d77004c0144dad8c561ee26bdd6df169d2f5e90291690546484a5a0c7d512d654a434a874f0cca24ba4dccc812d6e31a2418c397214d0a967368f5d054a3afa1aec9b900ba0dbc1ae480da2d6488482c825b26fd20068b5922104b641623ffc3a907862f5a14ac9e515c907861e083cd076a36b2028c29301124cac028860904d608ac093849b193a57d4b8097411a7a58aa028d32b011203f4149860b2c4e4e0c0288f4f28be20bcb3281b5884e014e26f84eb09da014c81990ef22f63aec8ba4053852a413c8f491e1063e0b12028c60b09363d3404493832c4e09ac99580fd0cf20a4c222840920c63fcc4e486692f6e5ec40fc820f0fa61884289940507d6194c263802b008e165c2d980512812566a028c63104d608ac056824904e61ffc75e9177206645b415590ef1da22be4418805300a221bc0f0880103691ffe753822716823cd49179109103a206499787ff0fba001c029805102aa06d42b38157101a0f046bd506389364e0c8b0849b0112182c222826b273613f428588f1193a4e0cb13930f26565ed441783a11f425f1c1be82eb0e0e0ca49d68f5a9683418c82d9027063e2d029c1c49b24394e06883832324494dfe8b5922120b248642cf803129a94c3e04496049d3b32741158127041e3e84987495592aa3a7269dc3cd1a754dde78682951d7d4dce5158a2106694da68b4829523b545868b9829523c50fae1dd83c707922f9214dd4db07d60a8414d9160a6c70a4cab7933ca6b30e5c51a5355a40a42a4150916891d323a48b590ab054a488a9a5cd3d1d2d4d1628091d8a6871f4c074869aa67b3c34a6e8e6ca66724847b6532b81125b8281bc5a5206d4c560869314a65305e4ac394fca60b0a3c98285cf2e6d4aae9558d62a27f28ac89f531f944a4d6298ec07f285d4c6e62a875519014c560848a030e010536ae98ad1029a2c328dbc5a70b5659dc8db46ff8b5e28ac37f530f8b9e28a2985ca410c9d263e023898e82b306240ac5307859a099a8a5c107012604d2502c3dd0f7228148a552fd82be00a2979ccf116260d7c68052efa8ea27824a9c0bf2d3a254a976ca410c99131609a84c4a5d7)))) (q (q (ReplayFast.packedGroup 6 0x10bc64e95f52c9a00a44a3c013128e0e8a810c58d201b4af4a514f7b907607da628cc5711ca314276ec13703ed31467bd80850d1e014411682b11066032400a8edd1d6231427bdcc5711ca3d7600a8085106646627a7c2eb073d3b76936937f16f108b611696e098b3014413f9408988f311c5794c578c0e02124aacf5d08e239b236fc36d06aa2cd2116c443010b4d0436f808512aa0144158849b04593146a789398845b23c4116495580a25abc08782b111e2004c1cf83a3026e01fc4894085810a5b82177c7d50e9d021602882bd09361b7c02882b30502004c4788edd07425efc028864527ea01fc042802905de24e448589548dbf31640288c5101921b7c00a8e6518ad31660288c5101921b7c00a96af05625024a9f8ac718af2de447292049297252cb1e4c519e9e5b825bccc5916f131066288c4106b2315a7a7c0510dbe005424d843d0862239477690c312d74bec15946dfa6821f5400a80510c7e19147bd80c901820ac400994092052403424d80130faa532c34d8957158e19a4b1986df12d63d3a806c0150faa004c497946c938327045aa4feda3762bea7bdc7d5002a126c28897b329962b1c1bd8e1fafca15421bdcedd23a5005602880150c8e589c1bd4bd197a2387c6a283b11b4d387e70f83bd1a6d2f465ef8e1f17a10dee00a837b00a13166b5583c5075631625bccb8b16f22dea00ac0152c4e3df400a934091eb153c0dac5531c0500560da860b002906d624d81b4901b0694489422d993a0e8a0dac8f1002a014411682b1281203240da867901fa02241358c9d2b360e8cb30880c802b3df424d88f100a208b415880130c8a030406481b507021f5400a869b0cd258cc47a96610a223d3ea2f8f1a91eb4f3c1cf422da65608b2219c469086515466408c6f0aa22e12116c3810e9a1f5424d869b0cce045c03780512682144421e97b31dba143c3a281b506960de4009822d1272577cb308f4f11ea3d9e6f2855317bd3d3eb0d8e6091eb23d4b718b5a8eab1d547b34f2b9b320d0c70d4c9f8f86549447046d981264dca0dac1b500a21b6432396268db306d436c9626928f0a0c79583a08db3126c36c8947193e06d2695d2970669327e64e805105625024064860b04d623c4acd8eed1e2614a4a78444b889634c260fc39706690b0e1618d2a974311e4aef8c6697331adc7264947adc21b6604481b580a206d41bdc01326ee251c1bd849b0db1251e00989470e8640325b8c64726812c26584902108c6408a584c47108ca42124ecc0a5052125ae50e96aa836b06d41c047f18a8e15245f241b5836a14443f7c5470a823752116c0510fde0de20dac34b2e0906361df8c1e80a308b402887f1031a06d430596d4831b1fc40c68051036a4804486d5cb161257fc66141b5893606d490645618c861f4c48689010ac11fc630381b50fe20632475ce9f0fa64134a94896b1fda23ac4ba47f18fa6126c9a0869b0cce004c4a1418d831a1fc49dd8263031a08b4028849b0c163e845b847f1831a03b436793411e42213441e849b031a4eec0da87f1088a02249ce47f188621b2613892ae831b063411680510c16307c2a38c18831b126c0da95e30d2e06343648117109a2762364c697031a2134a0f418d836a57a43f8822d00a2304c5738c1f183a40e402881b5045a304c1b882050cf203f48de83e92422217440288d3181e0dc41028179140e06440c686c920c51fc6303849b0fe2086c0da86971e424eca3f8c6070a2206d411680512bd2307c60b8543183106d624d81b48a5745243dc44a58faa25aa0dad26f094a14ac0da826126860df2252c1b5094a3df49a141b5836a12941be852ba4de0984478825f2bea327408b822b024e1f54bd9934a894b49bc2528382836b49bc0288c9f265a097c1309627022e327447887f10cd63e847a7844508124c149718ba117323c4c9cd850b09fa14ac0da4b99a4de08ac02897b11d3a469c16094fd1ef62e623f8d26f04c2097cafa8c9d022e589c11581272b361114a2f884d1a7a1fc4b0f532da4de0e0464fc7d506ee5ecca654b8d993e2e3464948fb827e23ea937d26f0c163df2982d32d160949be982826b24dd4e0eb828c12a6ef48041bc4ba39746576c662532d9616152c567531d98265c1460c5305811249ba41bc8371609469eafc8ca8a2cb460c8d591a722ca0b9c8cb52e3997e33746528cd506854a362f39273a8d61aa2937c38100a208b460c85110a82305a8f9c7d30f0d0e968b583a5237d335666a8cbea31f029c22c4f9d940a0be277fc6b306693b262fe85949d7b02fc06280289d3b151c6624e79a5a6481473c91069083068c7ce422d9d3a092475e88e5045a01445808ca10702330c2ee805122d232fc420824d1dfd3a7624d8ebd045a09240288381231e2b1c6628e9d1726152c65f4ebd8936181c3ea869b049212945638051045a092465f83790a2203a465c854319890d760c092ea845b126c7648249045a0e040288aff231e09242f88443022e5b0c75e835ca31f1f4c12497c729962b1a764c49b00a23b24124838115fe4832764c49b1d9112963ea821b29965024335932d2fb24f8c97184a526093b268f980512f661444287918f1d9233528c7c2490faa532c57f918ea3e70924116838100a22bfc74e8ac72333110cb614e9d8936083c98e823f1d3a46649a0422d8a22) (q (ReplayFast.packedGroup 6 0x1684045938513ba143c21e8293234e01bc56394212caa495447e49dda70a11042d094410082143c288843d13be033ca2091a713ba0cbc370939d05f152b61499420a73b06844d79727269116869c28f35088210f414987452841117e90e924723fe478c2d0924485a73174b828c6e81175104020805f0116043c22f843d086254fc16994df05624beca51445fa70a5104020805f01160424086810f002a550421e85110a1e10c4a9f82d3273a537c2bb8583212a117c74194a2a90f4dfca1d9486a957487418e9172986f30dc8774a45940629140098ebca7af00f49eb549d9b5200a276ec655086214226d4c1331db9330600a865097a72f4c6d48cc0a9374b44328549991ca3ca2a4bc041038a071c525538588824e12a43cac71d4e45a2a42c46d2489520e53093488243441c90b9225024247e2a40c7db2b0a4cd279acf35288151ee37c8336a8eb3a9c8b9546f940605baa36cc3310ca30eaa35c75d144950261b38b3928121fb2a32ce61072a0aca849d2fb20450d9e1b397e2829f053c849846b08e244caa2ecc332e0a30ea47eceef11f9443e88484c9221d516e6498afd06da3032a20c4412881470e2e191c2a8ab4f6c5d18c3c8c4b189422e4b31863a2cc24e5d455139642b2a2ac46d08de42da1b0c36706c22c02598c30b23f10d3e1b38361069e2cc2a28d16b28873bd490b5441887a502aa1fc7d10e9d50ee8b49105061647da891d601145518963129122a873131c77a54378e8a3b7e76f966aa6eb142c5c04e75a21a0c2c8ff4c37864245ea573d37515cd23f661b8c3b15d623f461945858b0a167c73a4e719ce24432a1ac319248d50be9d684c111f550b6bd2966aa84348ac8b99247158a4432a0fc3712bfd35a66b49168a70354ac159523f8026240a8fed38122d545c68b891fd061a48faa0ac6e9120550468868323248d189e315862722354156bc696e893771cfc82a48fb91f626ea9f6d3ed135940a63e89028a81f1f443c240ab929e02aaa05d6e521655026a868635138250161b683551679261697d975f29be1eac4c2540188825e529fed2b327a50dd61ba9334a7f718b4148976b1ced4fd697d82b8a7df1f14bd5530588822cda7f6cfed13813c7e1ca8f1f05f12e6e9f88c4d25992bfe57f8b9a990700fc9824af7a7de2bdc6418c64a7df512cbc753eda9be4bea57fcaff19420d6c5804c1f8c56307c14753e3834227629edd24d222645e422691c8a7a739dcbb58478a79b1ebc3d586c10ce1316e912910709b6485a4fcc58313f131160f692f695e32bc4622835718b54eee2a58adca7570eb462a53a5a74a31744328c6e988f311c36f8d7906b62d329d2cc5318ba0eb4639538f8e621cf4520966aa2b316743569158a6ff481c88284d1241d4dde074968aa6c3087409d957b050200a29a5c2b32687188c00e4bf3979e2fcc1d68bdaa6831cdcb74532d9dae5032995c73f275519362bd864ca62319c4248530b922e0b52982c03921314b8ebec940d01d2192a641c37119054b462d9877f26154a5e9be83f0a50748ac8ff924702424432937c12122cd48062bb975685a7550402f953f01da0b4a8ddc5892d51469e00893a4a33312e42ec8104a29348cc91f846521714286850846108d2427a850d0a108de467282ac73314821bba811d20b2152119490340cd8f3a033241ec0131079294e0858a5293ef096c4fb49d789a6275a2d0c3090b41260e009898292ef004c4bb4bb1840a408a5d1c63926212e465d88b9087d70fac5d14bb187762ec20c7c36b031d229600a9054824300f44524035806a0482503c7c9140d204e41a881292cf54d44b34965802625924b1c57912c5246e009891a920b004c4824f4f8ec23d3a27bc6b509ed317e0788c5ea18700fca8743998d7a0e62842c08701023aea831c6430c7a4136009859487e308ac1f845e58f8a54221ecc3d90bc9408e32f97a69d6b081475a46ab841a1aaa39bc61d0e6d08ce12a8232a04344149039169158a4852809d45f269119f617d83271faa4e3c89c867d089b170c2264fb38c8a004c49c890b0bb5277605683370662071c0e288b313b93d762a68c0291eb53b447a8bec9e6b01047d9808a9ddb3cd4b6a4d7baf9e4a0a4a3c1a5128d3166316883b1309315e758901298a349d489384db25092dc64628b4f1a8a0d9c63148c5918a0d8c1b08af4918b2c9c1b68c3a87b737946f187bd07b51d5646295ee87b758d45a78dd719fe378c6d38dc517be3794385817b07b61d5259bd0b3245611c49224b1b85060ad255ccc7118ba0dc457948eb86de0db458d48c59af60db41b98de28e93463477a92748d9f37541e58bda8c230dac6e9405186ca0d8c5af401580a2182c00a449ba50611b493a401580a20054af144998e922ae2131c6090c8e23aa116c611045a2c9c1a68b36845b0d5c1b18d28810b0d5c6c4405180a2098c11680850d9e2dc421d8833018e030432387d30932126c2f895c5088610bc46295f50cca59348108595005205fc968851296e3014424d93608d9f181c1164263adc2110c116c05116e2021662b88e50936021462893bb04c6327402893f5045a5024bda866b18b24abc77697350b9e1b3c06480152b8a3894a789661240931466288c5711c9314624d8f5d18a202144198051045a031c06080c9002a49b45bc9703002601442f895c50886) (ReplayFast.packedGroup 6 0xf345ef4a1787860f046014283942e0a0c6054ea3aaf61d9c5544e419e9600da6c6d1ef23e247d2605ca17234d29ee5af8b4d06ca2c9251ec43f166d250e6c683571ba51a661af83711af10a9e27f8a3c84df242c34c423394f609bc33c82a704660a4c1a79157251908ce1538a7b04de19e44a18e65069e48449039057237a4a348b4859f006608cc75182bf017242a4417914a92870a9c53d826f18161f5433c8695182639941a7818d1372484c31d928c854f29ec60587d5002624bc5a0869b054e191431f902d085614e2153ca7b181609bc7208013125e2d043ea869b002a004c24a842b0a72250c4e09031054d390617d871d2422481c82b91bd00665b3c8b44c138026199433391308793318c1df8c80831b0f24606818d18252e3e58595dd19892b3e5678357171d0a9e57f8f5514ae1f0405c82a699bf3314b828cde95e31f0c72042a795e20a9c52b538599be37941d48dbea5a70e5c9694a7b8c0e302a52bca5714f54a3e9128773244531760c08c5ca27f143489f94bca31f1f047f24c0ba31e09bc6055209a0ba45cc9218c2f2455463e3058c0b91ca4a3c605829322ae19e49464c0ba51e463c90684950856455c13780150cf2481c82b91bd242242a4904859d005a535411982bf08ca02e4605518fa31e483424a8f1327294a3690391bd242245a42be85c325194a3e8c7868f241949e605493fca31f36b41378697092a455c5eb918f056a4c728c7d2fb239939a69c28f969b5b10fc9064c5d81ee59ea60ed5711b5a1f8256acad517822b641af8be295132a24b828a8c8147028c0fb4c1599025c1463443c9879231a41dd8c3e94fb317460a8a7d169d30561b583631bc5302e60e8c0b183229d47348c149567538c7588ab2a3034e34758918ea19f433c8658473251d2ef66cd8bbc98bb01746a28371164d29f61b28b68876f0edc1e18da091b3305c6398c5d18de236453e43c987920f0c6194a5589c6138419b933a8403082c1008a549cd31f1c7344b3fa3022d541db8b3ea3174e7c7c1839ea0d749e4835825b23154f6e37186f50b294e765bf854918dd4e16ba388b69573084451680ce83ab2ae40ea8b4d06e6374a97eca2b2ecd3fb6935846d24e10a0e14185949f6b0cc4ad183369ddf056c3c54d7b8cd6259a1a7c34f06aa3bba5eacc7f18c60d9461d49e59af649d214ac9e5052a2d541d58b4886672f541994c1b9f6a306a4e0c9c1280a3fb2974c0bb017229c291ec46124794b4e3158768a2974da490250c782ca0cda608cda905e9303e77a926a82d3304c6078c0d02d23042153c2a725d2580a80ed0c720392b9e969914b15ce4892863d0c704b6426a278ca2b09e14a068b9905d04ae4832931ca250b29497e05d80b914d1495633a80f905ad469e9f58594a33f3a9c819519d8b9e497a8c0c3c307522d228bac7b90baa1c6a0d7c017035e19b28b1c5af0c1d45666d482f88fef01cc10187f6a0db280ca824d2582ce4bf258fd28120da096c8c648ef863e49b23f6c63924250d9e24b96b286b71024ba1435586ce1fb21a7c34f06b62c8c1aa8b1e86b70db41ad8d2490d30f24434879711dd453632f88bc95cf0c648b542f79b520bda1b0d45b06c22b9a8a5d2d324093dde31c8f76a1f35bc493a4f5baa8659ac440850b0dce3fda7a8ca352d2e0be2262c4c509e536ae5f68dcf075636ca6d1cbc507d2593c70b46cf8946150c8ba43b99a6e0eb46b34333866636ac1dc8dea87f30fe43678d4097e70efc701464d8b1219324c8c99117e637541dc8da29e6b4efc3c2407fae2601fcabc43b39b4e0ecc6f24e2b863e4532522ce2b232d26465f983c5075636da4c0d0f92d8925ee520801c92230cf45f642c998de362468682c91bdd242618f830524c523f68c0919f22c60b9c8ce45a19b5224221a0cf5b19a232e41e28b9686672f545f141078cea5962045c0bb055901fe2bd89ce80b7110c21e85a100fe022ca2080ad00b6041c199834111663c947948ac71d7e0bfc7774341821204345224333820e016c9c285a128820424086810f011602b419982930a1e024ca10834111fa36a4b2a48fd958e23f47388eee91fb521c9034333a70a1684a20810d00820ccc045810700b62b1c9c285a100fe0054288843111fa0a64488896f130226444bd48fda88202fc56380ad01260424086810f002a1c740208029229636a447e87311e6a1b743748ee326224d9c96894a29e6b2b1c3289455281250ea47ece79275a30d2083c37900b751042d08109021a4e1438e804105f6016c06481070a2223f42d0944100b64e14083851101920a4c087808b158e50843768e1e820f1684a20805b01820a4c17d8109021a01fc79a832d0026244c0838a031ea23cdc7b197931d7d3cd62d0944100b64e1403f87450212043405680930026277e4ee891291fb05ac33f965f14063d440938f371eae3c948ac8f2880b7016ca20938511fa1444b0e48fda70a016c2d09441021a0104199c0ad0126143c06a911524a5016ea2080410b4201fc05f89df05f64e14084810d021e0054045871d015a024c47e8ac70a1e016c376865127b63ddc31c8aff2419016e199805b043e253a4efc15b1d7523f6a2093850b42043408480bf00fe02b4049874511fa27766d4833491fb010475d45a188824e1428894410082469c2d0816b1e96525a2d0c4411e6a))) (q (ReplayFast.packedGroup 6 0x4fc48089565019223ec318834b2abe27a6b718a96890b0acc09980c90456049c065878b038e04c4095812f02ba00645018ee3090a1b1622290db2b351216324822b024e004c1a5842b093a121477f84770d8a1d147bd46c5ab220a4c31889ef0a12144c38e92190d8a423493292b48d8b2a5c8b88461261d0fe61838b3122cd04ce362813304d6417c1c185111c3d04ce15986c5002608ac09389bb02660b0c4f4955f07f113160f681e30a1613124f4c0472bda56d4096839c82670a4c15986c5002608ac09389bb237622044f48ecd1c8a0bd400c81370266091c8ec90da9c8b0acc14986c51102004c1158127137627a447d8e4528c223d2722c4c70a2239141c14ecdab1e544c1218249242e441c91284db28a127a6115812702da27a445e84c7226e090c722c24928a126ee8dd8881137650b245ed5ed2cfe04ac09691d88d8b1b1445e826b0706144413583830e8a417c1a5816d1c8a46d49d682d29c8b4edc87d91a6917b1b1472288bd06fa1d14808875d281d22f672293b70c620d2c45e4e45a7e2436ca6a849c93c71dfc89187028d8b549491086c5134b09ac1bc46c5852603f436286410c62557c0b6959b088a125c1be87450e961ce44d2875b21b2278a1c4d13920560e244c046c5824e1b1476693211c89549691094d5a81a5594a524beb97d6535448852218526487424e842b08ee48668b5922120b2486428cc5191d31544e9f8849d24393cae7958b6a93c74eb44f154c7964608546a149e397d6278a9ccd3371d41436e22285d921b549a69c990b10b06389292dc4fd098146166a088651aa54556acd8444908b21942a2854317c90fe61fc82c30d764eb2090c1d1037a5b8c1fc81208db7211491291070db6485a87bc97312021b0284cd4a52e625e522f2d7050aca2dec5f085e517c5419e84c8ef5215937ee24e94209bdb531c24e4dcda15611bc90b4abd945209aa496cded157a37344968dfaa0870b4448282cf0f5e1eac1fd812f2d4540d68b9924304b641725a4c3fb25ed287677a9172937726eca664309a086419c184903522aa09548c243a7afa20e9c1df8b4888970c1c87b42c38896557450e82c2a0f740fc2b9907aa327270c93450fda53a41cc8cb97832525434625c823f2db2018c249444b943a112caae50bba1fa42ec8c9846521a20c3492d513581e6124a873d1351dea43da4d2d5130f7103ce07989a4a1c34edc9c681a509ed22f6b1a88bca1971be4aaf49099dea24248c94d39a1961184870976121cd33e6a928b8499d32e0c9cc49099dea242245ecd3917a25c1445e865f19d233e41d88ba6aa4b2a0463e8c2927de31faa91c75713de5486695951f89c60c9c3605473a8e60cd24f7c7a113dd546e3868fcca66f4cdc7b5550f8a2610acaa185b30c821b943bf849d0f66543aa83c5b30c821df4372849d0ce214aaa4bc3f112e5410e824906720854a6695a9496a1a34a648684aed801e2bb27eacfd5227240aca838980aa270fc433b51758a5645d28f7c3270099401693491651dea47ba49fc93f122d3fe679b9005099e3fe2a87c9730ce2176aa86ca2527692a5e54b8d4119d6355410494daaa172c946a089ff1aa554268dd850f2725540e02e8bb5152e33ac9f78d54a523004c324925992021e128c9d19324b20c3494852b58a8235146948ced164e2ec46b150dd8a8254b286cd40f0a1e42963ad90a4a197432c86e976121b14a2e2e285a90b3e4ad2934d1970ae64a2a8d8d2970485419e182831f20ce096c934508da3624232963c25b1aa14ac600c82448d6f1adc9c95081a58e4202846d7332349420695884cb25692ff62a6854f0a6a2ff26a8d08d20fa132c84045319ab214c46a854f98a5e3542944c46908de4a226dbd7091baa0e9c6db54ed9aa653962a48bb49b7714b42a18d6087730e9c6dd43b387720ecc1df83a71b7d24465f58910a973373ca5c83a7292a36caa2dc7a128b52fce5f98dcea9bb2c8459683ad16450ee61dc8d44a75732049d58c628d773ac455486baa8c315042a78bb88d770e7c1ce86bb28c1536e32f915ca9ab14d42a78bf6a9a327346b354cb98922bd463e8c6302f20fdaa60c1a30a4952ee601853717ed3b9e773919293c7278c6e745e58bc6179265acdcf1bfe362455f8b5b02f232d24fec40b297627f2a5ec00d2ea952eea9097052c2d52e66e783bd17d9278e6ff8d0d1bf2278c6f754979a825c146a95487afca31baa2dc7a90f5e14aaa2ac327281333649d654058a8214d46ae51b5a36a2aa299cc54d2fca32028daceb12671457e75894c2984330f461d8a771842197cc045043a08646d412a915ea4cb0c1418f926524d25e0c83351b189aa13248d85035a0860c2481a53fd816e0402956d60126e54986371877d0bab17544b951efa3de498495382e72559315e19a84f318ae34aa9d8c73700394a3699d88fa8f671ea43d787b30a5547d6310975c9ef73c243814eff87be127477f92cc99b33364abd4eff8c4212047bd4e2b95523bfc2614a45ae265e52190ca451c5646bc19090f6a3e3034c0b08e8f838e3a3a647c05d1932323c9d88afca34f30c45ba83ab186526a661989a91875455e009892f2dfd27b6315839713da28d2898c013168140c68d491cca05b005c76b4cd59d624bec3434c0ba4ea133c93f4a17942e3352546ca8d016e2e7250bca171bca) (q (ReplayFast.packedGroup 6 0x1fc25585b1110246ec73b812108f21d9c85387d7267e1c6c27f951c824301fc255847d035e188cb3580a92af20a4c13d92b302423d842af849d08ee0d2c422921907665c143f74845893a11dc1a58335027e0e04a849219108a521c4fe8cb4908b42343fc85d509aa298a3fcc5412995048603f84ab01524acc73b81af0c4659ac8dd88810b62087411b81210a22142caaf8d250fae1c6c89e87b8824301fc25580a9256608dc115827b08fa127423b81af0c4659ac8dd82b105260d2c3fc82f3243204841d9813f0a8227f23fcc29306ee0b9c47a92190666598414a854f13fe55145e042e785ce07422ead16d245e096c82d455189821adc19a4389a74a2de44228550835f01fc1588389088a06bcbca848725f506be1c48445035e01fc2ea85b11cee4bec3ad8415214e144a362c2cd2b3517561c4807f098b0ac4bca438980fe0e242558fe31cee1d6c2d890d4895701fc1588ea0871301fc10e83890e8a2a5c242c26b07010e26215849d035e192403f862305620e242d88fe31cee1154240875b214e0e042d890a71cee087413585130a561e84242847927f60e541938ba1009a08ec62c4485846e08e448d817f096e47bc49143898856127415892cd071208740f680a11cc24e441748327009a03ca173c15b02c2248a0d7c293098e06bcaaf82fb2dd506be03f90cb2abe06bc135855e835f10ac24e8649056208740d7804d03a20cd4108855f047a121417380a101e60ba473042e78456049c24e8da91bda4efc1734485843a19c4b2282eb25510b9e1158127043a39dc22a8c5928ca19b211ec22b024e0874165823704fa52720d7c649043a0c9c0b3815f09c603cca5289ef092643dc73b8455005208f49fd41579cee37b2099c047134a5f04067407f856606bc03f80c9026609ac82f815684ef1d14aa141578abe387a099c1af056601fc8dd88810192031c099815704ee1114acd93f101da44dc4bb898d275a23d213bc22b024e46ec440810b02220b9c72c8fc50fae3d6c12383350032273c13b42e78456049c8dd8881281a25dc3d583350b4251a44e7866d04ef1314a2a88f482af06bc159807f11020324063928702ae3274222959b27e244dc78988f50a4a2ff20abc2b300fe032400980c7250e06bc09983270456049c8dd888101fa0bec1498497021604447898a03122605ac02784c70a22142c3eb855f04921c6c520864b0b2e055c13b88fd1da2118481e4277a65e15cc7e8907920fa0b9c83241579dce4cbc2b9907080ff06bc149807f02ae09dc82f942122e648ac3a294392a8509de0ab807f20be09ac0d7813300260a4c2158881093a46ec23b921904ee16cc194966b11965a2c97c8ded0a2a2de213bc55f18ae521a0abc07f035e04fc82f826b0696157cbf294ca80ff06bc09982b30456049c242807f088a1764acd8fd327e244dc3eb898d22522904b3585d92b36041427a93f1057e01ac9578249066a3c4c17d8013052646ec32585970baa06c406180cb0052047c0ab89811b1a088c40b882504ee4a9c95f8ac52285055e83d90e7005e02f40ab91af23561fe435284aa8bab3e1c4e79455122101fe1158127110212749f88e590fae3d6c1238335002e0064031958f00fe3d446f687ab29c512161598133134a12120d7c1330566004c05686490c8206bc13585d501d21b140498dfb088a39043a2877d0efe1b948ba4e41826606bc135905f0baa1b1407e829306960cd42af8cd91faa0b4a6fdc0ad012603a408581111bf6391419a4dfb9b520e049df90a68d8b04cc2ea82b30192031c0d7905f04d64a1c362842b193a05c42af93a68d8b03240639287064e0cb4074864900260e0439c853921ed175615981af0266004c05682930d8a030c0658dfb088a390404994210efa1dfc37285d49c83071c0ad81c51c8200a26fdd05f04d6004c1a5842b1bf6157c1698c570e8a543a6fdc64900260cb41938165070252944f7853921b243da362c2b3035e09ac82f813305261b146fd94211c8b1d141c04dfb9f0e0bec02383270b1e4a1ca8284c720091b1615981af04d6417c0998293069610ac24e847724321b142af82d318ae43842a0915a98af502419a46c5893a3e1c0098047065a163c0798389a94a37b20d7c64902660acc00982930456049c54b86c501fa032407492e32b36111424b810b02223c4c0d783351b524efc48990a7009e019c62b8cd9071237ec11d851312e61ae42844dfb8482160c4e7891098af004c54b89bb8a16315a0d7c0c9018e08ac0938013064e4a1c50193b712263a240d746c58566004c0998a970d8a030c06589a5066a26ec22285d900d625cc1768028937752540098a97085612749f889ba952f1df43bf86e5292d26ee4d2822b024e19043248013066a55ec771959121a20ddc2798513133e516c28449a58456049c77746c582660acc00982932b1e3e1c24286c5088a1764acd897327e21b946fd46c58456049c009849d27e21b143a2877f0df2541c28946c5866a091cb15858305f2273c9c6959103da37b2242cf872b1e08ac09380472a0a2ae42858182826726941598133019212144408a970d8a18c444091bb002608ac09389bb069612749f8955f23ba27a647d89e8952f08ac09380c90196004c3c581c7025a04ac00c86c50456049c2158eff145112161598133090a1b14a4a80c9093a) (ReplayFast.packedGroup 6 0x154c33b43098612412228bd29f252a4a6c265851712592e662c18e4717312ede2978549176d432e2ef9240a17b183421e851104d6101c1f895d4805701fc2da861d0c96188c0158aa905653fde74292f70a2a033a30ec02b00fe2aa430e81d100561f443c28e218eb614445f54aa98a22517a4c1c26b059a58aa411c64b110246ec4b19739130500ae03f843b005519c607986711045122e245848d00c658aa015c02b0701257621a807e89f71c2c0bd8e2109f500ae015895d00fd00ae015807f0456049c12f8249098e18742da837d05f610d426f850b1552192c44091bb0fae3fda554c76b20ba44349239173248200bc71a495d887a09aa206c335047a0aca015c381005601fca2f861d03a100ae1be807f0b6a517c9c082fb00fe16d4203804504d60924015945f0c3a0a4c3b58641066a0acc4ae957b0982527c554838509ea16ec2ec868725f611dc0de9219079e214c42a87db10361034110916e92bb01fc30e945f0b6a101c0228013001a09ac1598011066a4efc4ae87a1086a1e8cbb893370a462faa4aec22b024e3a5c1f8895d059a4dca212c013084a44d424e50b1aeb2192a845c327294d421e85881a324d141f621d807ea0f746bc95d908b2f064b12815d08723564ae4bc192c29fc741748b992352f06490a588c923048d2b461ca8a28943b27bc87b495fa0ba45cc91a95f324851f8e92384cb248106960d287c50fc62c4c58883ab15a11876ba2807f80fe1874132805a8b8b4a2c2e291a50b36468230eca1d00fe3f8c30e966b0f560224009805b0102110481590652692502c1588f612b22257c8af81b11cf604c49415071a2de3bd4913503d87ba453c8534ec780863b1caa7812f0d813f8e7f1902b00fe1d1481e4fe3a05601fc02d808704be1d14288844120ca0d2ca5386311fc60ac416889c3253141961bb805aa08303cc248503d888252b2815c37d00fe016c1248441143a46ec440801305260bec815966b2a86232c1948623098e1384802502b80fe1104149902b2841315e2638c569f57188c5dd8fab05f140ae03f805b04be1104044902b1eba027c9a4502b88823f8e7f19794a04b48bc77a91769fc70acc7f180a9025e42127f1d27905653f5688692411fa713449154fd187ba0bc27d6d7c11eb93dee18f830521793d7604397c321092eee14082e921092d165a28bba975f14e491f4a1d852619245d78a1d00fe190400989410e8a016c124825f1eba1f443d58784945f28bc0e44f5d8e3a14e47ae923e9b1b021c6c6817f04fa421250ecbaf00fe0a4c22086a980b6097c124922b238a48d48b98a1d0d52131ca4088169ec3004c7c3895e9ebb049c79b8f571d7e3d8c9398bc69eb75e547a8ce77056528761248a1c8113022402d4ecd8efe49825d7c43100fd2d165d28bb315a62ec45d7453f8a7e0fd254cd165148b491c91589d3248106965a28ae080ff01fc0d285ad2af210fc9a44835815a3cdc0498ebf2872541233bc53d1c2510b654c805c834b29140d2838d81924b54b1e41a5834a291403f85ad1d9a1d349da95e50b9a10fc64e975f1e26500c2af8bea83d71df43bf931e834b291403f8261071a3b3441a82b1271a07ac64e81a5122610b4b26438d80fe098452286410c1a17e476682b11f5a004c4b9843f085e3274afa90532c9a244c0bf84bb071a19dc78485132a460df2766c07f2006291603f8a451d9a1d74a7182b11ea21d34a6b89f90e0e07427a8cecd148a004c03f860d0bf225cc7de837c9ddf12442098fae9d9b01fc7be807f0c1a10fc7668eef06f93bfeb8993489ddf01fc2178a450196004c2fc89730dca0bb47778f1326913bbe07994a509210bb637282ed2fa93b3603f843f04c20acc720ce412f292916766807f0c1a2912648ceff2439291603f8a45002617e44b98c9105623ac47a7955f17d5324603f8013148a17e44b98eef05660df46488e772f293bfe923831f22e53bbe21f807e948b2914766cf7d00fd3906be68478948b01fc306837d002601fc2fc897305261b9452295231c812d165a28b509c831b947c39505087e5082522c01300fe17e44b986e52a4601fc15980130bf225cc372860d04c216b4a5289ef087e10bc289817f148a01344b384792f29291600983272c3612dc5224d8d920a05fc6c64dfba8c253b26c6c3fb059d35d611b8028996b34ac343947297fb4abc82786fd0a26560497386af0a112e865529545157d230e10388c28487090c82f4a63aaf237b24fec05d19da2ee46b193ef153927a694693ac92ef4a2485542e785620b3417349118562013411e4845908a23f691684cb2465211626a846f21d5204e40994628fdf4fc473b92cc8ba3133482045b1806600f481244ab9aea360c1d58bc8890f1a1c5f5448391ea153c2a08f5c8243087411c82cd1e2901fe03f82b10242045c24b81afa5f63a82090c1af024212ac2418511090e5b6482f84c5a672521a243c5110e8a18c41a5826b06ee58ac0068019237605bc17a89e88907120c2228121095601fc31185d10cee121c26244838906157c090807f056209ac7d4847f1d41120e1c084ab024201fc3118483035e0ac41358fa908fe46ec2d887af0a2658acb2280190a121a1c26145b184d6398400b962a8957048403f827d0cea58cc03f82b12f2a4394090447dab3609aa090c12100fe0ac4a054121835e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35f4285817910950aae44f889d108e20b443d8a19055632824f0c2fb2e0a0fa442e8b691a7113e627c850b1a69212e75b884b114622542b289e11bad34e65828727194934d66e98d31ae0a38025b4c86110b621f441682ab88ea3a9c15544f9a1c213e46f18ddb1b024bbc2b244f9978a5c148ae885d16d2382c3cc88912b7213e24c6c2a1047a1944a52898c93fb50844e7d16124392636135833505f6480405786510c62273c24e84452b36263497b91372e6207b49d681710a2e4584b7549cfa7e2566c1238445002e006407b89cf2e2637b24c3d0171a7124c619b82a08f6b03cc6f642a1847a1ed482a89fd130e034c9f382a08f6b1ed402e964f047a31744c3963513fa05b409f8b2b0a1624c4a638d448147028c88a97128f6b261c4fe837d23221ed4138843f11dd333e64a8541193130f609d93ac8403081c100413785ea0bcc09b938c9647332c6519545199d27f611e89fd0b6a3a0c4c380d316460a6c62e4b23886a0c824fec987187a2c8c4fe4c51972234c49de8c9293fb017431882112a162cac1be89fd205e31441ef85130a0213f424e80f9259a07dc28f80a2964730f44c3963500ba2c8c53e85491c8d30f61be8e78978f5f344d640a3a3ea028cb894a4ba80a53e46a9498794962f1c023823d0aaa46a40578651187a011ca4a95ad292a034404c942b294a37b44c34c3d94962f1c023823d015e19442aa91a9292a56b402380d1013252946f689c2978f08f45e3905500b60e0c1a98e791cca30cc53b8c3d0ede30ea5e3ca4b047a19445e394d72f6a23ec80580af1a8616d40d9804911a250ac2128987930e34d26a1c8fb00ba06c49418d432dc6542a6a1cfa3127e068c1a581cd03f22c8a5e3d00b259d2c8e02e84f3093e142c5918d45164e356c6d196112a2d2c8eb828b230ade350a547cbc7151d0a861c18353240a42a45738e6522d20a846064a4b847a194452594d7213a317414d8e83189a3efe2da8ea09497292c11e8fbea13b0df48c84c5d98ba01727dfc0af256d3dee1c190c49a734284113881b115a34e415092889a7334e484e4c97992a14d464b4c8fa1763dec8504931ae0a0fa45938a9d10ba218405c88050fea5e644984c5d95fa32644ff8c92978f4384661876f19b9292e1be823d1cf2292c73c8b2b047a4d546474a4ba0aa430211ec02b04791e2e3918bc68ae30fec48b92f6847b15c411e90eb02ca1e2c525864900b6419cad5816511ca485490384d505a51e2e2b88a4b21d608f40ad816100261e2c2c18fbd1eba0acc62e827d1aea42141334f5d934a030c7ae826698bb398400b824721b11e2e198815b12e63efc2fc827104d208e43c58fab0565302e3a48c0b2509292e8dd823d0ae243ac7df8c5d0566292c13d8fb4949708f42b890eb23763efc62e81652b56292c86a90e791ca408a86ac23d0ae243ac8dd8fbf18ba0acc1988fab21a931760b295ab02b6058400989a5038e030c0e289150052099c01b9791088a317424e4a4ba37615c47df888121d608f40b2815b02c2004cabc86210b5a292c15992fb015200a4873824100b63172525d2d702b605940b08013134a071c06192bd04d2292c0148c5d98ba144a875c3370ae300ac2b84987930e4872821c22b024e1e2a2b8cb2b15ce01742b89205242a1ddc6b390431a95439e84290d4a1c3385cb828de6a1b708ac86cd67d04d1410e4ff8b2c985710d49064571805615c411e8c2b28f20f7c324801315ce436ca5f90d90562011c821878b047204c450e50d98ae219245738b2b21b1436e02d906720394366ba290d9127e43e286cc05b20ce5172864c0cb1fed15c66158b2b0ae20ac40e8823c8f671e843d950c586a6408a615d0c512ce30aa862cc2b127e0a4c47796eb248e135491548ef91de44ac18a8319232d30ae3248ae7218a18c46104c01980214f470849d3a71a0be2216c75515ee4534a9888a1117e1a0421685e311d63402216cae918560dc4612423d80562b9c11e89d32f2200ac216833721834074835c05b1cc9274e216823d0c9200ac19b835300b6419c4e9501d86a65172216c23d00565d14860842d2f2259fc1a993e7219241ac237901ca1930d4c8a38c14a18b016c833442d8ed64304ba2823d005618c40b684e30a1610b22f2c5490bc910b61a9967f027e2b9c21649d395ce5172216d63500ba10b44e9964f016e17945dc50c1847a00acba2829321813d467a88ea0a1830bec472920722d2485426a8572a137451c8dc50679cca4ebc01248efa25623bc8c64c0f981e46225fdc5490a5e2fea824c49d1656483211ec23d165600ac49f920c8ae30afc14982b327e23c4c24e927d224e46348f58571250927f6a81854113f9259e21d843d04e108f6015823d066e259c198423d80560cdcba28331025e4efc83384c72bfa059c28587a30f4e084484c82b3209208f484d844301023eac13485831621426e6d68270a133563c6cd8ab8a0cf00ac19b974520ce411ca5e804304e2099c2fc842f087e091ca6f9098a0cf0cdc198812f2a09259e8dd812f05f2259c86a8bbb0565259e8dd812f05f22204ac794330562026c86893eb003a09a211ec23d12cd274e84d90c92182274c862504984920a4c82490669aeb09f46ba50d5a69609c2868c2f918be091a824ca5b016e2b52723cbb306e22b4a49fc44129fd24b649f92f68cef) (ReplayFast.packedGroup 6 0x25041774a5798963d5452b820b229a308c574835718493b0ebe483369d6f5becb5a4b1f963e3adc8448259207d3ade12e825723593a1e7d2940e93c716cc38181d313c6144c35996949c17105c9884ddb888a12e41194dd3986230fc1d68c3297bb2fe45ff40ab97be14bc5ee406d80da02aa03bc7e9000e01da219c433203d02ae0e892d502b602aa6ddd38f2a8514de371877d0efe525a298c5311b76359c29b8d5c9b8f05b473c8dfa9b0b14bc2a38dfc8a6b150429a854d1c25320e31e8c828cdf08743374d3d9a7a27c241dc83b1b09265610e89949b03536473c478b84a61e2a6bed58f1ec119de2a4867689174b342454a9784362a5a559d2fb1565356e97d91809a87029478f4d07802a4dda2c3c1a32ef912ee009930a834f069c25d42a5a6c60a92252c5870949258e00989628a43029c2904d01843e3a1a187c21d222d0b9618782e48e4f0d7c3934cf98222479a67bc21b1e8d1e763ce8f68994b02fc7c74c8d87ba3b0a644d3b30d2d320e10d8dc68cdf19bcb174a4d8ece29324d3c09f134d26ce1df89b2932b02944ca49618b6625825e7c7d123c11c4e00987128d9f43748cd406180c21b3ca5d4bcb976a35041e09184973f196432d88148a6314c46a94b698b5a17e42ca4ad1ae0a0fa41d4885d16861c9c6b84a99a10e15ec9c94a8f9cf256d48c84a8b9cf24adc8c843af8bf210c41d74a6b8bf211142ec826a948b455413548f9866a01347c1483b86e2590a3f7ccf71a011b1632e8d06840308042b2469f888a4abc82f467186e623e22f2c4e324b515c609d86bf0ae1145e1d48bce878f3224b828c8c815310c405443af84be176a155c3c717220ebc5e542a1801e40520b1c16302ba00a211ec12b0a1102a6217827081470aacba2823d0152415405182a105f619443b580af00b6111477d81c1948a45ca054c0a908620aac02180a3054208f43288013294a27bc0e092870a2e144cb0d8edc8a2f4a1c06997450ca2004c0af9041266e5e520e0c23d0ca227bca5280a908620aac021974501460a840578631002605940ad8513210a410433881c127523dac28485170bca4b62338c6510086059428989ef2e8a09240578ca703824ea42848c0b25b214162aa848e838350ac3ad93ed0d3e123c7da40a9847a141406982ab014602a49a797452f2902a6282823d01a60aacba2824901460a8422281c12f2a02bcba284451df60844069865100261884338933702ce142c0af80f3083220ec0148a3901524cf20e0c23d015e0aac77d80d32e8a028c15082fb194e302c19386c50a9e428c0e091928d8b2e4c5ce8b9f0ede29aa338d61b0a26105473f450581460aac150823d015e1944318801302c205940ad85050d8a16b49a78e830ce250ac9d491610a2d1b1628282a1055605942898161047a1944ba280a3015e18c42228efb082a3b8c7b585172f2a17962aa91608a0b0a84155816502b608f4328974501460bec3b580af0a0a16b49a78e83285652549d482f91531141611e82a10556059428981610ca25d1412480a305f602bc22285051df610546538c0b1dc63dac19397950aaa47c47fc9004885b14f45ce4243a11a4b1c84040a3847a2a2c06980a3055658d421694bd2c36127402d9055240217941218a8e8bcb0914a5b442d80260aac1508167093a057c0798477151658d411e80d30146016c82a86510c6210ac94394a51bda1b143ad84552a3a1e1476b8b9b0f760a6c21692190bca5232362d63520aa480431887ef2e2639dc216801704861b12545c49d00260aac150816102b603cc051823d00b619442158a8b294a124a545c47720aa0594ad585c502c246a45458ad10baa13545324ad1827e23943fc4a8f8c6220ac216829b26392a2e0ea82d30baa320c200846f10ce42bc80d912f2169028e21f80a293c302dc54540a385560a8411e80a3009656ac3d296f502be1884212498d8c4657dca2c41a59a4a411a051c49d055608f432880130856028c8058047294a46a489a40a3847a0a84220842b093a0aac900898d04e209ac1a58327045606941238017297a20ac14d80a2834b1fbcbb58b9a8147049cb1a821108ee0aac09f82a1047a1944318801302ce142c0af80f3294a124c051976b173648645478a8910964ca40d2498d847a0a84220842b093a0aac09f8651127e0c9ca6b826b1736516414d92010456329c5478ea10c424b5c7e281f910964ca4498cb012e0a2c12425cca12e0a3292155c2ab070224c2362c0d319f20a6c9c146a9a016034ca4a82f88b4327b43dc42ab926208f41558087087a1104218848f0aaa4fb4bca44f99cae1aa2247c9cf0d510aae11e82ab0b5a10fc21d8e8313f90aae150823d0ca202bc15585b5086a193c7418621091e034c91d84692165123e19a949505f2402c0e842ab85420cd44988249069608f43288631131a55bc135822b09f21114acd806b0d8a0b2c4f785a1091e5acca578e77177a0e5499f81f904221eec0e880ad0555168697d9348855709cc2478e7702e2127c15544f9847a55bc1508335240202bc328842b093a13e40698211009a212c165823717361d742d0484b95a20a2a27cc49d085608ac311827305420cd44988249069608f4328863103a202b43f0882f072a4b343f7817121fe52d424f87bb03f20aae223833505b20becb7184f913c20aac2b28b4f1b9e)) (q (ReplayFast.packedGroup 6 0x44011833702ae003c20d867d8c160e0220dc0110046003cb648483001e004428984f504d6008c19a81570c7e1914149841b09fa3a8ca4f83f10d22257a30ec61d1581106e0e886450c7e004c3d982b10196267c284959b026719ac7fb40238022055c00780130046182c2f889390836057c33e86890d1a5d147be81328837004c0ab80230be224e43058011001e106c33ec2eb07020cc220dc01302ae008c2f889390d1210bc346860b2e8a0044007851302fe0e04099c331046638a451a4023ae8a0044149802302ca057c099943301360264ac782110a1606bc2af8249106a28e20d7c271035d04ce011801102ca057c27181672e8a04cca8e8f5082670acc1088157002604cc2af81ae826718fc135822b1aea049c4ec8479148a28a42928691252d008e01181331f0e5412099c15700465d14008863f0c8a003c0998381035f399484d41338566004c13582710a26586c19387b3026651c49e98ea082670acc0098e6104720b2c48d84b71cee3a82011c1572e8a004431f8645001e0a4c009816102b6144c3d9841b02660e0447283310466008c71490430d160acc9ac87b88267004c0ab801102c2056c007851308365d1413589c9026606bc159461d9742297a20ec203169d106e322863f0f665d143cf87a30d22111420d841d09fa24e449186c1064e09c46ed453fa98a30242a48e1a87eb151c2a98bb8873b1ee42ed875e80230e74007838306a64834007815700220fd41ce83530706016c3478495086a08cc11581270a7e22f47328e79187615245ba453f85264814161902109c60a84811951d08b10fd61ce8011001e0d4c1c1805b0a16055c1fa853f05621874276843b1cf223c4732805d29c629dc5758c33187e30ec6e9959f2f0a238230ec23323321114344919c8a7f0d4c1c190f909da07421fac39d0022003c1a9838300b6055c149843504660fd4810853582ba410a1fac43502ae12541ce800f06a60e0c84982b2873b0fd40ab860b073a1104478843d0a6a0ac4b478d7d01360e8c1618f1a8a6b51041ce44b99c8e01721fac0112abe0fd41ce843d001e0a4c595902087eb055c305839d088223c42188087087a0204008863f0026138c0b18e5f01864b5438b84572f290e760ab860b0022557c13843998a8e14bc564423d86fa09c20f0c10514890046008800f06f9004600781e106a6004490640239cca111427e8c0a8023055c00781e100b618fc32280130d221a2c34784350856399411985130f66004411e8398802308ac0938353001a004411f8e272322008c6e9946c847b05bcaa7823c83c3055c007860b127e5efc13880870026144c0f083999cf2132a1c4ca8f1bf50786576954f1db9055e051800f8a22003c0ab86470c39003e009839d07ea191431f86070faa016c0f0945f2b56101c21a82b3001a003c4ab88f10d36160c86b86692da658fc82f8a4d03a214fa0f0c39d07ea18fc32280130faa181c02d850f02ae1c740f0838912ae23c422290d709720de402d834b066a1a7c26093cf0cfa4e921c4c1e1073a0fd431f864500261f5430389410a1e055c345849506f2016c19a84c1275a0e2405682b11e26024c36c87b9073214943b482e905922d2406588f48593521c6c285d508c20b221c4d3ad03a223d20f0c39d07ea18fc32280130faa181c02d89410a1e055c3a3832703c2255c478869b0d8219a48e78017297a116c54c41e18e8e055c1ce83f50c7e191400987d50c0e016c4a0850f06961a2c24a842b03c204cc789905f0bb63ecc5028b990a6a4e920f0c05b0696004c15992fb0f6a0844b0d8f6f0aa21ee41c4839b207a51c40f043898712090c47a47b580262a64a6085350cfd1d1e1ce837902ad0fd60158156873b055c306802b0c8a1f541ce84352e8223c485e439d873a055c1bb83f50562132c47d933b22be4eb433fcd851bf214ec70144cb8996354c2a68d66899715042a38d5887eb0e740ab802b002618343ea89e71392143c1bb82b325f650044e482b304d608ac9cd8127088a1a2c3dc81d11bf623ec1cb8a48873b055c015863f0c8a004c3ea89c90a1e0ddc12482932b5605b4576845b09960fd402382b1038a422caa794c1073a14d452589091b6e3b9a265c9e70faa0ddc30689572e8223c47638a4487eb00ac4e4863f15da116cad5868b15da05b47b786b729823d046478a4a85df08e4730415782ae3a1c2fa87d12521055e4bd833700260bbc0ab874702ae25ec33f805b0a1e1c7414983311cca13041fa842721fa41ec8158777099631ca1fac50f12f60cc4260867f02ae0cc4097805b1cca1ed4a82884507e91ed67d28e7b281656449a441578a1e25ec19884c1025e10fc00982ef0cfe016c73285ed1f4a387c00981611cf6055cac887b50939055e15992d502ad19fe009860d2e323e942f6850f127e09a405489670662021c09784c10cfe410c8208e7b056655f4bca497b984625ec61282932842517c0e88dc6984b016c21a843f1cf23994b718c34984725ec49f829312ce50824bdc01305de308c61287478e6a1d1c7a5897a984b308c287801305de3e94576816d237656ac9c98e7b1dfd308e0b68c2300b6143c00982ef087e3e9473291bb272639ec29a8ae71869308e287860d1f4a004c1778aed02da46ec9c98e7b04e202040438d01232214c2574c2cb20a10bbe322863f0c0e) (q (ReplayFast.packedGroup 6 0x1df43bf81af04220f264ba894114650ebe023816e8423016c00780a10efa1dfc32381af07be54341e482e70b66239410887030d6a239c1d788cf28be39940e892052876469a1d7c00f01421df43bf8647035e0f7ca8682e705260eba164c49d05910ebe02d8e65075d08461ef877f0c8216cc54b86e512ca204ca5b89052e6a0ac48118407142208421e4c1af07be0284323800f002614dc7668023296e12720d7c00f01421dfc3be86410c8e18c400982e707921bb437589750bea0fc45638269184217d40d79169240a0b4c18e87f88793003c00980a10c820f243be877f05ce02045b486e30bf20f6c59586470886099c728824700ce278a040c27104d20204206c3f1048d0f6e3208a970dca2da413443c981420b9c007877f0efa191c3b586c305265264a8683c9119e016c47286d322d248149089057220a46f42cf8e99063a06fc2268817103627d441f8855030e35bca8d83d08793191c02d85b320ce0a4c1d7c8e522d2481c77a84d70ff10b9e00787450142003c323807f00260e04173837c873310d4213848c869345cc90e831d22190b9e32085b30df22a5c372840716d2021c13542c9a4ea132493f4133803e251c14840a18266003c0508edf0a2250b2160c5f9047209a20d7c05b1cca295a0a8d21709ae441a099c1510142003c2d991bb1102550c1878277035e0acc0998fad2e3104ce0a8800f0b66028409980131046550c3188dbb0e823ca44798a5684ef517c15941af82a2028400785b32376220418782b3015a024c6dd417f82f20d220a8c151001e13bc27084eb05f60a4c1cc4151801e13bc220843f0266028400785b32d16298c0f681e7039a06ba099c00f014201fc27582768143003c2d981330142054430586070d1a1a241b487eb25fa08441ef8833088608ca0a8c00f0b6618fc050817f06d238fc35890d702a204cc9ae827104d20204123417f82a20284099800f0b6609c404382690102004c054893f118e1bf4827851302fe091c3358b1082a30284099863f001e16cc0a883691c7e1f54358805b21ae1b4c1a78c2b04650846ad5832e82a30284099800f002605442d995ab086a0cbc35a8c890fd5054602d80a1026618fc00780130466054473282110dc2322424a80111c3e269416090228423016c11985b317f9054602d81330142003c00981510dc2143c4978c89092a120c73282110583270462385431ea9084619784c10c7e004402d81d129820ac40658ff726fe0b220a8c5b32f91028600784eb0c7e003c2d9801309c213bc2888211299a054435882c105ce0204043844101423d6c08297f90186253c8ca42e78c1604cc13842c1801e144410894cd0d621abc099805b046608ac0938a0b0b164abc0114211801e13bc27081330c7e004c37389390be2084449f832f04e209a44788081010e08e472f8fab05664d4c9a442118026003c37389390be20bec28884c70266016c472921120ae481c61791688267003c3a2800f02660cb49ea4133801e1d140078133042216cc37e86af2b02182c28982c104d610c428497f909050b0610882c128be074424142c18266097c007821106d2144c00982c10b665604827860b0c7e291433582372d660044726810503a20b9c86443999faa5baa19fc25f2c563ab452242c18b661bf430586910d1623b411582c084230844aaf42ef939a14bc6b042118266182c00785b300261b9c49c890b04225efc17783af04d50bbe12f85d900450846099860b04220b06220826a842318fc00784950022004c194821109c25a64a6082b122021a7a108c013001e1b9c49c81330a161a441f88751047208ac24a837706520d2c36186311be20844bb58104842358d410882c107b6327c79542c190ca1fc2108c3332cc20a54aa2819b8a8e12aa0abc3c9187504ce722800e820b19dca788c030a762fda011c4eb0889004695e896a801f003c0088647014500460ab80230886110447880110026016c0408087020a0cc419b8269025e34049cf8133056635d492b8fb4826708ac0938d011eba5f0455c850b1b350416011801100b6021c04081570886110447897bf086210f4322800f0026097c7d98105056204cc2898d8d18b25e52099c44308825efc478810500b6097c21e951f066a2eec720410580b6021c040843100260acc8c581050a2605fc84280c30905041621e95208143149c72f8523014e3b9422d40238022055c0078023066e19f4050841b0022008c2af83368143106c285801100460cd40ab863f001e004c135822b024e04142028427086a137c478813304224264159840d01420ba49cf83950cda00a2050c29113b202846c8413391e209ac1158337066a0b641a5863f0526074473d80ad05624d4ca71848b058204cc0cd42c1ace23f8a0cdc2ef07320cfc1608e13033636fa160c2c10e2d0cfe177839910920cfc6ef87178a76377219fc57f0582383419f8d98858314ec6dc8b631c22364c1d682c08733082c2b288a10fe60e6436cc5471bbd0e66780852f13d50bbe1cc8ac30a762b2a082c011004609ac20d850b066a055c36c8211020a12541778cd528e504162228a4514d6244408242ef8456049c00986910d164dcc51a8939003e3e1c17746d9802209ac0ab8645002634ac7de8939121629ac2eb8691267e51ca34fc22b024e18fc348868b26e624e43b483f08837) (ReplayFast.packedGroup 6 0x179e911846d242d117622e955e8a9b15fc2b08b4e88bb153422e84c70bce10bc17d807929464fb4a5096ea8bcf153403c86968a9b144422e80790696179c0b280d30f1223a42a697051d39179e285849513764bec65a457d9092247222ec07908ba11046d2445d85260bec33c84c700f2157c124860b0d2e1714215902505ce41c47cb88b5116e21b440f8af901c645b2132d07f08ce41e20f0d07f20f211ac80f40878c9a38fa03cc065010e01e400784410862143c22e8065010e143c0514065810e0194287837c80cb019403c826507b6097c043867909ea092417d843103c10f6e2be916d0b3e48ba0f0c5e703c2209c40b88190fb61f741ed9237266a471a0f0c1e122ed179e91391c1266a21d445a8f97245d0dd61ba882683c345bc0f091528a0b45dc753922e89f348cc753917a83c33bcc7cb4087810e019427c81e100f20994124800f08621d142f380af0a09179e38e9243146248d2282d17313861c1ca08408780ca13e40f0807904ca23c43a2940f09f207843a28c9109f201941bb8087099513e60438512891f263414d445d8b663a0c24740878a22021a1edc5e71f2e470a043c1e100ca01e421880870a0a13e20f0c44100f3019400781e100f20f6c083c60d0a1e1114135847d2b3a11740358107223918761829102889b16cc226445d84c211148a28a4488af34ec9e241e183c21d1403cc07906f907861ed845700ca01e40f087390c3a1f44306826b0456049c5208511001e529487f816d15da11742c592d51bd9187628785110c1a003c135822b024e1f4438e876b294a503c3ae90a5149217669d692dd0db516eeb568ed088af07840514079802601942dd83db0dca01e453588cb269101e61ed85bb065a078403286e50efa1dfc2d9800f002617643118621093a4fc422b807903a227c474b8fea8bb32da42ca83f104d516ee03281e106ee028a1edc1e107b5158610591408a9b32fc2bf8cbf19ba40e465f83e91a7221720f0c0650c1615340f084452f8e11f20f0c00f00ca07842a686430c7a1ce43a280130a221f544e483770c161a2c511826b0456049c3dc8f1514921d6c11c8f6b131a15842c5829b191e325a2c5d00b075d158647d8a4a8a9b078428780650faa2724305854d273609aa2a6c00f1e4221340f087450a1e019428887d513920ddc30584450d1609ac28e8ea101a6402c1d7833f25e223eca6080a08a6f513c0934521a20e2cc48b541e183c20df219fcfd11c4d078603281e10fa62724321863d0c1619e4124800f0696004c17d852104d608ac093833f0d36144c64185610f6614ac2e285830b7608e4511875b28b23dac29b93a90a9a42346a88031044e20643ee85e72101153630e8d35095648a4367857f2e0a1f244248ad1286114de17d876b066a51543548cd9130e12aa19fc60b0d1619ac19f452180ca07843e989c9001e1be43c286f90eba1d6c6958f6b02ca115e0698ea083c3019430581e10f461a4422b8445001e21340328513082a09ac28e934888af557c03282fb098e182c0f0869124110b9e8cf905a83c3019430581e10d3619ac52241e186fa0194305800f05ce09ac34589c9109a1474750822b024e47c402389f103e615540f042e786fa115c345800f00ca2724305826b0456049c173884d0a3a5b8c750852101a61ea4a0d867e8a4308ac09387b9109a14747908ea101a627c442082471d0a307c7d793f28a3b5cc4310959308b512ae5918b0288af003c03289c91e422134305850b08ae09ac1be822b024e1a2c0b2871b01a642443dc8ea12e621484514448d81a6011c747445786fa1a2c790884d0e36115a160c2c122da442472791fa85833a9c160917a88af09ac115812714821ee467b84f3196a147422b448b94c21492032c3810e9a0e043a2806485931354264924a80cb0b241c0834b00b61444222850f0e964abc032905f05a65b8ca0794a50f5a1adc3f1406991e21e12032c00f0ca2003c164838100b61444222850f0e964abc02d869b20be1edcbdd801700d2019446c96e31426502a164c2c906f10b461dd965c85930e04215851105a21f4402d82c9001e0d2c3c2875d091604fc900849d1736090482f87f905a5122e1c0850f0fa21444a52800f0f0a1eb42a8834b066a4eb49df82d30032417c900824485a30f6c164c37900b6125434583810a1e1c7400782fb05a21444215848b002618f432189410faa240c3dc8baf0b061d6c22b848d059212ac9f980cd1d410b2619a89ed0d520b22246c23f13e23a82168c38105f6016c24a87d50e3a003c288842b0e720b44245c1271e6e38e47ab8f3d04aa3c9c75f42d1909a016c34587b91482122cb9b973105a20a3c60f839b091a0b54255c1f323e23a82246c24525ce34f475042d1a7e64754168448b909a0d2c120905f290e153460a444d815e1c0a20dd173282248221edc00f0ca10bbe65c886519950b9e2d9939685930cd4260939885833a9c93790ee84232ccc5a541e1a7e6091a0d7ca6b03c21112050c2ef29a10116921917304b24832007c013001e16cc05086410efa1dfc0d783df05ce0f2410882c107b61c0c78482c904ee101c166804504cd0b2600982e7001e16cc05086410efa1dfc0d783c904220f6c59583df05821c0c78486750d6609243238293093a0b243a442c18c820b049ed42118026003c05085b30c82)))) (q (q (ReplayFast.packedGroup 6 0x57d40098d25085e5932035c107009a004c0d7806b0476083c14a423b809a011c08381af00d6005432880e9002a480413597c52c3d01ae0238015018201fc135806b2b5506be026823b020e004c0238295041e587406a809d09da142c0d74295808e57d408d900724a508ee083804d064e004c02380c101920ad4135806b297a597c11d8a4514d616e4076827f1236144c3d986c1096e1d5c082423b8f12109c64e82b500262614292810480d7057c03581f589da1112083c04d020e07d47f5419b85f603f40b584c7033507d6088810b002a07d44c7879d0ca2480450a8a2883eb042c0888a03064e004c02380150192244c29f807f056205ac033823b09ce1b6c50e90b119f1041e21f804d0216044450183270026011c1358107131e19b40148ebd1472142cb0d410784d6042c0888a030026011c0648913056a05ac336823704764f4c37d8995250e148c3c48104809b013400a860503ea0a547418107087627f214ac01520f907d6026843f087645cc922921d054650820e4c437022d066e93d82e72d5a16ec8f44107887e01360268117020e0314107819b009a3e84422857703e9041e02681c9090e0a540cd8107037232741358013002a03f402480d5124202749c682f10fbe0cfcacd8320867f012411c97c50f6202bc41e429584d607240cd801506fa1f4414a807f056a5c4441a875904721d747bf42958f120ac4aaf82768393066c14a81c9009a53a40dc84870e960bd4178833f0ec232744c183a2890f066c1be4295833609ac0e4837d009a51143a58295066607d60fa8a44866715dc2bd91dc852b09ac00a80ed04720a5415a807f237620f214ac26b046e260c13d8a488393066c47d83f48337013400a833503360a5410781c901925fbca5a8789015e0be214ac04d022e013419a819b0f120bec00a826b052a53a40dc80af2402587c8688f952dc6482214ac2fb002a03f403f8427026d072610781c883370cd4026819b0529072608a81c8852b11f417d80fd026d066e1bb8fa1033648742438a168337045c13582371f42087c1bb801512260ba490e966106660a5420588c3033514fe2da807e890f1fc4a7789ff0a7d0e6e31c8de8826f04dc92142c59b1638141a18b5c826f45cc82e82c52469013624385710736013400a826b026e02bc90091dc826f121c026839b04d615c41be80150ca202bc3e88137059a1ce42d04571886a121c1cd804d002a19441be871d0ed6503c288850f0eba42942ec448784d61a342b880e9066a0e6c0268015015e48042438247001a005c00c882b277e0be47c48f930745121e13580152402125c28e80af066a004c0768237281a1b3c86882f9005223e40628111177a142c24346cf803e0ba476b468d866a0e6c02680150b6a1e9430f80151d064804057826b2fb2091c006801905f21b3c7c48f928ae30e6c660804c87370134160c01512b9053e00a884b026a593c49888c3029e081465f414f826a593c4618727197e21746d14135998e330a052c01516dd0136215814f026a0ddc17d804d0222042c12480fd0b320cd421a81f1098e315c9d68513014a4d120f8c50505ce4dac75382c5244d053e02681350222042c135821b029e08dc4ef414f826a0134088810b04d6086c15a83351b521a340338912826b0df43a5804d0222042c135814f018a06c410d8249002a125c21a850f0a22171409a823703c3253c5b641358dfa23ec16081352759053e1be814f009a09ac0dc94e90e961ce400a849703c2143ca50818303e247620a7c04d06fa03242888789090501361cd833506ee09ac15e82490e2e08e4215849711d23e4c10d8435009a16e40a792fb11fe23042b885268e2f23a47c9959b092e0cd400a8435029e26b4acb8eb12af61e243eb92ad05f2007c8f2439b857a23a41be8f931f0207861a58511086a333c4f4839a829f03f40f089d5029e3e7c38b8ac500ae434c951846b254919de5fd8c00885b2f745fc8676876b125c7d443ab97a60eacc02948c87570eac1da8bcd07522f621dac3b5078236821d8c54908590aae5c882ab0762314245ac501212922be3bb8e3d24a1220651092d30f7121d645785e8909327e4ab04845993a2af2392c7950e491cfe2db873f0c4e3b3a420c8e921e60a6a41ac0130b721e020f0cb0903c1116e02b871686430c8422d4823a20e487c268921683e33ea40f84813a42e118490d439b85de32e45cb83bd192907c60f8839b18391f268db936e826b04d43e447df87d623ec3ef406b843601ac01447f98a962f0a3efd3b718a1116e8cb929d20e60b1494940a7814e116a1d5ccb7172a0eac65647c9a12a5804927439580262404a0740a5814a36a41ca91248f6b1ecc28446fd9b521ed236dd2f90db5115e3d3947c87d70fac22b43a5a2d6485c1d28ea687eb0fd437e445788ae2e323dacc112c020cfa1d8ccab07622e4a3b4cd4519320f045dc47478b4e1f7a155c2ab18a11c5e2d496488b3340dc8bc859922ed1bf65df85491acd10b62168cd68cfb2edc33e46e78ca2480492c46db9e9e1652367c651015e3a0c4e9469f8c76022a346c1f71b52350a225ce752306112c8cb467d977214f46ae46778a7a383a322c5490a5e2fd2055c549015518fe4028891283a5734a9345618afe15822a6c57f0a9a080c55a445f98fa18d4640429da48a48748f1829d08bd) (q (ReplayFast.packedGroup 6 0x4e34b7982490bf2099c1238d81009e20a424c854915a920a604480fd22d2591c82b46e7802619042d68089002a01fc21b9053009a1b9c4db83808dcf160c1ca89f88b1b03bc705406b887e16343d387d1002a20a4424808900d65ba490097d9193a57d469e824704cd16362d680152dd216343734829802a144482a45858c421e92127c24f0b0906a60d4938c85db0bb47fd47e58c5e1e14329462f8c3e411230cc47b0b9e00920acc257062e0562308c4e32725089e2d480310632095c113452d9a463e5c73595590c323e6a24dc043250d115e15897b501a6535c32843cb8b3e096c73443af802a003a15dc32100fd098e13183cb078a30ca131cb75077e2dea0e9d1fd1b0e30da032c01508760192095cf07070e20a442a83ce81e31ee42c9948903a5017e078805f06f611b490340f1871a484c02fc05f071a069c59587d1141a017c59580f10eb2115a078c38d00be0d3c59580f1155a1f449ab826306f6126c3d5875d057603249a9812b0a2a37b4a51412b80be2cac1a78263071a03c4556849b0eba0aec064822d0ac2032c05687ad00262ce43e58fdb075e071c0958a4f01b2159445087f31186241c29691508937017c59584578fa20e343c340f18dba1ba448d80f10026245c3e89357034e5eb422b859504721f9222bc7590c5d014653d845700a2184222bc05d06e2350202fc1a7071a3fec22b81d10196524c24d832f0a2a1e2437b86e512365fe41c782b504e209a402f959b26c2474224dc38d034e3fec4728457071a0e3c0d3837b08f60b4c90384d72209115e0d3838d1ff60dec009816102b61e2474684570656237406480c3134a071c0e28029122a00dc119826d11fa239424e849a916b004c4a5438d801e02241c64439869e408a1c6c38d001d0dee45a800f01920decbbe84391f2522d63c482bd0b6e13ac4634603922e58fa2e6c7b124b9069e45a81a70f110bb600987d10bee180c3c0427f887e437a0d3c8e70b9a1834176837d0df2069c2d788b504fe0ad493c88c711d9230e0818a090a990bb60d390d90b9909fe0d380130b5e17342fc86b50b2a22d4306824903622c6c67390d91d720ca4263956b023e10fc8b99245243a443418e85a50179069e2d780130b9a17e445a82b5034e1ad42ca8b1b04fe3ff417c41a78b9a22d415a82610bf23a34064860d1186069cacd824727a60064031904309260cbc82441a78b9a098445a80cb056a16bc00985f90c1a09fc6ba859527b6069c17688c71cee2cac8e6457f8afe0fa2473c2bd116b003c06488498112400a2e6c8dd0192003c3c488b509de237445a88c30876032406587891d1a1d0442485af0c1e17349d7978d045e23f495e849d11cd23f600980f3092649e415a484982b6057442448f99dde4af245ac8c30876237406587890b5e030c3a0843f2f1a57943078443085e5fe445a81cd03ce124480648ed887e528a473c8e50702279246ec2bd001e23660448166918f032c20348c380261f4c323893b0f0d230611886d3046522de02a824d073522d60f6819d132d0aee0e882bb15da0a42425d13b08da119c8994845916a07da164c2c911f91ede09591d886bb004c1ae92d8895b1ebc3db94a525a23a3223dc24920d5113e3a28eb881cb049401785c10fb622145cf88151cd612b422780e508f520f614d81bd0b7520d62a78549199520c665f80bb17bd14de29b804c90570ef41dd85ba8fbf1e9c3d687848eaf043c08347278af615dc95882f48e2f1f4c2d7877d0c7a1a2478492628dfb4ceca8e94c288bb005422e46fb801e0af236dc22b024e086ca0a46cfa81e028a360c68f2dd10b6e16d8c948d1b0774a67462b86da0fa2302c2050e160dc47e645d9a2ba21843fa885726da040a2ddcb9d17262b3cb8245a18c425e822b8d4270a3b016c08b44e780b6046a25bc4e32a9d123e03f8650890f448402d44338112508a214c25f00b5033616580cc873700c446e433f8b2a51ac3f04321802a01e2178cf3506690b0621a8078853b0e0441882f8852b1f1c461428d8c760e6a11dd0ed022603b414441cf9eee306a0d7c5112dc64e720cdd5f10a25057e07589a0820f0e04026c06b0e9a041c0af820f25c22914026806b020e012c0af820f1f4221142bb8a4282bf041c0af8167841e3e4c0e7415f820e083c0358377009a042c5018511075d041e0358377009a14440b6406b820e01ac801414f8c560a32083c37d00d6045c026801300d6041c0ad81612665041e083804d064e01ac00a819b052619440a7961b091e03a4bec940d1f263f020a7c015020e066c1498651009a0c9c035848f02be004c0b38921002a0a4c32880e9240202bc0a7419b820e0134193806b002a066cb0d94bd2b5601fc328920101d209ac7c9824727224cb20cdc107009a01ac00a82c10ca2066c0749201098e0bec12480fd04d6091c02784970a3a10d42e290a12c923a9c219419b802a19440749201015e057c009816712420c9c0a7c83d281a3e4c9c88c4d1d41041e03588e9057a0d2c0a7406b86fa004c02680470492041c0358261035e08ec14a820f037210ec217819a847716b468397b9105e57d40098015018201fc13b84292c9a34920d7c107009a0c9c0098047035e0a54107961d01aa131c04e829c835f041c0358c9d04c2013419380470182032415a9279035e597c2928bea835f) (ReplayFast.packedGroup 6 0xa9c927428380260a0a179c3dd21990bb62db84f0859b083c97542a182161e72140c21b194909f62c482f284c70c6cacc41f98dd65c420d7c37705d906960cf8f928273005409c415f802a032409cc2bd00220aca075c69b05821a52053c60906ee24ba041d25f0b7602dc53a406b809a0de2008c08901d6020c03583df0022013449f408380d603b40af811303f203ac04180110c46087431881a5059a029c324843f086a125c03f973520464524871847b20522bdc3aa8723300a31b2053c0a70c4603ac3d2808302be069403582cd01da044c0fc8139092e5cd47418f930c621c9c9c883ab12ed029e31180eb0f4a020c0af81a500d60b34076811303f23e4c1ef8139002218c424b9735240202bc4bb83ab27220ba4053829d066e52f412241a580d65ee43d780830a66057c0758139002210fc21a905f035e069403f84b2835f10fc82f8bc71ef60696a1f85110a1e0d2c0b6945d285e4e720afc0eb010601ac07683df0272004431182b1013a04447ca810f0d8202bc0af9201037207d448c81a50a66417c0d782f506a623eca2e41a585620f7c08786230d8207d412240eb80d60f7c09c80110c4603ac2b8809d090e069402696e904e1069603580eb034a3a0a0deca3726f106962b8806b027203ac04e8f9529d206945e39348834b15dc12240eb856202249a6408380d604e40088623043a1944158827b04fa03acb7e851d269a01f4041807f1b9a0b0c0d2833681d704e432886232dfa01fc0088ae700d609ec15883f501d637345bc843f08f503ae035827d0022087419b8331025e1c04a7f406b80d619440358623003a004409c882f00d603ac0de86232dfa18c4131847b05020a845bd854b1ea90a866258f552c821efc2b288a710c6453477c8b7284c711ec318858d04c60cdc09f828105420f14b828b84854331945778c4318c61efc4c94281989e2bec6348c85176230b2131c26318d230fc1de8b8a837b03ac49f882f0ae103ae03586230a7e192a035c82f0872022408b895d087220bc04481170022192409c86230c6201ac075875d05220a8473c81bd168903aea07893f20ce12ca035c439105e022408b90ed0022529409c821d06620cdcba2812f00d61d7414082eb281e25cc38c800d01d64a1c4cb951d04e239dc87347199a4a144c21f893f047e1c62035c011066e20bc04481171f2604e431184790522500cb0d806b127e11ec6744439935a20bc7df8e82839302240f44139841e0e3409c882f2716516209cc13900220724107821d2f6a32941dad4a52f71072610780892db504e60e4865101da0f7c107821d056258f413e805b0e02280c09c41c98c464f8c41791d2802302240e480110b66188c10e84390efa1dfc74182b1022e07a4512897312ea27e478483b504cd10e69a180108393004445b82b1039201fa008c5b31d06230413882b10c46045c24b8011087210d487344398c4659ac376843508712306158895d022d22f61358382916f16cc74148af80ca222e3a69054907b17d4729445380261924320800f2bc6341c06480c716d23c2406a904687c303b448d41ff840a0ef41f081fe8797082ca2388c287374d44229422584b6015c018839b044a5924bc183cb0406205c3e293f72e911f9602091a880eb09542e18055006256cc40b883f046a20643ee881d0fd2167cad78075258222dc3e2896c8ccf034c85543a7874e5372034c7d30c860054305806900f224fc34d86670c7a191c3f2406989d610d43e9860b00d120a60e8883c87630ec42dd47e580264f6c3f247b58caa1ed204cc24b1052005c04c809b0a16034c0e38a389053011c06847dfa79a124a3d6c8af251d14de29b8b648f4f2c5c5b58b430f222c1233fc789298219fa3bbc46d24791b9e6c783571ba919fe164867e8c671274a5140f18f421ea43d780f0849702b41aa88b31e6e092c3198ebf007e3d8c79284d51116206c45685630eee3cba319c24900b618ca1aac4351e95092e12586e70f4e23cc0938f2900b63afc7ab8e3918c20d542e189f68f4f0cb41bc424b8dce4b6c3d683dd0f4e0f7c221843b04621d04460824b2f1a3dfc7948f0d1e4a3cbc1c38c408dcf08c486d81268d0f517c03c46118d0e519ca0d45c59e3a0a4229bce1506be3652273c5810aee003c00a864a896b03b427344238a5e14ec64041ef80de02b408040a7811203540f780a70846045a0f7c1ef0a2212d429b88e4896b035404481172d3258d43188015092e10d425a8cd50756163685f846f24d512d621a84971ed6408a211c015015e142c6cb8435256e13ca053c6210846125c0538f6b266e356c25a93188a6f1f7c035808903e9108e04480d5022d07d6026827081ab03540f7c06b0a22022429b838081ab52940358089002a14440f7858d20a63274afa827108f6142c9008d3d03ea38ccba7820f01aa011c19b861083eb01ac0448f130846500c0fa8b6d19d11636035811102161444263808901fa09c423d84350f1e171425982fb03e112ce573901c83df01ac28880890c820e34138847b0b1a125c00886e703de12cc45e86119cf24072259c47b066e33a474484b109661842373d40319d11636035847b011209c4158838d0c9219040098c9d271a1b9c4b98fb50b1a0044a0188ef18711b9e9a88ce880d710fc288806b10921b9c15894a5281a0e341498089193a))) (q (ReplayFast.packedGroup 6 0x344c248854b1752083c7f987151a0912461ad8b1506e2183468840ef962a0d6c077823586ae33ca077c23501d217741ad80151a1e2c5438a8d050c1a125c0778d10846b08d42488d0d06b62c5467583632a222ea402f8c8b0adf0eec9024491811201341b3c74306f908d63068b1519d60d6c68994e710b622e442e88d3077e0d8c2ee80151a1e1f3468895d10c6a08d2089c9390086011c089435b99fa0d6c5ed85491b9d0d6e1ad938719710d6e1ad8dc3169a00546e88dcf040e276a1adcb4d1b9e081c00a8dd11fbe1e646bc817906ce125c6e5835b29bd03be07780151a1e1f1424897b1081217ec6844215af72185416740e5840e05ec38587c52a625d0c9ef889f1136015c469887f02f61c2c10397430ade1f14a7b95a9042a4f7c35285e1005e03949d144bb9cd6015cac54453847212ea10cc0e300620862003c00708a506f600381bc80d7001c035470d800e1c3241ec00710792506003915881e3001c078493b800e559a49cc00728dd07d600381f48eaf001c3ab4717800e1c5a1aec00706b90136003804c867f001c19f429d800e0a7211dc0070475041e00381069103001c440473f800e1cfa496c0071b750e76003839c9247001ca86491d800e28ba0f5c00703d524660038ecc8d6f001c35b4551800e1542153c007054d245600393b09227001c55e4911800e44fa484c00720e90bb600382ec85ef001c17b4625800e1892483c0071b510b3600382cc8c4f001c3134905800e4252481c007247d2406003949a8a57001c29548ff800e4caa47ec00726e51bfe00386fe91e7001c8ec48ef800e46ca476c0072235239e0038cf68cdb001c3364037800e00da2f5c0070bd5164e0038592918f001c52448c1800e290245bc007147522ce0038a388513001c1444875800e28b2422c00714551cde00387369077001c5134825800e2892406c00714411fae00389148fc3001c50d47b9800e240a3dbc007141d1e760038a0a8f1b001c3dc41f7800e07da3c5c0071089128e23d84a3046600544f8878b109a09123c5c7d3240a183c9b4809d2f6a20bc16596b90eba29e2307c47b2639128e2518011240a4da498e44a38ca2481498e93692f6a3a0c3ae85b30d9d0ede00381c520d2071c01b4133826609c2112c3b71b5e0ea46e441338e82001cbb386af0d620da42d787eb1f16413c112809d0c16128c1338ec3008e2694b448133260e1f5c3dc44a3800e1f84aef8fbd03c607b48368ec2844b183c11287412aee128a307c5af211e183c3a083691f165d9c2518fbd1efd183e2d7878b01961d041b4904f1d86183c0ad89a51af51e2e3a084a38b5e0da48278ec30c1e52f4b95823280c3018478284a31bfa152c6fc42258e825d9c1b485891f7a1f820e4d0ef2216444481381c9044912eeb9684ba8ec3001c96845d98412197407085d908911d1e48b940c8e7741840c4911281f7001c7ed80fb28dd1c9e0038a368a7f14fc02d412d800e04b238cc00704c201949a046fbaa965454503469986e2598a30ac089260d0e4e0cb834790ba2164423885107260d1a2fbc00f2849170e00390a68b4b1ba436e83e08ad31b9437b859484a703b4009825288cb003c15a43c58dda0de2086c007002614fc084810d13ba1c021d1c0150c16003ca9443878fa652421acc0eb04d106ce00781b286ab088482f4279801e1a5a110c24900b5000e4298855104a206c11182210ad2000c13c4305870e0c142d287790c2a0f3c4298855104a206c13c800304510a4600385ad0e761cbc2fb8a4112ea4bb2099c0130b2a0a443b0813286731bcc86342fd86220bf418990f0854b2cb41e28ad284a709ec97b82cf046e1eaca38880d074508d611a877a84974ba44f085ba8423490c2e0923483d307a434c8b3506b22d320f4c94316bd049e085812722e507262d2859f2499049e085924502160a8c90e40938cd6439203bc32300ed01d641d821116ad002609c86fa800f0d5409381c900123ca412980071e6e00e405681c9024e002479482531d7e0a94ad988190fba3d2c22080091e523cdc0e4859d024e38e43c580551cba01d2004cf3700123d2c04981e905822552049c089001201e404941c98012092c79b89550392003a125cf231eae092c38c8e6c84973cdc2328f431ee63d2a049c9551e6d00260568718800f024c12580091d7e001c18c8e90800f049c2e18f371166002475f8093007e235412588171d2239cc41f8339000d1c9602a80330b3a170c43a400980121c6612580928e1b16cc48585928e0f13f47c843038606551a360c6bf0e0d1a7e391825d1a45098e0c482628c932b4c5ba807314dd18ae544807326390f8e1f192a08c131d1c16f46038c1e01fc900458da712227c46987c72a8a1c34bcb94f48ac32c84586827515f915569028ae722d6355c18b8ce7220d08d63c68724800f3cb4003823480ef00ec71b955500ee2072096c12d2a091536067968d01a504b609687b71f0d02960528015160d14fe12593148503083c14044b5896a4f820d7c6ed035d06a600981a88a3b087430144f1840a18aa22bc01108ad1236125848c879b0f3434f44b38a823612243c24b14a5053e0a794288873043c88c43f58ac21532031c06315d10f7e2aa8011802a00421eec0131259005e00b90d087574d1c6d1431b8492419a090c3df02410bd6a5c8bf2854f) (q (ReplayFast.packedGroup 6 0x1cd490088d1120509662208e4a844b1a2c34882a683bf4c8cac441d983b238c412e8ee883b3096412b8e5a83173d940ec818b1e9a3c3c7608f3103be043c71d803111b6205c43884511e8a0b3c78941df801e062e7a681df1e26125c0c541df8316077c32881b31e72062c1128f6503be19442ae85590aae125c06a8df31bde50ac26d961d1d3508960ef8651031606cc7f784611f8506ce06a945e8317077c32880d3031650ac0d991a90fca4d3c79c8079008e38ec7ac96e31cf208920efc015001e3d3400a81d901a63cc424a81de844b30bc76041df8aba15642ab8f13199237cca158eb1044907667b281df1e9a0044158809d1e0610e434783df1e7238ec7608f59008e3a6c26d81d883bf5ed4158801108ae19441cb86ce83b30c8c617418b8f3615640ec81df0f26155c66b8ac30316383a16bc55d0ab6103a167c497001d0b163288901287d0ab608e96b705190a165d18c9b0c7635aa012c34b0492016c1078a010c32009421f84b4824f016c107812685031bb411bc9ef148d08d64938726842b19ec25e41d59b6e350469983ad1ab1067e29284810915046650c87bd26010436104970681df2c54077823519f903be67e97051a19021e1ad8015010e043458a836d1a1e254443088a30f9a08142b28d0c810f043407780870232067c50a801101da016cb1e970b002a04e40638381208e1bdc18d419f81de021c02d835b021a03b4b1e819f03aa04341ad80ef01da021c02d963d19a6067a0eac16d17da354c0a383bd220d067e5ad8b2513122b72099cb5b2ede2fb208cc0ef01da021c02d963d11e904360778087184e31bc076805b2c7a15245bf40ef810e0d6c077810d15e631bc08c8c7302660eec1e083a9186a2dfc629875d292a00447db89ff18e104ce6378af3040a505a08cc54718dd0436077835b010e04640868133033e343470183c3042a2d6c1b6895110b620b47018637078603b4044849729be19d420b841903aa2fb49b880ad048a0ab413982d683ab06c447a419f826603bc1ad819f035f0f0cb5b419f99a62d82099c0ef023218e41ad8119021a04cc36f8bc510be22fc0d7915d0d02067c32b85dd092e02245f5875b0b862c7a0d7c35b01de0464044820f0c721b7c804819f821a1f345e2915d10c2197445185651bdd04ce1ad80870232043400a81d5075623dc6984127822e005432881270235046600a835b16ba0db4b828dfe821b08341028b5a81df0d6c0438c17002a33343e68b0309e2218445194571995021e1ad829901de043408c8015011204cc0cf822b010e08dc33a8fa905020ddc0748f19035d0a060cf8089026609843a2823c846f08e41248015281a004411b83770e661b6c14092231c3a514211bc26107b6092407e837d05f607c42159208810f04cc0cf82390456022407680150b6e021c3a389170b2a09cc39f8287211e3db40af82c4810f16dc099819f0472005435a8087281a1cfc422837d0fae0cb4b4940878d6a1ac42c48133033e08ac00a87a30cea3ea411b837707920a04043839f23f2528465782db194508de1be88a5035f5284255419f8266022407697b90f5609ac2d787431d72067c21b8117193a0e84a26419f84d616bc3a180ed059e0044bdc819f289a20843d587a3035e522c3378368835f1e1c1b4834105f60e920cfc8031d4104ce044813304e210ec8b48249240e3a9c2b78ef482670224099819f2db504ce1a581e9050a1b8437886ed02661d1a0cfc20f010a07a414286ed0a95046614c835b01de04340448119033e01340d7920c833f067c08c8236850b0d0c59a834d164908de00a84972c6a06bc17788651bfe085616e8dee835f5adc042419f81da083c0cf80891eda0314a268237059a253c45981cc833f083c07681a1033e08dc62f8253034b044c5b6419f81da0b3c14297b90f56068410783a1120e1c040269306823303b40d283b506820a0408c8c5f033e085403e804c82330d04076944d02310696076822b047208dc0d281af25ba067c05f8118833f41a41298337033e01320d7c22b0472069411b80ed18be06840d7825305030a041dd83c31ab10a0666883bf1929094e107906913460cd44838028835f083c076828129ae3db44838700834b0d040d283c1077a325450a80110f1106961a0815f0eba00545f78add0b762f0c3e6820507760d5c5da83e9142a21740088287108e2f3ca7e8bf082bf51241e08516821b03bc14c81af034a094c076815f132204e429980c1018e0e4c823810d04c207d21c9c6f70dca246a0d2c25301da06944c883932f720b3c4b187ab0ce600445e7837d04290e4e1c9842906fa0f4e3a2806a872704e449f808905260924138860d2aee01443a441a581da083c4b480c9034a24721a1c36306ae349a0d7c089068618341a181af01de07d42d283d304e10d0e0d7837d035e0144902421581da08520d7c0ef06b60054129815f092228542998273002208ac0d782c5ac6a07a41629669068621945ad434386862f0c2a48d88868705e41a18db507262fc22a5c54b06ae1fe4373454ba7762d82042c08516b512460af88f481df03bc6458d0d0a9214bc5d485871a1503be0778d0d2d6e0d6a077c35b0786344c1e08ba9092203bc1ad83bb075233ac67d83771ff61d7400894e28923343458a835b13fe3442077cd0d0bba0054687835b01de) (ReplayFast.packedGroup 6 0x398c46388fb0b861d6c0158377149502be3c4809700f216d4025837b0056025c3b595ab13a2131c034816502ba41bc05785851d061094a4a95ad248e45cc91d91ff2482158c4448f788057066c089802b02120d8408481131b5a183a089c1090226025c0de81f3091a4b520d0c1c5034221020dec113021200ac04b81bd008e071c04c8938837b066c015834f26a9066e0158378827b1b4c2eb8245205a475a089c113021200ac04b836103a202b40e98c93150e303464c8afd268e01cc43087f50201044e015834f03a200ac3c481d30226517cb718b25186a35046698d52822727bca52851503a2016c084802b0f121dac0d88113070645a490a9105240a177c9b4920f2f6a20bc26f875d14460b540de84a2822727bca528109012e402c3c487d103be43fc46087a512210426015837900bd00ae084805f022604240158013027a05940f687d30e26173487f85130c7a190c99387b3294a4b640cd869a83db0424089809703da08dc05141ed8212016c089802b1ff6399447481a59dda4c7209ec109066d044e084805b02261f4c21d83310466173c7f88689101a418a089c02b022610ec51e4113812e16b415380a282131e241c688af0f120e3404b82c100b60d2c0158e5722e64174921825b263900ae04b802b0092011c19b80790f1100ae08983350212025c3c4813d00560f7c05786a8827b191c3e9900b05e1047e8b9910d2196491a089c109012e059434387888213025c19b815b0f120cc49df940f0f0a1f4c0514097841e025c46c80c9018a042c08497ef022626ac5b697f90346047c19b86e50dda1be48d1979f033a021c15f8289128207a4bce8db10a5e36ca08fc10902262db40d188d9041e5fbc04b810b018a043c08f804d0dee1be420391a3027a06762e8910e827b092417d80fd087e1e3c1ed81f0823f042410797ef02260e043e886ed05e1044e46c81090026083cbf78ebd01d20bec04b810b017e043c064801501fa07140b283b711e619b41ae8113065a01343ab878911161f44a2f927b06aa1adc16481f0822723640848097038a23cc107810b06ba0594289843f05010426084811f09de042408f86eb06fa025c4d5893f0212047c3758353002a1bd404b88d9021e032418d810b041e1b8c17b811317ae05a208fc7890227042446c80d5012e236408486eb086a032400a85a106fa2cac9ca4109812e236408580bf019202b4107801502265e04084945f015e0bdc09e89010b421134399942b023d04260848788827b005447d96e3192a021c6aa8d41058e34ca084c8d9018a5e7c064820f2f02025c085811302121f4436e813d034606744d384c31096271c2e892dc827b025c46c810b041e069208fc49708b224fc1a7939482130314bcf948906fa2cacab491cc812f15c404b8109023706cc3c44109812e0314094409784b202fc9158097247639fca424097817e096408d80c5002624840f682d7292a042416d91e3042e417491580ed03e606c430d8097023e04ec8ff9173221a0b8490e411fa21a00cc1f6811f248204f426891730b56430c9eb886705f61f64808805523890b6e098948285af046c07681ed018a032400989212ab6535c0978b6c8237083c044811a84b3083c21941df8026077c12c86dd0efa1c3212cc3af03be16cc3ea87311182194a0efc259002a0ebc0ef89f10d1e1f5403c8fa5088224fc477823284b310d40efcaa903bd089604c858a83bf077c00a96ff00f217b20efc6890e4e004c2f785ad075e18ba0ecc5af108a16520c5c4e10e0d044600a848e800b3d34002842b1e7d024602381312866410c0684005800a3d4c0488f391e9a10fc7ac81110316138435985dd0b3a1704ac487db11620b6c0ef87030e3a1d142f481d91d9656bc72141df85f6562443b881f031608940ef8e31065a213c721422585f656243ed886710ee207c57c80e3044a135c749422585f6562443b881f01c6062c2708f4d068204c423684611dd63b6c78982250685077e71684d703bd0446088818b0b5e16cc236900e8223062c2d9857909c21acc7a683412b121f6c433846d1dd6430c2308ff5013e4d4c95e851f0902135c3c58eb30222071ca19412989d65e7a002c0050123062c21a84eb05dd0016002809102523a92048c0912e9a221c439800504b1024600284c702521334048425984b23f0a094c0051f860da4094888710e6096616b825886d3062c96d8f7085df062c1a085b728be4f0480084671fdd02461a0818b01223a92002c4c9000a219c3ed82ee800b15642ad83690952129c002856b08010da6443887305df56241b482d705de10fc72a43698882110c7ff435b801e16821a1c2cf0b410d061a0846f1cdd0d061ad83431cde0d040e88ea50aba155c1cb836917cd0e5e24b855706d229cc05c85bb059e11cc7e7436983763e9a1adc43506870d047e1818b2a9a395427585b71d5e10ec2138ee11ffe3f742cf958900ae21dc72e881f1f32038c3a28eb908950d0679c88cf03150bbeac482d71cb504a63568129095d077e0ef8f0a83173d3421a818a85b711047a6418b9e7211b47af818b1cde0bbc23782da85df3d9421a843b087a109c7ff8e551fba562443b881f2e8a3abcba98ee085b73f0c7b2855d0ab6155c21f842b08823f2c7dd8e4b0b36425c7c682c1009a125c635825b1da50ac634588d0854f))))) (q (q (q (ReplayFast.packedGroup 6 0x1b743868760825700ac09081d1000602bc27785b300d2004c0958353045e11ec9aa94d702d10486001805b005601a405780130242058409583531e22128a0b0c0af005616cc3be81df11a2164a090c00306f201a604b80130056000c376812102561be4034945f00b602bc34388e5094504ae3be877f0e2e248a090c003015e048401586ed012e04ac4728bd68257016c776806d80da415a090c0032da200aa054d0ef22260a8c883406d8c5624c2034c02b0df21bdc37686e5000602bc009805b00d21dfc3be81d12fb60caca6b851311ca4d5403689270c1d01b60e8816125aa4b643c6852b027a140c311862100d901a6001802b0dda0bec057876b036223a477681d12fb60caca6b88e92152484c90291f70256476c626846b2415000e01580a904b2000c03481c7008e13bc49c40698006091405482370056066c057801300d204844868d6918b904863be877f03be0a440404069800602a410b9495046e00ac0cd80af012e01a435a86e32eda0482034c5b304be077c034870284bf16cc34386eb18ba042413e864e800702a410b802b033602bc04b86f928be000c03c86e50d520cba001c0a9005608dc05786ed05f6085ca4a81b119ce000a12cc0a9015e025c12c4245815202bc04b824504b307cc2468514848b02a410b802b033616cc057801327e64bdc12c8917124a071c02386e5127102a696a824501521ebc97b80970056066c0e880a9048a52546738237015e06c412f82fb0dda000e19682490ed6329cbce91db240a45a400183ce84bf1ebc3be877f04be13bc0898fdb081a09a212fc7af0efe1ccc1768078815300ac0cd92d9012e097c35986dd0dc6144c28480a9084e01e212fc02b03361df43bf878d118207442d980130b2a249c2e9823104d10916015824503a108de015823703a20a6c122d2db0336188c01585b30efa1dfc057801329ae263414782450f1a245c49286e515d9091631185b30f5e1abc229830e846f00ac0cd85b3015e025c0098217046e011c8d489f12016123406881f30306091428387af0f66124c31e849d139d09163be877f12021e34034893515d908de10b802b033616cc05780970a2a08dc46885a11bda273a11bc237042e00ac0cd877d0efe02bc04b801303be182c4f88245081a24d41ac4237842e00ac0cd80af046e14549f98258846f085c11b819a84b316cc28a88d125ed08de9f88f132856525401585b3015e025c0098ce71de208dc122893d07b909161be8b2b229508de37686eb0b15085e015819b0b661df43bf80af002620bcbda86230792535c35a830f067e08e446f82688337066c3ff80d98056036437c86eb06fa24fa002c005117507c600283d883db001440841d7800a203a0dec0051155067600288a88337066c01580d90dd61be404b83f5015e1b0c486819d075621844519457026a24c430295c2833b24341fa86c3197e330c7eb8cba83373a341c340d99d1a0e1c06c41218212325a06cc12100560364ab2412192ce24fc07b40d980561bb405780d90336048437b81b1194e06f40eb8eb9065a14540ce944d2ab607b40f88cb92e0a332a0f6c1ed246107c623681e989ae444a0cec02b03ae0cb428a86ed01b202bc65381bd02423a3436180970456098412f819d095607a4626955b299243a20f4d2f72b36135c0e4419d83ae08ac015832d0dda1bdc75c80d9015e329c0de819b024206c40f4923103da3134a158e2b033a12aa0f6d1df0bce47ec182916c83d302bc04b900a83af00ac37680d9015e329c0de819b02421b9404b8ca703ae058481841d7865e402c17c41bd8336048401586f70dca535ca4a82e90652027484282710bf2319c8e640d98336048401586f70dda1b940578097037a0364a6b949505d20cac5eb81e9033a38aca158c670fca17e413840d9837a00ac376809707ea02bc06c81d7240a5adc24c41d78d860ea40eb970503da35cc5a341ed93fe2cba0ebcdbd1f9235c206cc1bd0ffe048401586ed015e025c0f6822b17ae02b424c81d714b60a7c3e583cb01b2513497941ed8dda02b452e8bd70932075c14f87cb079603846bb842b17361fbc6789545162506f63ff802b0dee1bb47468097015e3ae419694d7294214546268dec8337048401586f7211d0576906910d0422417491a95571fce0cea090c02b0dee1bb405781d111d20cb40b08ca7080e4f22089c7b71211042629083f90c3a43ba057c02b071a017c05782b51cee3a343ad88ed06fa0cb4194851527a60e4c1c040f7a48a11b491540af80be00ac057832d06fa017c3a2802a815f017c1c688dd01860ad405787d101ee522c01586270dba1ba428e8f7f0a2a0b5207bc02b0026017c31389750dd21f441c683f12916519c09083c4815f0e3415a88dd0186017c0d3837b0056025c07b810902260ca4a6b8381085218cc05780f9072502be528847d0b8a02bc249411386fa017a084c05f071a069c499837c81ef069c02f80f70882121207bc37b071a528a057c0f70c6500ae3c48113015e00ac04b8108822702bc015860b294a1f4cadd943c821327bc051860d287d02be08480af03a104260898109012e028c3c44113822600ac03480970d0d044e3e9802b002617342f9878282131f44084873911820e3404b81130c9e16d403c4113821202bc0ef81d082131ec401583772abe00ac1bb80af0fa2) (q (ReplayFast.packedGroup 6 0x59d4120cea7245508ee7cd92348447109c91a42158efa08ea0eacc3d0669066e2e18512833302dc05c85ba82bb06242b0412982da388c882410f82da043a010ce6729f6008208dd179061a480a087c72d121a4412067ced9107100f601f85b0807700f401d932481431f44464409b825e0c9ca3b4017887a005a03ecd7d26a6016c08780a100fa256200bc017087609c401380cf2eb6000c21384350826005c21d8e65098a029c26f84ed0a4e1eac314809a819f10d40138013002e012421d842702ba066408d84df2c7615ec067912d2836563a067ce65042a4ea4067411b802e10ec7328523004e012409480a70006046a0ccc0171d15057600b843b04e210d40248129002e10ec7d296f28237004c02480d32b1e003c9e58789014d033e27a815c813723e4bad4027886a005c02481290876109c07e920d026e50d48b94017802e0124094811b086a026c0138017084e327405084df0905028629385250f56027cbaf8a608137009c0248129002e013421d80bf034610d4afa893b091640d426f84c4804f10d400b843b009204a4026811b206a029a00fc43b2069005e0138013087601241358281002e033c0688003001e007c276809b06ee145421a82430fae028408fc1a304d1028615a8049025239dc1cc8fa9033623f42eb871a8137557c00fc049002e034400780cf050210ec0138129211e10d42bb857b003e026c28982b500061ce43a584cb023e23ec00c86fd0446220204dc26b038a071c49c82b50596244a00fd7190a25005e1408027009204a404e824103ca11940698003091a005c289837703a9005e04f809b09be149427684c7003e10ec013826b0492012409480d30362000c0e980a1066a10d492081990b323c8442680168333074c144917b206645ac0cc90ee8513572488642818512027427a843b084e142c21a945f05010a26024843b084e10d4068829309ea257a140c02112bd090688a8874814f108c0538c7a804f157c84785770482000c1448435009204a421d83810a1e009c0e281c703ee0a040ad83788503243c1404027a8be423c2bd85770482000c08f8019004e131208fc1b10f5a4bc408f428984820a2427697f88513090421d908f0aee4b9c001828186aa131213ec4b31c0509a621a842709be100caec9311091506f644a81bc82bf193c24e86212599014e0af805284bf000c32842418092034c067800f2d1905860b0865084771dfc3c6413daab608ea040c2490c0e12949e8824106a900e601c8033007e4062014c029048604f203ad2510e464932014c25f00ea23c41a5813d00521e8c335808080530d2c00a826914b6329c05c825f00ea23c409e8013287a1eec24c827d216627c4ba7900b005201041384075892a09a400a8a5b00ea038400184990502329c05c83ca85031f3c8c7427d80ea0384001852f0a8e3f9429b945328362acc59f83c307520dc46e04269800609a413e85890af6194c00a800f04d109f612f801306963224add813c84d30d2c12f95bd027b0d2c12f801311ca04f434b8b4100da0af44748360827b005400788e50faa097c009834b04d20d3c497827d1182187c31194e3027909f6472825f00260d2c1a7892f0faa000c799827d2e7e0ce42a882c9188d09f612f88e506960d3c8ab88e704d3016c1a588e504be08cc1a7843522ad097e305860711c9096e8c38afb06e231a212cceb71ea909163f78b0f2b0501ee00a800f0c0e01ea121c0150bed08de0ee8a9e844b4bd491842178022503203bc59b04b601da0e8c52702e24d743af4159a41a4174886922b02b2490206cc04d04cd029e2a38c7880db00540ef806d1a2e12542888217086a110430580d3002654cc54d80d92c46029caf39605044a1d14b7194e303a1088e4c182b4842f085c03681df2a66182c15a84411305085e220806d0c16077c68b801513e2563ca998e8d0026029c332801904d609c415a90430e8a4f8c3b2933b086a13cc0eac1d30995060e1d980a10db214bc2a383b8825b4d94530406d83be181c03687d500261294a9486950cca19a4b11812d0e9e304c377843508f64734bf28b70825b0de4036c60700da077c898406d8a2210d40ea81832f82077c19687890e9a01ec149805b06960bec1118015025a07143ea8013015a125428782d300da085c701848b0965088e0ef85a3025a1f5438e80130cf212542878217048642348408f3b0445085e35b9623153101b607782171b9e2abc3e0806c842f5c143e18abf0afa2d6a0eac18303be1d3403d87d500261a543328745086a16e44ad8a7f05d60cd20cdc2b511020cd20c1c74d002a402c06989f100b6077c3ea84950e8a1ce421a850f0a22060c24684a527a21a5454d82412c46506c25f819a83a307544e3419b83be5f5c3ea80130f020ddc9d6819b12561a520cdc34b03364f3c82f93a48337004c4858f9c82d31e343af862482c3000c069412b80625a92090d241221a33bc7e996ea81e31f1c03983730d1a53aa057c74511bd025e5718ad906ca2b4a036c0df079501a615f8299122d000e015800300d24f6402d80f1015e025c090835317ae01b2090c0f10fa2522c001805b005601a49ec87411cca02bc0908c0d135230c2090c003005601a49ec80f10fa24d5c37580af19621552078c06900060de4015812103a216cc3be8069015e004c27780f10256) (ReplayFast.packedGroup 6 0x48aa002c231248e490c8b9859f008a40d400f81310042131c82e8f49096e422c0b582fb243a47fc00180e30d4e206c456803309fa016436a87750ee21db407188190fba27dc2b385bd0b7e001202cc4c70e3a1b2c63b4033808a4174921917301c620643ee881d0fd2205c3ed859f0062084c81a801f093e3d2491a8211026e0fbc6918e6b1f2e2054296871f0e421984309861700090086010910d00660154921801f026201148b9903500b24834032924709ca143c47240658b3e007c022905d044e1c8c40d8819115a1f74181869f23fe179491a40598042443401980550096007c27181310462491c0b5921d000631cc3ba93c724890156022920900aa08c4648403380660084886843b241a48ac00f84e3008a45cc94082331d8a491a019c04520ba0084886843b245600cc00f899b248e45cc861886f103e016490e8c9124ce236c75385732166478c06b8293105e00440664059808a41749158033248a0f5c90e4021808a417402c8189241a00843a69173087648aca558ea701ae01fc8b987ff0ae500d62e7821b09c21accbb391630b5e5dcc831826e8043011482e8059030e061400f849f1e92490c8b9802100ca1ff491a821100fa026c071813713ee205c3ed95591cd6545c0708893112e1fcc0eb80350205026e00f84df027e0884a08407d808a1112032c13f00ca47fc02291730616109c9044065803e13f4022813b0982062c26f841a80b300843fe9173027e0164a08824d02a50166022813f00b216dc2d783492411016600f84e100421ff4022905d005e04840aa812323fe113c9408af2804321ac40d801f008a41748b98021248e138402c85b70242038c0674059a18648aa010d17310d6206c022905d005e38dc81a843b05be48aa00fc0450042007c92384ef09d648ac263924122e616ac02c903500f90166010801f248e13bc275804522e60564032910c803f0084022805922e6026c276910d003e38da04dc0590042011436184c701363244904409b8d863244022905d22e6089c906874d2456209c236824901ae491403fc32126f1016640d88ad248245ccbb0921c80434904022905d00b2491c3529173006216a4010910d2822049426988cd004244348b98059248e011471b811920690086022905d22e60164010924300fe3244071407f8042490c02c92472482011482e881d10da01fc754922a80ff01fc92080590042011481a905d22e600c4923809b13861f8c71a87732b56491203fc0590042490c92391730b52011482e920d0052089c91588190fba1a7c1114021808a45cc02c9247248210ec91584cf00fe270c01080d71d4d0086022924100b2491c21d807f045e1a74130922b099e270c10f804722e607042b9876b05261c640108127091908be91584cf048645ca10fc43b245601148b98117166e01e4121407fa4820164923843b2456133c11d85cf04c6087c21d8b372f2a16b431085950d721af43ce934f1a9201fc3b5822e84c710ec9159173248e0114023908b048748349408ec48477491c21d922b099e45cc02280d70476011c8458ec5241908ee02280d7087648ac8b997951dea0a4c5e3829680a7014ca24422fa482491c352804520ba48ac01984cf243a483418a8608823310ec08c4059847601649208281221a08bc21d84c9245508be022905d22e600c4940920d248600a4915804b0b6e109c91a8243045e47fc17f88d52a02098c10c4281808a41748b9803104764a04906813f0312056421d92430b2220743f48f9b044508ee02c9241046213348864059808a016411d8231221a40d421d806484770164022928080b3016411d910c84c70d7c7f44243808a4174018871d2a020bec17f94a723fd08ee4678233846248ac02a94750e8208c490682fb00a10166a558058844316dc090c13f22e639c4185920d089e47fa02cd241024a011482e802f00b248340c481550ff61f9c09092431c923e6c111922a82430114217823b20b90166920947524560164067c43b24850166a3a922b22e61d142db8eb923fe1ab4022905d01c6167c40b95c9110a04849e0851b24750116022822122e610f4915805906923a9a03ed173221a0d2412695c880b310f4022967480ab00a49154045811210f49158443008a491c1188028808b110c21e922b00b609248b98029008a01e43ff9438808b010c218923508860844921843d24560fb402d824922e600a41f98429211601e43ed883f238a47fc92280590b8e1a9c23180ce805301141fe82430086483402a807d000600a407b865107be0324232407d80aa01141fe824300b63a7c021849b08624d2403e862101ed01561fe940a808b0ff4a058055008a0ff4121924322e608cc3648444846741742d583fd241a471411988e315f2131c131800301ee1354496924684c7011cb0d933080ab417402a8057238a1b2491a4243808a48348868e71048509360df921c837711c403c9244824342cc0dd921c80cb110c08c87410b5e48ac92084d1027e45cca558ea70492035c9d780650241046609f924722e60c8c08c85ad0243048490e4119a48e4904221905d2456169c140826322e60c8c1a586a509a204942ee8ea703824d6c59d8249049a01cc06b82e5275e046400a845d1549098e915924109a2049482e826324190a0638e874d13ae4832134c13f2cea4822121d173027e))) (q (ReplayFast.packedGroup 6 0x18c033854f19d231bc3ad8083150207f457a808b2d0a456c0db88991d2a5dac03b8c2905b2037c0f88c4881172bd46318083150202dc0fe897d12f2022c63e95372832076c06d80dd10c2216c405882d0386051c0a2814118761f6437c8817011a306406993ff1c6e42e2046c00f0f11022e3ad86670c8e47ca041caf503f6005463e8c6301063064b429419017618e416e885d10c2216c6358891108e202c43e882d011609cc0468195035a070c62a813f028e09d461d8c290df24954115809500ee01c474484f3088e0ff423a40958a1a31d412c95191891023600a8c7d283221744488af50eb605c4038889900ed020e57a81fb0eb6020c44c8011002a31f463187cd15ea01dc3aa8095011a02241678c9c812b318c0b8938d00e2456c989408398c62bd40fd80a100ee1d54041808d02e2500c03892fb112e4e34431915b01ad0236635801518fa318c3e68af5035a06ac8ad83e510ba2184448885700e23a2422392fb2c6651fca068c2881070224050875500ee318c57a80150eb6125c1d5885d112201c464e852680e3127c258951718e9019e5c280638a922e0c2a093a10eb62b34031820723e62e1ca9888a710c607e403b963716f5018e03180150fa6190c323808301a6001434782b10a2203ac5bb90a880c72b34031937501fa2e1c4a289490a222dec03b837101c9018e5c387cb0c622b341038a69001e020c2dd8d6507162df45b9867501f2142c5c0817b278608043cc889d11425d0c43d87f3117e1024080868129be124c0388e6b02be111c3ed8597011a11d201bc3f5151204d41e380df11861fcc450885f2b823ee465f402980c6025401485130e9a0492014c09500c6144c0938037002e030c01b8745002602fc29f804d038a049c3c4874d012a071c023813f069600a40fb825302e6019c3d6835515f632141fb8c688187042c07b4037824e1d143c48047012a422c01b837702de030c21589c30245030e0e28095024e1d143a6878901a2030c01b804706ee12dc0e3893901e605bc00b85b90e721d2c845801301f656fc9e6839d0a7218941418183138d03eea5b849d01ed03ce00b8429088a067c16487ad04f900de0e281c70fc21d143a6812701a2005c2dc80c30f121d2c02380952116018c00980f3076e00dc25b8939023259642458eab01f6066c964937c8233004c20b8489279a03e41418121023103ce0318095038a071c3f087450e9a049c06880170b72030c39c874b008e422c0098445093a04ac0ad89a501e604dc35b847f153104de9e687df0a7205a2095c0d1012a1d340e281c70fc2005c222849d0186049c3a28789008e12dc49c819f0902204c16484cb09662fca08cd1b102321312068c063008e034488a848c824f02540228686812b0594aaf40638a1608c400981c500c6025405f853f107641a4035412583be01b434b406380c61a1c1188047002e0344246809f0a0219fa031c0c9038e0714009899f03ee005c02380790a1e142c84582b5024a018c1be838102b60e8c079849d0009049600180c9038e0714009899f03ee030c023813101221fac1fd92790eca0e0430889710fae22da031c50f0192071c0e28013133e07dc06180471dba5a542848063085e0edc45e412382b6132a090ca9929810466184853082070954392409583ca0252047c577011d0116064804481431bac050403f807e04aa06bc2050d31033e3e684f0819b180441e40bd856620a204dc36303fd02560f9835c811f160c705407f85f62a2a03ec1a30cd210842588e810a4a1ea43cf84552ec6058c20f875f0d26109c89e407798fe01dc2a48b8880ef000c2a38c8680cb032c29a89a5038e24e202cc4350009009e013811680ab1104002404b862e0c448834045802a097a01ccae306c62f8a01ace6b245d00ce2f88ec8805f600c161402d80720b8c81d802d213d00a60b6820f127100860bd83f6803f441c88f8317060245fa002c035000a011482e801f241a09c4738860b085e10ec01080572469007e01a80050492007c9159675069251d200fc02f248e007c2708035221a16dc227812123fe487409181bf087645cc88680050492490c2cf8427005202f2017c04b000a092401a910d22e638dc40c87dd102e1f6c2d4832309b2011482e802f003e127c7a48055246a10ec921803300ee5404aac8e6b1f2e1a8c35087212a2e19740de4055884e012e01a910d22e60c8c26c80050492090201ac005003e011401a827104621b0492391ff13861a9c01984272456135402a4035808a4174217923500ae0014306843b0c16007c01082fb13323242010d22b22e616ac0028249008a4174753932f01ee4d2426a80fd06b6491a002c01f008a0084002842f087648ac02c84d5248e1d0411895a7133200d48b9928109ea0bec02591c480b3001421d96750041012e91a8375245500160108005009601148b9910d098e007c27e84c123fe0c2c2138268809700140108029a21a0d2492191730b3e084c022903520ba48d402b83ef005e007c24f8f4901c604dc10c8817103a20641018143030a1f6c3f487dd0fb214b406d8095011e07b2002d2430042007c24f804520ba04fc0989173206a00c42cf8005241a00a49158427246a012c92384dd09ca223427a850f113e247caca95c12bdd012e18c87232a0100160228005008e012c85981170376) (q (ReplayFast.packedGroup 6 0x1cc637860d04d5004616c8d531b9e1f341ea94d71c0600440508df91d2a025493b40a18ea6067432e8def24aa52a404ac273199621a431b830d0551008e0118cca80f301e45f785491bfd01e603c8dfe811f05b4594910480ff006c15c40798a8e000c703401b80b2006a035c2ab0eba0faa029c4950009014602692bd1395003e003800e809b1ddc11240279b9e2d6c1b88e0080473bf442f88bf10b620b4430887d0fea0f0405a979b0f9a18e429e974b28a64ffc9fe86810cb2036c61780e310f211d200ec43f0009006e003807880232fcc6a940078036004400395e2803700cc008800708f5004600e801b0112004403581071c42006c07485c2803b000c00dccc101120aec21a80268023001c04480110036004c00e82bb086a09dc48c8022803b559400d877d002a12b447689010b66193c00186f90a2613fcbac8bea8037005432880150576006c27595428037006c00984e711fd006e00a9436800f006c2d68089002a004c00e8007009a1cdc04780cd0876180a003c43b0036044400e801b065a0ca417d80130112004400a80fd0efe000c3be81eb0df21b949db882504c225cc00380bd22d641648df945f2d760e941ff9216800f001c029401d80360d9c00d8089002a013448a801b011201342d6801d0bea0e5200ec3830037025400d801d109201fc06a80a1000606cc008816d055639e43ae86bb281e4eb408780511795028600a801b10924d3c00e807f036610fc78d407f802a006c00e80950efe1df403f84ad022501fe00e8003002a006c424934f002610fc04a808900221b8c4938217037253a48e5807f055632749c6407f80fe06a42028f1a80ff441cab5801f24da47b40ae9072803b330400dc095087e16b40448011002a03f414980a1014e00743d085cb00fe4ed437f824901b2002464e864b2af203249f5801b058644a4949929f20e6116c8cb407f814e00743d487a1042e10fc04a80a101120044306872f0e220d3c03f883305e6412c6e9926c814f02842d680152d1500760508013002a00742c4861f118208d43eb401d8142005400e40a18c82030c05080a68187022421f8c9d0c82069c00980950b5a52942e4892727b61acc0e88bea814f212406381a7012a085406a83888143004c3d085cb03b227ba04ac08f01d216b404a85f50e4e1ea44814095811e10fc04480950b96028437c80030dca004c4659013022a25845f540a1811e27bc04ac08f01d210fc0448215012a17e410b80a1048e000c08b80d5297a0cda050c095011e03a410a808901b1025621f96f2811f0054328843f0b5a022400a88490192327432595790c3e14a4082407d80fa152466d407d8b76336c2a3807c811b000c2dd408ba96653aa041d38b005252d203ec00319c501de70e8ccd1c3a18d46684071829a03ba033c36f0bc624dc1f487991fc1001e5f5963500ce3ac42a0854f17a22f7c038915b02720ad413b82bb000d01c62a7854115be03a400a8bff019e217446980710f125c2c361872916a501c62a7854115be0db400a8bff0c62085ca6d8baa80cf2fac75880638a825232019c063000613142888063011a019c0458547014e01c463187c315021d54019849518d60384b4c80ad021900ce03180670026022c2a380a718c62a0410480710066023c0708c6b00ee01f463a40778116151c0338a8100c6318c05380710eaa004c1048033011e038463580df18522b5c2048af500ee1f0c041877309f5023e540948f04f23062019c75500ee068caec8c630bba00cc2f885fd0ec60e6c7128e8125f631d4a71870b27564c5a041caf518c61f0c0d180950142020c20181e7011e0e6a04ad3ab0ece0252050c07718c62bd43aa80d70c7e217204ace7b2ed60e0452a408d80c6019c0458547014e318c3e18157011a1e543a88e7b1d02127c63a8c63150217fc57a885d02f64fa2046c08b0a8e055c0318067014e01c463187c31502082404a85ff10c21fd442b80a115e2030c6148f0108d251fc04640c382ae318c61d820900f6306405c82af28a60c8c0ee8eb515e902863e185470141025604580670a8e02540ab8c630f860f54540820900ee2f544708859033a1c2c2858c74812b1e64045854702ae30ec0318067014e01c46318a81041202544c58076812b151c61d8c630f862a0404a80a18c7611cc60c8f1700f630a204ac79918c61f0c10485ff15e221744238095185201ec60c80b9055e514c18c830d03ba0d1462440958cc602362508c6a80e3318c3e18a81041225f44bc845f18fa01c461d81570bfe597442f87970cb2196c45f89b315e21a0436386d10ae901c663e845f150201c4631820904b24572038cc7d18c6197c614807127560f0c74a8c1880e331f43cc80131502117c0b2807100ee1bcc57a8c630f8617fc42e88910a1a31d40bd808d2c423152046ca8118c631f43e185ff10b221440b29699066a02b416c953703b60e42038c71d18c6082457a875512a217648ae885d18d61e5c32f8891185201c407c94c12a3a11549d58c9f0d86047c279408b80ce2a0c6408c691382082c4f9406780c6131405381a30116019c4dc408b814e13140318547002a31f43df8af508be068c1078c6300ce1444041c1a300ee035c42e885b112222e4038951d26361dec36186cd187605940e5801709e5019e10781cd2efa05940c64063a136) (ReplayFast.packedGroup 6 0x1da2027c497011a020c0038001009e152404b80bf1ab60aaa05fc20d0b760b7456d89ff17d100e60418001000629f42a48038814b05b48828095812a04ca046c08d169e000404b80cd002a378465f80070c72444c0468cbf002a378431c80971062000400391cb216d02360468b01002a2d4404b8ad92ce6197424b8b4a811b023400080971766324c00a8d472ce6197424b8d3e812f000c041408d811a000400a809706fa4b7c05f8de701fe35fa04bc00101120f4c0618083014a000c1a880970a8a35e2052c08300020292061c0830dd6018a046c083002a01f43e58ca125ca0232060d43f0dd6029600181288143052c1fb4083800e000400a80a101060a149098001010602946a58b2d06ae34ba057c5471a89020e0508007010602bc060863b2425030605780830142001c00a80c1051a484a060c0af0106005406095491c31030604180af014202fe00387ec815f02940578363069a2cf2057cb5506a2360a052c0010a8e08b2041c083106e0d8c74e8cbe81070284003808324250286050800101120f4a050c00106f9020e00a807d0c6a337a012c6e30c99000600380a1004a020c37680010701028601280830002028424b86ed087e013c97d847b29420692050c0250106125c15a92fb00021bb447284352399020e0128063800e1e22000c43f0001013e21a804c800302241358025000e000404481f50df2013ca5082b5106a16ea027c08903ea09c41968025015e1b9437686f9086a001c2d1821b2ca6125c124800125f6018c23e851301060a4c15e968d018e02842e2804f1fb2212c998826509ae3bd2050d68d163626743da408385164e44afb81e31f2616046464063804a1b9437c821b000e000421a82bf04720f8404385691dee018c4e340258002009409c80c1018e001cac68435092e4bec0264045803a09c2012c015004a04740038001142e488a012c547004a0004050804501062b946698be4808b00540228de881070004b1a8083002a102c2b288a710c63bf400a84971b920a34c0240a18a922e2a041c00100af15242dd40258002005402b80251c32154c5ff4025892e000402b8a17004a58d47b387cd01aa0f9cb2e885b0cae1974416940d17ce37d466482730799015e2a48001004a1fc42a380150ca22b944ff8c0906ee2b940619212808b005403e81af002a020a012c001002a00940228057010715246034057802a18ec03e40458c7218d40528025198a27fca79860d01b5009600a811c8003005406e80250002011400180a5023a073c1bb8ce1052a27fc1468ca0808b000c000820f0106125c000801b004a037417d8435011203f402282bf01da0a647b6917920c248c4a2685ab265e013c02b82cd273648e2022c0dd041e022400a813d017e01f40508044817f000400d94a0814300041a5802501ba4c741bb85470141011600a804501ae4e141e18cb2808b03446f04001800603740628001106e011400180c50002236405f80e90112037401280e3041e2bfc65380e5131e41a43368a3e81d3037400a807d000618d45c740e581121cea071d60712dd031606e8cc0800302240b380450006037400a80e501c603a40228003004a037404480010e760594150898f090e23cc0c08513147e1312000c4352462022483080e5043a02fc062810b0006009406e820f03620bec59f8fbd143e1954000911305422f1c02640018002131c26889052491000607e800102a503a696580e5a446000c06e80150559038e052828d06ae0f0c31c8d9c808b236402280d9886a2a9a012c8d901ba03640128015008a000c909811d2e0a0a347d840d9887e092406c838081bb022445a40d981b2022406d88b501c5036e07280db01ba236405f8497041e086c21a80eb20d203a2075c66d26ca0132074c0db01ca2364062821b03c1039606c80e38a22120a06ec0d91981036e06c871d086a022400a80fd06aa09ac06e865101b5037600a81ce81b7493483091c9020648c206cc0072e15035e06880d5040a1e9a06ac88f0d8a5972068ccbf1bca33fc3c88da6819f08140bc8d4f0df503365ef81471a89030e1ab8bc8816b167c4fb856d0dad029ead384c1066102866728b0b052a32a204dc03f0451025e1b18351178100e625c809706d600e204ad6250292052c5dc40858dba01a43dc40238cba008a01dc03b21e9008e3e28684802301e455f80111b662fb46d58023016e373c55f97a91aa6218440581970412070c0a38b5a80472fb40da8bed0fa21bb487f833c80232afc6e7807900220bec0428bed012a380c3ae8fb7001e008a04ac55317d902165ad8abf1b9e01e40018e0301360f0c6658095010a254204ac6350f9a217442c885f108e4d7c45f8095138a1a0c5ac910101de37bc3cc82d924aa3624115817e81372d6c00880031c062afc6e7820900f2504c42f88bf013614ec4e286351bf203bc74a8651010a49c204dcabf0006380c00d837720ca31bc039863520ed0256139827b26f603ba008cd5300f22afc6e787cd16b60d8c2bf885926be0044077937b04e60bd404a8bed02da25fa04ac079157e373c3e68b5b1aa60d8c2bf885926be0044077937b04e6217c45f9495138a380a008c0110a1e37da008cb5b1b1205e403c8dcf0f9a2afc6a983630afe217c45f885b117220b442e884710b21c3ca589519045600445f6809b00de)))) (q (q (ReplayFast.packedGroup 6 0x48c47539179005a00dc277802724a100de01b925100624184016801d00b608c4add8004806f00c4830803722f21b0c0189061005a016c12480430bba014403a92132116046c21e923109aa3a9a028c03120c2016c1248431247245e40289249087a48c4aa984cf13f501460189061005a016c1248431247245e402184b705f63c9c028403180b2004c8bc8031003a01bcb2d924d00a642dc59b842b018648e423b8e6b097621dc05c974680a70074037965b005a01c4017c271006500a60148047052653eca50402d805a444c8bc802f00b248c48bc805320c207a46174053887a110407b4051887a48c201bc443249900be18e9222805b00749264027863e488a009c027006e017c016801304fd00b60438435004e00dc035402780a600dc02f92fb056e0144017802d06964c740138107005a00bc1a58051034a04d4081893100e6022c664894d197d00be016805b00a200b497d802f00ce015a017c061003a00ba030c01d00a24bec01b805f00c20adc01683612639018603080891cc90186016837880af3bb482b931d020601cc498405180a2017c01b8cbc80a3014c97d4037803a00b4043806d070200dc3038125006d013604f8091020a04b42408064806f005c016805f11ca2a9a016c05700a2023c241805f01060184036807100a61454305834b015a00b421a804d28364bec03394a127e600da026c06100a6017c02640718052011c08e40518112018400b960500a2014c030860b005a017c22e84e11cf601369b3804c80a3018402f80d300a60144026862d05690186030805f139501ae02f8d2c80cf017c15a4061886a020a02bc0892c09013e02780af00f9013e6a28549176500fe0d8854f0b75001e00380010f11001e3768003000e0012013c7d5004d00be02f9130805b017c54d402780be0202012c2930341004e00e8435010d0046bfe8a088003003c031800f0022017c00080250b66000c009830f01a60a6c05e84e9012e0ec2009c05f24010046000805f0a22028a000c00f00c600442a480110006003c069805f0002006c318854100f2044406b87cb053e00140778435087e11042158117215a42d480d90af0b2e00b47328d5e8023000c00780d300be00445f680cd0332001421a90ad1d4213542d090b88023000c00780d3000202ec00d90a900be153c00880268003003c001801b000a00040098113088210fc854901b216a097449f8c188027000c0078056800f1cc439e8745085610fc288802f000e004c38280931089004e36e801300d2176c11c834f00ce04a2003c03f0a2210d439e802f000e1e1c3ad8bea807f10fc3a2873100be003c1624007a6121c1401f86b3108a001ca8e80a52cce212a017d3090e7a143c28885b30dd200bc01f8007135e018201fc0fb012a388c038945711425adcb8287f30626220c0c482a4805f041c21a850f0a2200fc04a802f00f601b403590ce805f388c07d8b292a625adc3b788a107d600bc18987f3015a0a940c48100807f001c01f806b220d00fe13d895300c100f6165891a807700f401f803a802b005402740138026021208ec0150a99046600a8f84802300540084037802a00da08bc01502bd024600a8090822b0054a644113802a2a32088c0150495024e00a8092821f00543244099802a0262085c0151185041e00a83f4814700540514105802a163a081c015151103fe00a92fe81fb00548d440fb802a39f2079c0151da903b6009865481a7005406940eb802a2a82074c0151539039600a8a5881c7005453640dd802a2a1206dc0151529036600a8a9081af005453840d5802a2ada068c0151545033600a8a728193005454940c7802a2ac2062c0151569030e00a849c8183005456540bf802a2aea035c3eb00d61e1a055d20722da095c82d40a580be24b204bd7590b66017c327408f80be3a3400e925c811b02ac355864481174e2445087f30115000602f800102c102262218441010f017c34b408380be509203ec0031a95018e328805f80aa001402f801b0d1e09c202fc0050d1e006c7328032809f2aac55d835714cd01161ab9518803f007c17e9105063a0c1c8be400b82ea05dc005403987c6441a011c01d04d500560008004800f0b0c88340018002001c21a8d2d092e001c01193f5000300040038435092e0142000c0230192000400a8007086a0ad458d862d0586271a00ac01500020df40318745002b0114000801506a600e200ac02300be58d40318001002a1bac02787af0cae020c047812902fa177403e4083808a00041a7404f80c61cc4011805f0002018c37587d1008a001c21a878d056a1d643ae804f2f7217ac1a7807d8182019eb8280a4809f3dfc23c8d2c808b022402240238046018c0414039800e0362011c08d0106000400a80230dd6000cb1a80390a82152403c80870b762ed431c865f05a100e6041802300060004375816d011a025405f910680471b0c0468015004600e404b8549180a27fc5704039802a01f401c808d010600045b38d631c2e0eec30282511c1221844058003002a01f404680011ac60eec5b3820501064aac5ff80bb0a7a153c0e18e0f00f206549fc402380721b0c04680070002013c061940710be22fc011863906fa484a011c08d0f9a125c0008089160a332466e820500ce008c60c85dd0479030e027808d0106000400180bf9056) (q (ReplayFast.packedGroup 6 0x241028011077a051c06c80b727ba042a010c0091a35000e001801f803e347200ac007162e0026012801e800f14440778035006e001c28780090022005458b80211a29005601a96b70ede0efc1b18b1c80130024019837700aa143c01a80370c1a005458b8d1504da08ac67a8357008a54e42244015800e005201bc007002a036201ac035009a001c01a804d004a019201ac54700c9005600f871d0a8e036c0268d030a922eb458e80150edd007e00f85471a4100be0038025804a000c2a48ba6804b0914b82401f8a8e340c4ff8b1c801309240048033003e00941b6807a804b007c03297050011007e00080270c6a007c0048025006600bc1b68b1c805f1dbc68e401f800e000c000802f1756150400f80ee805f002401282090f9a00cc47583e90a9223dc68d4025802e019c06e800f004e18d406d800301b21524071401380aa007401a8e65005d00260048007002500260048025006600dc2a380be806f01cc2a38b5480130094004854700ad002601280391f8e22843f98101015a00040048036807302fc0318074804b004c0038de500c601aa009c025018a107402080251b9e378c00b80c5002600cc01c8b4f00e64c341b980431bae105402d9059009e235c40487f5046e0642027cb4f018a01cc0c98373261a1fdc5ef80810bc632fc394872b0d961c246f283d1034e214cbba9082807300945a78041004a373c6f180c5006601cc0a486710072201a012c033009e0094078858d01a1013e02085411699010e0628b4f0fee3712020c025002600cc02080c5169e4c342858dd6808300940838013006601042f1837301e256a428580c6808315242a38ad900062d5200fc08f003e034a009c01300de020403580750066020c03080731eea142c02f401380d6004c020854300ad0106020800300e101060358545002500e63f993fc806f005c0208026805326046c38038802300dc00380290022017402789ff01c900de00880430002009c31a80ea802301440018029008600dc0298011041611cc8a640538a922e92028c0290a920144021804f089226fc0144051805201442a38bbe80a3013c0148547165a27fc00a403780ee001403c803701f2014c0018051005200043c4806d29c901e60008043009e014c01380290ede5adc3bc82b51a5e09ec1ab83a680ef01dc003804f00525c14014804f0a8e00cc1b68b2c80ef010c01489bf009e010c1a9844880db1bd4371891a80c7000403c4053802e31740288511192901462a080288087013c01480852e0900a60148043000e29f2021c0010086009a014c017193201b4074804f0f9a1124028802919da014c08681db03ba03846a694b727e252a411582731a6e34a41a3804300062f42029c05101d2010c05b8003177100a6074806d009e112443087f5002e326401494d31e0209cc056807e80a300040134029809e011c0148b26808f24fc002402981d230ec462807300b6415a012c0251bd6151c6f140259bc6000c2a48be2802f0a4c0288063004e18ec47494a1013a0a4c08c801d002e0094028809704622f5c23d827104b6005457d40178152005c04980290a220bec023831706fa2f5a023c0170126144401482fb22d60df46b6401791d2005c054802702a20a8c26b916c805323a400b802700520a8c90b88011d4d00a6236916c804b009c31d8025004e01440434025804a0d2c02880912e0a014a012c0250052074c013805105260cdc045402991d20a4c04c402591d252840138293004a011c04b802917ae1eb403b80f3059101de02880951baa0dc400a4047804a009c028809f275a0222012d4a111d20a4c01280f300ed009647494a1013a0a4c04b80470052553c09880a7004a071c75d80ed264e053c07a81f680ef009c028829300ee02a40138c5b05464f9204fc01711d1025e14988e901fe528204acb610c6e004a049c0270c72004a028c00100060a4c02840918c72009a028c0d311d1005600180151bd6000c00a83571b3d005600180151bca0d5c6cc401580a2000c6c18351000601444e0801500ae0004013804f1f8e22843f98091010e3312028c36306ae005402882030f9e159445087f30002009c00189c11a5e024431c8b8e81235c640f782bc80a3000c0284015800602fc060970500060052010c14b06c60082047c059139501e631a80268027004c03c4077802601da046c0130229022e00982848113004c70e408780260a32042c0131671020e009944a8103004cb27407d80261f5a03dc013163101d600980d480e3004c5f0406f8026379a036c0131ac501ae0098de080cf004c064406580263462030c01316a1017e0098dd880af004c6f4405380263862028c0131b3901360098d1e80930d5477a826b204a47041bf824e8083004c7d8401f800e0e040288041008e032c024947b003e001cb1a8353220a19f473c86c30a1619dc00980011fda00cc216808d037e24a45ef401f8002001c3c4838f003a13841c183532a3a415c88297f3003e5174026810e80a30004001811c809b06fc71740438026359c31a8d62806f004c061401181be004201ac01b006a10f4982801b00e100d600d8005086a009c01692f5005a03dc4e58071008e03f4055804d04ce00ca018c8170fb60014009842b0186489c23b843f006900b62368027805a00c4830917900b6092401b84c709da) (ReplayFast.packedGroup 4 0x1f2001c01d0006007c0058019001a001a00cc01d0031008e00981d28033004c00b801f0006004400580550076074c024823f003213da00fc0030016007c006805500450036263801126760ccc2088029025e529c00694e0803f004c00b82490006004477a801f063a4422001c01d0016000c193832905f6008426393ad03aa336435f803307020a741aa85d31cb1008600b80550ae617540194003803a002c1248055064e006c19487c905f6005c04d881b115a09ac23e822b00060c9c19496e28007000c00f80170ae60154013850505ce13e491380b526061c8428c871f0d46039a00fc0172885002e023800a802b0154008804b220a0c749358e2f09ae303a005c0550066002600e8e64800f0d540194003800e151c0038003005e340a003ccff000700540038009006a0084b1b885d11a6211c402800306e2033c67a4003804a001c00a8009175600dc00180d9016202cc01a941f136226d4010895110ba210c4028011002e007c01580ef00160c940c793b9103a3a62001c00700220efc0014037800e005400480d9006a507c4a888610fea042c0ee802b800e0054a0f8011006a007c05080ee803f001c00a8009006a00840128bab283e254442e88d30022142c68a89bd0c0a007c361802a804b001c00a941f006a254443087f51016))) (q (ReplayFast.packedGroup 3 0x1c1a5801b00121b0c118801d001609241aa8801255e0c740e4400b800e006c0018009003a4cec11886c30696004402a8017000a002c18e842b0391002e00b882328a1002600180230021001e00e8003002e004c00a4003803a0154001800700120c9c17d80170652006c3e4809b1036215412488012cb629943ba800d2af60e14b5383cf007e002a006c00700120ca41938249275a002a004c0550011001e00e80070065002e17d8020800f000c02a827104d6006c19482390b72001c175904d00d20a1c62293ea800f000c003808d0009001e001805504e20ca400d85b904d60ddc193968d056a294401e88fd0f12) (q (ReplayFast.packedGroup 2 0x1a004c0091261001e0048102800b011c0028435000e006c016400980b2001c007802c800300048bb4007800245b2001d03300030004013800300aa0074002843508da1752001c033008e006c013801308da016402a905b00b2000c12482fb00aa00ec018969e80070044009810900b2015400b80030022) (ReplayFast.packedGroup 0 0x1d00aa000c0008005002e00cc12e800900e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37485 : (runProg 6 (evenMask 217) (s37485,get4 s37485 0) p37485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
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
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h24 h38 h40 h46 h76 h82 h88 h91 h94 h96 h100 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37485 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3420,(R Z6647 u40 40),(R u1 Z3 1)⟩,⟨(R u15 Z762 15),Z4502,(R (R Z7498 u24 24) u88 88),(R u15 Z762 15)⟩,⟨(R Z1736 u36 36),(R Z5188 u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2687 100),(R Z5848 u112 112),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u100 Z177 100),Z3684,Z6847,(R u100 Z177 100)⟩,⟨Z1057,(R Z4780 u112 112),(R Z7670 u40 40),Z1057⟩,⟨Z2007,(R Z5309 u112 112),Z2007,Z2007⟩,⟨(R (R Z2882 u24 24) u40 40),Z6068,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4006 u96 96),Z7067,(R (R Z376 u24 24) u40 40)⟩,⟨Z1291,(R (R Z4941 u76 76) u96 96),Z1291,Z1291⟩,⟨(R u108 Z2219 108),(R Z5462 u96 96),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3014,Z6260,Z3014,Z3014⟩⟩,⟨⟨(R u79 Z556 79),Z4242,(R Z7217 u82 82),(R u79 Z556 79)⟩,⟨(R (R (R Z1445 u76 76) u91 91) u96 96),Z5067,(R (R (R Z1445 u76 76) u91 91) u96 96),(R (R (R Z1445 u76 76) u91 91) u96 96)⟩,⟨(R u113 Z2530 113),(R (R Z5606 u91 91) u96 96),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3224 u110 110),Z6444,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,Z6723,(R u65 Z29 65)⟩,⟨Z885,(R Z4634 u112 112),(R (R (R Z7519 u24 24) u88 88) u94 94),Z885⟩,⟨Z1809,Z5208,Z1809,Z1809⟩,⟨(R u113 Z2732 113),Z5890,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R Z6909 u82 82),(R u65 Z232 65)⟩,⟨Z1093,Z4825,(R Z7722 u94 94),Z1093⟩,⟨Z2084,(R (R Z5341 u91 91) u96 96),Z2084,Z2084⟩,⟨(R u49 Z2914 49),(R Z6126 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4070 u76 76) u91 91),Z7108,(R u1 Z411 1)⟩,⟨Z1307,(R Z4967 u76 76),Z1307,Z1307⟩,⟨Z2341,Z5508,Z2341,Z2341⟩,⟨Z3082,Z6344,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z647 79),Z4310,(R Z7254 u82 82),(R u79 Z647 79)⟩,⟨(R Z1496 u94 94),Z5086,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2546 49),(R Z5655 u96 96),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3249 127),Z6488,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3559,(R Z6761 u82 82),(R u65 Z62 65)⟩,⟨(R Z965 u91 91),(R Z4710 u112 112),(R (R (R Z7546 u24 24) u40 40) u88 88),(R Z965 u91 91)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5235 u91 91),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2788,Z5982,Z2788,Z2788⟩⟩,⟨⟨Z276,Z3830,Z6972,Z276⟩,⟨Z1141,Z4887,Z7817,Z1141⟩,⟨Z2133,(R Z5370 u96 96),Z2133,Z2133⟩,⟨Z2961,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2961,Z2961⟩⟩,⟨⟨Z460,(R Z4118 u76 76),Z7144,Z460⟩,⟨Z1356,(R Z4995 u76 76),Z1356,Z1356⟩,⟨(R u46 (R u38 Z2359 38) 46),(R Z5535 u96 96),(R u46 (R u38 Z2359 38) 46),(R u46 (R u38 Z2359 38) 46)⟩,⟨(R u108 Z3111 108),(R (R Z6368 u24 24) u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u46 Z691 46),Z4374,(R (R Z7310 u24 24) u88 88),(R u46 Z691 46)⟩,⟨Z1514,(R (R Z5116 u91 91) u96 96),Z1514,Z1514⟩,⟨(R u49 Z2597 49),Z5707,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3267 63),Z6540,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,(R (R Z6804 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z1005,(R Z4746 u76 76),(R Z7590 u40 40),Z1005⟩,⟨(R u46 (R u38 Z1929 38) 46),(R Z5263 u96 96),(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨(R u63 Z2820 63),Z6026,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3875,Z7010,(R u15 Z309 15)⟩,⟨Z1256,(R Z4918 u76 76),Z1256,Z1256⟩,⟨(R u108 Z2165 108),Z5415,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2995,(R (R Z6207 u40 40) u82 82),Z2995,Z2995⟩⟩,⟨⟨Z502,(R Z4174 u112 112),(R (R (R Z7188 u24 24) u82 82) u88 88),Z502⟩,⟨Z1405,(R Z5041 u76 76),Z1405,Z1405⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5580,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3163 127),(R (R Z6396 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4448 u91 91),(R (R Z7402 u24 24) u88 88),(R u15 Z741 15)⟩,⟨(R Z1627 u24 24),(R Z5145 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2658,(R (R Z5747 u96 96) u112 112),Z2658,Z2658⟩,⟨Z3325,Z6578,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3437,Z6668,(R u1 Z12 1)⟩,⟨(R u15 Z766 15),(R Z4524 u96 96),(R (R Z7503 u24 24) u88 88),(R u15 Z766 15)⟩,⟨Z1765,Z5192,Z1765,Z1765⟩,⟨Z2691,(R Z5857 u112 112),Z2691,Z2691⟩⟩,⟨⟨(R u100 Z186 100),Z3704,(R Z6866 u40 40),(R u100 Z186 100)⟩,⟨Z1070,(R Z4788 u96 96),(R Z7689 u94 94),Z1070⟩,⟨Z2016,(R Z5316 u96 96),Z2016,Z2016⟩,⟨Z2886,Z6078,Z2886,Z2886⟩⟩,⟨⟨Z380,(R Z4034 u112 112),(R (R Z7085 u24 24) u88 88),Z380⟩,⟨Z1295,(R Z4950 u76 76),Z1295,Z1295⟩,⟨Z2241,Z5488,Z2241,Z2241⟩,⟨(R u63 Z3023 63),Z6288,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z579,Z4258,(R (R Z7227 u82 82) u94 94),Z579⟩,⟨Z1454,Z5071,Z1454,Z1454⟩,⟨(R u113 Z2534 113),(R (R Z5634 u91 91) u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R (R Z3228 u94 94) u110 110),(R Z6452 u94 94),(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3522,Z6736,(R u65 Z34 65)⟩,⟨Z889,(R Z4658 u112 112),(R (R Z7523 u24 24) u88 88),Z889⟩,⟨(R u100 Z1847 100),(R Z5218 u112 112),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2743 113),Z5954,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3765,(R (R Z6947 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R Z1098 u24 24),(R Z4836 u91 91),Z7746,(R Z1098 u24 24)⟩,⟨Z2105,(R Z5351 u91 91),Z2105,Z2105⟩,⟨(R u49 Z2927 49),Z6136,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4080 u76 76) u96 96),Z7112,(R u1 Z426 1)⟩,⟨Z1318,(R Z4976 u76 76),Z1318,Z1318⟩,⟨(R Z2345 u110 110),(R (R Z5517 u91 91) u112 112),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3095 u44 44),(R (R Z6354 u24 24) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4326 u96 96),(R Z7270 u82 82),(R u79 Z658 79)⟩,⟨Z1502,Z5095,Z1502,Z1502⟩,⟨(R u49 Z2550 49),(R Z5660 u96 96),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3253 127),(R Z6496 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3577,(R Z6768 u94 94),(R u65 Z68 65)⟩,⟨Z970,(R Z4718 u112 112),(R (R Z7555 u24 24) u88 88),Z970⟩,⟨(R u38 Z1873 38),(R (R Z5243 u91 91) u112 112),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2797,Z5990,Z2797,Z2797⟩⟩,⟨⟨Z287,Z3847,Z6981,Z287⟩,⟨(R Z1154 u24 24),Z4897,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u46 Z2141 46),(R Z5393 u112 112),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z2976,(R Z6186 u82 82),Z2976,Z2976⟩⟩,⟨⟨Z472,Z4123,Z7151,Z472⟩,⟨Z1367,(R Z5001 u76 76),Z1367,Z1367⟩,⟨(R u46 (R u38 Z2363 38) 46),(R Z5540 u96 96),(R u46 (R u38 Z2363 38) 46),(R u46 (R u38 Z2363 38) 46)⟩,⟨Z3115,(R (R (R Z6373 u24 24) u40 40) u88 88),Z3115,Z3115⟩⟩,⟨⟨(R Z718 u94 94),(R Z4406 u112 112),(R (R Z7318 u24 24) u88 88),(R Z718 u94 94)⟩,⟨Z1518,(R Z5126 u91 91),Z1518,Z1518⟩,⟨(R u113 Z2621 113),(R Z5731 u96 96),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3271 63),Z6558,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,(R Z6818 u94 94),(R u65 Z129 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4751,Z7631,(R (R Z1018 u82 82) u88 88)⟩,⟨(R u46 (R u38 Z1933 38) 46),(R Z5267 u96 96),(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨(R u127 Z2840 127),Z6040,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3885,(R Z7020 u40 40),(R u79 Z328 79)⟩,⟨Z1267,(R Z4922 u76 76),Z1267,Z1267⟩,⟨Z2172,(R Z5420 u96 96),Z2172,Z2172⟩,⟨Z3002,(R Z6223 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R Z506 u76 76),Z4184,(R (R (R Z7203 u24 24) u82 82) u88 88),(R Z506 u76 76)⟩,⟨Z1409,(R (R Z5052 u76 76) u112 112),Z1409,Z1409⟩,⟨(R u49 Z2510 49),Z5584,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3175,Z6404,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z745 79),(R Z4458 u91 91),(R (R Z7410 u24 24) u88 88),(R u79 Z745 79)⟩,⟨(R Z1631 u24 24),Z5170,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2671 u36 36),(R Z5751 u96 96),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3357,Z6598,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,Z6706,(R u65 Z21 65)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z4540 u96 96) u112 112),(R (R Z7509 u24 24) u88 88),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R Z1788 u36 36),Z5196,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,(R Z5864 u112 112),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z206 1),Z3719,(R (R Z6887 u24 24) u88 88),(R u1 Z206 1)⟩,⟨Z1075,(R Z4809 u112 112),(R Z7696 u94 94),Z1075⟩,⟨Z2028,Z5328,Z2028,Z2028⟩,⟨Z2899,Z6098,Z2899,Z2899⟩⟩,⟨⟨Z394,Z4046,(R (R Z7092 u24 24) u88 88),Z394⟩,⟨Z1299,(R Z4954 u76 76),Z1299,Z1299⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5492,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u127 Z3045 127),(R (R Z6296 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4272 u96 96),(R Z7237 u82 82),(R Z590 u44 44)⟩,⟨Z1470,Z5076,Z1470,Z1470⟩,⟨(R u113 Z2538 113),(R (R Z5639 u91 91) u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3234 63),Z6458,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3533,(R Z6748 u82 82),(R u1 Z38 1)⟩,⟨Z935,Z4672,(R (R Z7529 u24 24) u88 88),Z935⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5223,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2753,(R Z5963 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u38 Z251 38),Z3793,(R (R Z6951 u24 24) u88 88),(R u38 Z251 38)⟩,⟨Z1112,(R Z4853 u96 96),Z7756,Z1112⟩,⟨Z2110,Z5358,Z2110,Z2110⟩,⟨(R u113 Z2943 113),Z6162,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4100 u76 76),Z7128,(R u65 Z441 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R (R Z4980 u76 76) u91 91) u96 96),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u46 Z2351 46),(R Z5521 u96 96),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u108 Z3100 108),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z671,(R Z4353 u112 112),(R Z7282 u82 82),Z671⟩,⟨Z1506,Z5103,Z1506,Z1506⟩,⟨(R u113 Z2570 113),Z5688,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3258 127),(R Z6512 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,Z6783,(R u1 Z89 1)⟩,⟨Z978,Z4730,(R (R Z7566 u24 24) u88 88),Z978⟩,⟨Z1897,(R Z5247 u96 96),Z1897,Z1897⟩,⟨(R Z2803 u102 102),Z5998,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R Z296 u102 102),Z3858,(R Z6991 u94 94),(R Z296 u102 102)⟩,⟨(R Z1177 u88 88),(R Z4906 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2145,Z5402,Z2145,Z2145⟩,⟨Z2983,(R Z6194 u82 82),Z2983,Z2983⟩⟩,⟨⟨Z481,Z4136,Z7171,Z481⟩,⟨Z1397,(R (R Z5009 u76 76) u96 96),Z1397,Z1397⟩,⟨(R u46 Z2367 46),Z5567,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨Z3124,(R (R Z6378 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),Z4416,(R Z7350 u94 94),(R (R Z722 u94 94) u110 110)⟩,⟨Z1526,(R Z5134 u112 112),Z1526,Z1526⟩,⟨(R u113 Z2632 113),(R Z5735 u96 96),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3291 127),Z6564,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z152,Z3642,(R Z6829 u94 94),Z152⟩,⟨(R (R Z1022 u82 82) u88 88),Z4761,(R Z7641 u94 94),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u38 Z1943 38),Z5296,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2849 127),(R (R Z6048 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z3974 u76 76),(R Z7040 u82 82),(R u79 Z340 79)⟩,⟨(R Z1282 u91 91),(R Z4929 u76 76),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2182,(R (R Z5432 u91 91) u96 96),Z2182,Z2182⟩,⟨Z3006,(R Z6232 u82 82),Z3006,Z3006⟩⟩,⟨⟨(R Z511 u76 76),Z4194,(R (R (R Z7207 u24 24) u82 82) u88 88),(R Z511 u76 76)⟩,⟨Z1413,Z5057,Z1413,Z1413⟩,⟨(R u49 Z2517 49),(R (R Z5594 u91 91) u112 112),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3190,Z6411,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z750 79),(R Z4466 u91 91),(R Z7468 u40 40),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5176,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2679 100),(R Z5824 u112 112),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3394,(R Z6604 u40 40),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R Z6714 u82 82),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4548 u96 96),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1798 100),(R Z5204 u112 112),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2718 49),(R Z5870 u112 112),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R (R (R Z6903 u24 24) u82 82) u88 88),(R u65 Z221 65)⟩,⟨Z1083,Z4820,(R Z7711 u94 94),Z1083⟩,⟨Z2066,(R Z5336 u112 112),Z2066,Z2066⟩,⟨(R Z2909 u88 88),(R (R Z6114 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4060 u76 76),Z7097,(R Z403 u88 88)⟩,⟨Z1303,(R Z4963 u76 76),Z1303,Z1303⟩,⟨(R u46 Z2302 46),(R Z5503 u112 112),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u127 Z3061 127),Z6314,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4298 u112 112),(R (R Z7245 u82 82) u94 94),(R u15 Z622 15)⟩,⟨Z1492,Z5082,Z1492,Z1492⟩,⟨(R u49 Z2542 49),(R (R Z5649 u91 91) u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3241 63),(R Z6467 u40 40),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3542,(R (R Z6753 u82 82) u94 94),(R u1 Z42 1)⟩,⟨Z950,(R Z4696 u112 112),(R (R Z7537 u24 24) u88 88),Z950⟩,⟨(R u100 Z1857 100),Z5230,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u38 Z2769 38),(R (R Z5974 u24 24) u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u38 Z263 38),Z3823,(R (R Z6958 u24 24) u88 88),(R u38 Z263 38)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z4857 u96 96),(R Z7776 u40 40),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2125,(R Z5366 u96 96),Z2125,Z2125⟩,⟨(R u113 Z2953 113),Z6168,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4110 u76 76),Z7134,(R u65 Z450 65)⟩,⟨Z1343,(R (R Z4988 u76 76) u91 91),Z1343,Z1343⟩,⟨(R u46 Z2355 46),Z5529,(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u108 Z3107 108),(R (R Z6363 u24 24) u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z683,Z4358,(R (R Z7293 u24 24) u88 88),Z683⟩,⟨Z1510,(R Z5111 u112 112),Z1510,Z1510⟩,⟨(R Z2593 u82 82),(R Z5698 u112 112),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3263 127),Z6534,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,(R (R (R Z6795 u24 24) u88 88) u94 94),(R u1 Z104 1)⟩,⟨Z985,(R Z4737 u76 76),(R Z7578 u94 94),Z985⟩,⟨(R Z1919 u102 102),Z5257,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2808 63),Z6018,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z300,Z3864,Z6995,Z300⟩,⟨Z1235,(R (R Z4910 u76 76) u96 96),Z1235,Z1235⟩,⟨(R u46 Z2155 46),Z5411,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨Z2990,(R Z6202 u82 82),Z2990,Z2990⟩⟩,⟨⟨Z485,(R Z4146 u96 96),(R (R Z7177 u82 82) u94 94),Z485⟩,⟨Z1401,(R Z5037 u76 76),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5571,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3152 127),(R (R Z6391 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4426 u91 91) u96 96),Z7387,(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5140 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),(R Z5740 u96 96),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3317,Z6572,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3661,Z6840,(R Z166 u36 36)⟩,⟨Z1048,(R Z4771 u91 91),Z7649,Z1048⟩,⟨Z1989,(R Z5303 u112 112),Z1989,Z1989⟩,⟨Z2859,(R Z6060 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z346 79),Z3990,(R Z7047 u82 82),(R u79 Z346 79)⟩,⟨(R Z1287 u91 91),(R Z4935 u76 76),(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨(R Z2212 u44 44),(R Z5443 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3010,Z6244,Z3010,Z3010⟩⟩,⟨⟨(R u15 Z518 15),(R Z4237 u112 112),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u15 Z518 15)⟩,⟨(R (R (R Z1441 u76 76) u91 91) u96 96),Z5061,(R (R (R Z1441 u76 76) u91 91) u96 96),(R (R (R Z1441 u76 76) u91 91) u96 96)⟩,⟨(R u113 Z2526 113),(R (R Z5601 u91 91) u96 96),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u46 Z3197 46),(R Z6422 u40 40),(R u46 Z3197 46),(R u46 Z3197 46)⟩⟩,⟨⟨Z758,Z4482,(R (R (R Z7490 u24 24) u88 88) u94 94),Z758⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5184,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2683 100),(R Z5843 u112 112),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3412,(R Z6630 u40 40),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3432,(R Z6648 u40 40),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),Z4506,(R (R Z7499 u24 24) u88 88),(R u15 Z763 15)⟩,⟨(R u100 Z1752 100),(R Z5189 u112 112),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2688,(R Z5849 u112 112),Z2688,Z2688⟩⟩,⟨⟨Z179,Z3686,Z6853,Z179⟩,⟨Z1058,Z4783,(R Z7671 u40 40),Z1058⟩,⟨Z2009,Z5310,Z2009,Z2009⟩,⟨(R (R Z2883 u24 24) u40 40),Z6070,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4024,(R (R Z7082 u24 24) u88 88),(R (R Z377 u24 24) u40 40)⟩,⟨Z1292,(R Z4945 u76 76),Z1292,Z1292⟩,⟨(R u108 Z2223 108),(R Z5463 u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3015,Z6264,Z3015,Z3015⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4246,(R (R Z7220 u40 40) u82 82),(R (R Z562 u76 76) u91 91)⟩,⟨(R (R Z1446 u76 76) u96 96),Z5068,(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩,⟨(R u113 Z2531 113),(R (R Z5607 u91 91) u96 96),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3225 u94 94),Z6446,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,Z6729,(R u65 Z30 65)⟩,⟨Z886,(R Z4636 u112 112),(R (R (R Z7520 u24 24) u88 88) u94 94),Z886⟩,⟨Z1817,(R Z5209 u91 91),Z1817,Z1817⟩,⟨(R u113 Z2733 113),Z5918,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R (R Z6910 u40 40) u82 82),(R u65 Z233 65)⟩,⟨Z1094,(R (R Z4827 u91 91) u96 96),Z7733,Z1094⟩,⟨Z2086,(R Z5345 u91 91),Z2086,Z2086⟩,⟨(R u49 Z2917 49),Z6130,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4072 u76 76) u91 91),Z7109,(R u1 Z414 1)⟩,⟨Z1308,(R (R Z4968 u76 76) u96 96),Z1308,Z1308⟩,⟨(R Z2342 u110 110),(R Z5509 u91 91),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3086,Z6346,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z648 79),Z4314,(R Z7255 u82 82),(R u79 Z648 79)⟩,⟨(R Z1497 u94 94),Z5087,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2547 49),(R Z5656 u96 96),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3250 127),Z6490,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,(R Z6763 u82 82),(R u65 Z63 65)⟩,⟨Z966,(R Z4712 u112 112),(R (R (R Z7549 u24 24) u40 40) u88 88),Z966⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5236 u91 91) u96 96),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2790,Z5983,Z2790,Z2790⟩⟩,⟨⟨Z281,Z3831,(R Z6975 u40 40),Z281⟩,⟨Z1142,(R Z4894 u112 112),(R Z7820 u40 40),Z1142⟩,⟨Z2134,(R Z5371 u96 96),Z2134,Z2134⟩,⟨Z2965,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z463,(R Z4120 u76 76),(R Z7145 u40 40),Z463⟩,⟨Z1363,(R (R Z4998 u76 76) u112 112),Z1363,Z1363⟩,⟨(R u46 Z2360 46),(R Z5536 u96 96),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3112,(R (R Z6370 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨Z692,(R Z4378 u96 96),(R (R Z7311 u24 24) u88 88),Z692⟩,⟨Z1515,(R Z5120 u91 91),Z1515,Z1515⟩,⟨(R u49 Z2598 49),(R Z5725 u96 96),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3268 63),(R Z6543 u40 40),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R (R Z6805 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1006,(R (R Z4747 u76 76) u112 112),Z7596,Z1006⟩,⟨(R u38 Z1930 38),(R (R Z5264 u96 96) u112 112),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2826 63),Z6030,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3879,Z7013,(R u15 Z315 15)⟩,⟨Z1257,(R Z4919 u76 76),Z1257,Z1257⟩,⟨(R u108 Z2166 108),Z5416,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2997,(R (R Z6208 u40 40) u82 82),Z2997,Z2997⟩⟩,⟨⟨Z503,(R Z4176 u112 112),(R Z7192 u82 82),Z503⟩,⟨Z1406,(R (R Z5047 u76 76) u112 112),Z1406,Z1406⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5581 u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3164 127),(R (R Z6398 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4452 u91 91),(R (R (R Z7404 u24 24) u40 40) u88 88),(R u79 Z742 79)⟩,⟨(R Z1628 u24 24),(R Z5146 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2665,(R (R Z5748 u96 96) u112 112),Z2665,Z2665⟩,⟨Z3328,Z6580,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,Z6670,(R u1 Z18 1)⟩,⟨(R u15 Z767 15),(R Z4534 u96 96),(R (R Z7504 u24 24) u88 88),(R u15 Z767 15)⟩,⟨Z1782,Z5193,Z1782,Z1782⟩,⟨(R u100 Z2692 100),(R Z5858 u112 112),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R Z188 u76 76),Z3706,(R Z6868 u40 40),(R Z188 u76 76)⟩,⟨Z1071,Z4792,(R (R Z7690 u40 40) u94 94),Z1071⟩,⟨Z2024,Z5320,Z2024,Z2024⟩,⟨Z2888,Z6090,Z2888,Z2888⟩⟩,⟨⟨Z383,(R Z4036 u112 112),(R (R Z7086 u24 24) u88 88),Z383⟩,⟨Z1296,(R Z4951 u76 76),Z1296,Z1296⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5489,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u63 Z3024 63),Z6292,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z586,(R Z4262 u91 91),(R Z7228 u82 82),Z586⟩,⟨Z1456,Z5072,Z1456,Z1456⟩,⟨(R u113 Z2535 113),(R Z5635 u91 91),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R (R Z3229 u94 94) u110 110),Z6454,(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨Z35,Z3527,Z6738,Z35⟩,⟨Z917,(R Z4660 u112 112),(R (R (R Z7524 u24 24) u40 40) u88 88),Z917⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5220,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u113 Z2744 113),Z5956,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z244,Z3767,(R (R (R Z6948 u24 24) u88 88) u94 94),Z244⟩,⟨(R Z1099 u24 24),(R Z4837 u91 91),Z7747,(R Z1099 u24 24)⟩,⟨Z2107,(R Z5352 u96 96),Z2107,Z2107⟩,⟨(R u49 Z2929 49),Z6138,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4092 u76 76),Z7117,(R u65 Z434 65)⟩,⟨Z1324,(R Z4977 u76 76),Z1324,Z1324⟩,⟨Z2347,(R Z5518 u91 91),Z2347,Z2347⟩,⟨(R Z3096 u44 44),(R (R Z6355 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z659 79),Z4340,(R (R Z7272 u40 40) u82 82),(R u79 Z659 79)⟩,⟨Z1503,(R Z5098 u112 112),Z1503,Z1503⟩,⟨(R u49 Z2551 49),(R Z5661 u96 96),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3254 127),(R Z6498 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3578,(R Z6772 u40 40),(R u65 Z70 65)⟩,⟨Z972,(R Z4720 u112 112),(R (R Z7556 u24 24) u88 88),Z972⟩,⟨(R u38 Z1874 38),(R Z5244 u91 91),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2800 u102 102),Z5991,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z290,Z3848,(R Z6982 u94 94),Z290⟩,⟨Z1167,(R Z4900 u112 112),Z1167,Z1167⟩,⟨(R u46 Z2142 46),(R Z5399 u112 112),(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨Z2977,(R Z6187 u82 82),Z2977,Z2977⟩⟩,⟨⟨Z475,Z4126,(R Z7152 u40 40),Z475⟩,⟨Z1394,(R (R Z5004 u76 76) u96 96),Z1394,Z1394⟩,⟨(R u46 Z2364 46),(R Z5541 u96 96),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u108 Z3116 108),(R (R (R Z6374 u24 24) u40 40) u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z719 u110 110),(R Z4408 u112 112),(R Z7336 u40 40),(R Z719 u110 110)⟩,⟨Z1519,(R Z5127 u96 96),Z1519,Z1519⟩,⟨(R u113 Z2622 113),(R Z5732 u96 96),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3272 63),Z6559,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,Z6819,(R u65 Z130 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4752,(R Z7633 u94 94),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u38 Z1934 38),(R Z5288 u112 112),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2841 127),Z6042,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3886,(R Z7021 u40 40),(R u79 Z331 79)⟩,⟨Z1268,(R Z4923 u76 76),Z1268,Z1268⟩,⟨(R u108 Z2176 108),Z5424,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3003,(R Z6227 u82 82),Z3003,Z3003⟩⟩,⟨⟨(R Z507 u76 76),Z4186,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R Z507 u76 76)⟩,⟨Z1410,(R (R Z5053 u76 76) u112 112),Z1410,Z1410⟩,⟨(R u49 Z2511 49),Z5585,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3177,(R Z6406 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z747 79),(R Z4460 u91 91),(R Z7427 u40 40),(R u79 Z747 79)⟩,⟨Z1659,Z5173,Z1659,Z1659⟩,⟨(R Z2672 u36 36),(R Z5752 u96 96),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3359,Z6600,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,Z6710,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4542 u96 96),(R (R Z7510 u24 24) u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1789 u36 36),(R Z5197 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2706 49),(R Z5865 u112 112),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3721,Z6891,(R u1 Z211 1)⟩,⟨Z1076,Z4810,(R (R Z7698 u40 40) u94 94),Z1076⟩,⟨Z2029,(R Z5329 u96 96),Z2029,Z2029⟩,⟨Z2906,(R Z6103 u82 82),Z2906,Z2906⟩⟩,⟨⟨(R Z400 u88 88),(R Z4050 u76 76),(R (R Z7093 u24 24) u88 88),(R Z400 u88 88)⟩,⟨Z1300,(R (R Z4955 u76 76) u96 96),Z1300,Z1300⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),Z5493,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨(R u127 Z3049 127),Z6298,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4282,(R (R Z7238 u82 82) u94 94),(R Z591 u44 44)⟩,⟨Z1471,(R Z5077 u96 96),Z1471,Z1471⟩,⟨(R u113 Z2539 113),(R (R Z5643 u91 91) u112 112),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3235 63),Z6460,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,(R (R (R Z6750 u24 24) u82 82) u88 88),(R u1 Z39 1)⟩,⟨Z940,Z4676,(R (R Z7530 u24 24) u88 88),Z940⟩,⟨(R u100 Z1854 100),(R Z5224 u96 96),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u38 Z2756 38),(R Z5964 u82 82),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u38 Z260 38),Z3794,(R (R (R Z6952 u24 24) u40 40) u88 88),(R u38 Z260 38)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z4854 u96 96),Z7766,(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2115,(R Z5359 u112 112),Z2115,Z2115⟩,⟨(R u113 Z2946 113),Z6163,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4104 u76 76),Z7129,(R u65 Z446 65)⟩,⟨(R Z1338 u82 82),(R (R Z4983 u76 76) u91 91),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u46 Z2352 46),Z5525,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨Z3101,(R (R (R Z6360 u24 24) u88 88) u94 94),Z3101,Z3101⟩⟩,⟨⟨Z676,(R Z4354 u112 112),(R Z7290 u82 82),Z676⟩,⟨Z1507,(R Z5104 u96 96),Z1507,Z1507⟩,⟨(R u113 Z2572 113),(R Z5689 u112 112),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3259 127),(R Z6522 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3598,Z6785,(R u1 Z90 1)⟩,⟨Z979,Z4732,(R Z7567 u94 94),Z979⟩,⟨Z1911,Z5251,Z1911,Z1911⟩,⟨(R Z2804 u102 102),(R Z6002 u40 40),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z297 u102 102),Z3860,Z6992,(R Z297 u102 102)⟩,⟨(R Z1179 u88 88),(R Z4907 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2146,(R Z5404 u112 112),Z2146,Z2146⟩,⟨Z2984,(R Z6195 u82 82),Z2984,Z2984⟩⟩,⟨⟨Z482,(R Z4138 u91 91),(R (R (R Z7174 u24 24) u82 82) u88 88),Z482⟩,⟨Z1398,(R (R Z5010 u76 76) u96 96),Z1398,Z1398⟩,⟨(R u46 (R u38 Z2368 38) 46),(R Z5568 u112 112),(R u46 (R u38 Z2368 38) 46),(R u46 (R u38 Z2368 38) 46)⟩,⟨(R u63 Z3127 63),(R (R Z6379 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),Z4418,Z7356,(R (R Z723 u94 94) u110 110)⟩,⟨Z1553,Z5135,Z1553,Z1553⟩,⟨(R u113 Z2633 113),(R Z5736 u96 96),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3292 127),Z6566,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z158,Z3644,(R (R Z6832 u40 40) u94 94),Z158⟩,⟨Z1023,(R Z4764 u112 112),(R Z7642 u94 94),Z1023⟩,⟨(R u46 (R u38 Z1944 38) 46),Z5297,(R u46 (R u38 Z1944 38) 46),(R u46 (R u38 Z1944 38) 46)⟩,⟨(R u127 Z2850 127),Z6050,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3978,(R (R Z7042 u82 82) u94 94),(R u79 Z341 79)⟩,⟨(R Z1283 u91 91),(R Z4930 u76 76),(R Z1283 u91 91),(R Z1283 u91 91)⟩,⟨(R Z2187 u110 110),(R Z5436 u91 91),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3007,Z6236,Z3007,Z3007⟩⟩,⟨⟨Z512,Z4206,(R (R (R (R Z7208 u24 24) u40 40) u82 82) u88 88),Z512⟩,⟨Z1414,Z5058,Z1414,Z1414⟩,⟨(R u49 Z2518 49),(R Z5596 u91 91),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u46 Z3194 46),Z6414,(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4468 u91 91),(R Z7472 u40 40),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5177,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2680,(R Z5828 u112 112),Z2680,Z2680⟩,⟨Z3395,Z6622,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,(R (R Z6717 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4550 u96 96),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1799 100),Z5205,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2719 49),(R Z5871 u112 112),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3758,(R Z6905 u82 82),(R u65 Z225 65)⟩,⟨Z1084,Z4821,(R (R Z7712 u40 40) u94 94),Z1084⟩,⟨(R u100 Z2075 100),Z5337,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z2910 u88 88),(R (R Z6115 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4062 u76 76),Z7101,(R Z404 u88 88)⟩,⟨Z1304,(R Z4964 u76 76),Z1304,Z1304⟩,⟨Z2314,(R Z5504 u112 112),Z2314,Z2314⟩,⟨(R Z3068 u91 91),Z6316,(R Z3068 u91 91),(R Z3068 u91 91)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4300 u112 112),(R (R Z7247 u82 82) u94 94),(R u15 Z634 15)⟩,⟨Z1493,Z5083,Z1493,Z1493⟩,⟨(R u49 Z2543 49),(R Z5650 u91 91),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3244 63),Z6470,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3543,(R Z6754 u82 82),(R u1 Z43 1)⟩,⟨Z953,Z4704,(R (R (R Z7539 u24 24) u40 40) u88 88),Z953⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5231 u112 112),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u38 Z2773 38),(R (R Z5975 u24 24) u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u38 Z267 38),Z3826,(R Z6960 u94 94),(R u38 Z267 38)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4858 u96 96),(R Z7781 u40 40),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2128,(R Z5367 u96 96),Z2128,Z2128⟩,⟨(R u113 Z2955 113),(R Z6172 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4112 u76 76),Z7135,(R u65 Z452 65)⟩,⟨Z1344,(R (R Z4989 u76 76) u91 91),Z1344,Z1344⟩,⟨(R u46 (R u38 Z2356 38) 46),Z5530,(R u46 (R u38 Z2356 38) 46),(R u46 (R u38 Z2356 38) 46)⟩,⟨Z3108,(R (R Z6364 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨Z688,Z4360,(R (R Z7307 u24 24) u88 88),Z688⟩,⟨Z1511,Z5112,Z1511,Z1511⟩,⟨Z2594,Z5701,Z2594,Z2594⟩,⟨Z3264,Z6535,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R (R Z6796 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z986,(R (R Z4738 u76 76) u91 91),(R Z7580 u94 94),Z986⟩,⟨(R Z1920 u102 102),(R Z5260 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2811 63),Z6019,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3866,Z6999,(R u15 Z302 15)⟩,⟨Z1236,(R Z4913 u76 76),Z1236,Z1236⟩,⟨Z2156,(R Z5412 u112 112),Z2156,Z2156⟩,⟨Z2991,(R Z6203 u82 82),Z2991,Z2991⟩⟩,⟨⟨Z491,(R Z4148 u96 96),(R (R Z7181 u40 40) u82 82),Z491⟩,⟨Z1402,(R (R Z5038 u76 76) u112 112),Z1402,Z1402⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5573 u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3153 127),(R (R Z6392 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4428 u91 91) u96 96),(R (R Z7399 u24 24) u88 88),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5141 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,(R Z5741 u96 96),Z2645,Z2645⟩,⟨Z3318,(R Z6574 u40 40),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3672,(R Z6841 u40 40),(R Z167 u36 36)⟩,⟨Z1051,(R Z4773 u96 96),Z7651,Z1051⟩,⟨(R Z2001 u40 40),Z5306,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2860,Z6062,Z2860,Z2860⟩⟩,⟨⟨Z349,Z3994,(R Z7052 u82 82),Z349⟩,⟨Z1288,(R Z4936 u76 76),Z1288,Z1288⟩,⟨(R Z2214 u44 44),Z5447,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3011,Z6248,Z3011,Z3011⟩⟩,⟨⟨(R u15 Z519 15),(R Z4238 u112 112),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u15 Z519 15)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z5062 u96 96),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u113 Z2527 113),(R (R Z5602 u91 91) u96 96),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3199,Z6426,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z759 15),Z4494,(R (R Z7491 u24 24) u88 88),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5185,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2684,Z5844,Z2684,Z2684⟩,⟨Z3413,(R Z6632 u40 40),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3434,(R Z6650 u40 40),(R u1 Z5 1)⟩,⟨(R u15 Z764 15),Z4510,(R (R (R Z7501 u24 24) u88 88) u94 94),(R u15 Z764 15)⟩,⟨(R u100 Z1753 100),Z5190,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u100 Z2689 100),Z5850,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u100 Z180 100),Z3697,Z6861,(R u100 Z180 100)⟩,⟨Z1063,Z4784,(R Z7672 u40 40),Z1063⟩,⟨Z2013,Z5311,Z2013,Z2013⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6074 u40 40),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4030,(R (R Z7083 u24 24) u88 88),(R (R Z378 u24 24) u40 40)⟩,⟨Z1293,(R (R Z4948 u76 76) u112 112),Z1293,Z1293⟩,⟨(R u108 Z2224 108),Z5481,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3016,(R Z6268 u40 40),Z3016,Z3016⟩⟩,⟨⟨Z567,Z4250,(R Z7224 u82 82),Z567⟩,⟨Z1447,(R Z5069 u112 112),Z1447,Z1447⟩,⟨(R u113 Z2532 113),(R Z5630 u91 91),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R (R Z3226 u94 94) u110 110),Z6448,(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3517,(R Z6731 u82 82),(R u65 Z31 65)⟩,⟨Z887,Z4652,(R (R (R Z7521 u24 24) u88 88) u94 94),Z887⟩,⟨(R u100 Z1845 100),(R Z5211 u96 96),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2738 113),Z5919,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3763,(R Z6915 u82 82),(R u65 Z237 65)⟩,⟨Z1095,(R Z4831 u91 91),Z7739,Z1095⟩,⟨Z2087,(R (R Z5348 u91 91) u112 112),Z2087,Z2087⟩,⟨(R u49 Z2920 49),Z6131,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4074 u76 76),Z7110,(R u1 Z415 1)⟩,⟨Z1314,(R Z4972 u76 76),Z1314,Z1314⟩,⟨(R Z2343 u110 110),(R (R Z5510 u91 91) u96 96),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3093,(R (R Z6350 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z656 79),(R Z4318 u91 91),(R Z7256 u82 82),(R u79 Z656 79)⟩,⟨Z1499,Z5088,Z1499,Z1499⟩,⟨(R u49 Z2548 49),(R Z5658 u96 96),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3251 127),(R Z6494 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R (R Z6765 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R Z967 u91 91),(R Z4714 u112 112),(R (R (R Z7550 u24 24) u40 40) u88 88),(R Z967 u91 91)⟩,⟨(R u100 Z1867 100),(R Z5239 u91 91),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2792,(R Z5986 u94 94),Z2792,Z2792⟩⟩,⟨⟨Z284,Z3832,Z6976,Z284⟩,⟨(R Z1150 u24 24),Z4895,(R Z7831 u40 40),(R Z1150 u24 24)⟩,⟨Z2135,(R Z5372 u96 96),Z2135,Z2135⟩,⟨Z2968,(R Z6182 u82 82),Z2968,Z2968⟩⟩,⟨⟨Z470,Z4121,Z7146,Z470⟩,⟨Z1364,(R Z4999 u76 76),Z1364,Z1364⟩,⟨(R u46 Z2361 46),(R (R Z5538 u96 96) u112 112),(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R u108 Z3113 108),(R (R Z6371 u24 24) u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z702,(R Z4380 u96 96),(R (R (R Z7313 u24 24) u40 40) u88 88),Z702⟩,⟨Z1516,(R Z5122 u91 91),Z1516,Z1516⟩,⟨(R u49 Z2609 49),(R (R Z5728 u96 96) u112 112),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3269 63),(R Z6544 u40 40),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,Z6808,(R u65 Z127 65)⟩,⟨Z1016,(R Z4749 u76 76),Z7604,Z1016⟩,⟨(R u38 Z1931 38),(R Z5265 u96 96),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2834 127),(R Z6034 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3880,Z7014,(R u15 Z318 15)⟩,⟨Z1259,(R Z4920 u76 76),Z1259,Z1259⟩,⟨Z2170,Z5417,Z2170,Z2170⟩,⟨Z2998,(R Z6212 u82 82),Z2998,Z2998⟩⟩,⟨⟨Z504,Z4178,(R (R Z7195 u40 40) u82 82),Z504⟩,⟨Z1407,(R Z5050 u76 76),Z1407,Z1407⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5582 u112 112),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3165 127),(R (R Z6399 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4454 u91 91) u112 112),(R (R Z7408 u24 24) u88 88),(R u79 Z743 79)⟩,⟨Z1629,(R Z5147 u96 96),Z1629,Z1629⟩,⟨Z2669,(R (R Z5749 u96 96) u112 112),Z2669,Z2669⟩,⟨Z3351,Z6590,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,Z6672,(R u65 Z19 65)⟩,⟨(R u15 Z768 15),(R Z4536 u96 96),(R (R (R Z7505 u24 24) u40 40) u88 88),(R u15 Z768 15)⟩,⟨(R Z1786 u36 36),Z5194,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2693 100),(R Z5859 u112 112),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3710,Z6873,(R u1 Z200 1)⟩,⟨Z1072,(R Z4795 u112 112),(R Z7691 u94 94),Z1072⟩,⟨Z2025,(R Z5323 u112 112),Z2025,Z2025⟩,⟨Z2896,Z6094,Z2896,Z2896⟩⟩,⟨⟨Z390,Z4038,(R (R (R Z7088 u24 24) u40 40) u88 88),Z390⟩,⟨Z1297,(R Z4952 u76 76),Z1297,Z1297⟩,⟨(R u108 Z2271 108),(R Z5490 u112 112),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3025 63),(R (R Z6294 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4266,(R (R Z7231 u40 40) u82 82),(R Z588 u44 44)⟩,⟨Z1464,Z5074,Z1464,Z1464⟩,⟨(R u113 Z2536 113),(R Z5636 u91 91),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3232 63),Z6455,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3528,Z6742,(R u1 Z36 1)⟩,⟨Z922,Z4662,(R (R Z7525 u24 24) u88 88),Z922⟩,⟨(R u100 Z1850 100),Z5221,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2745 113),Z5959,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z247,Z3773,(R (R Z6949 u24 24) u88 88),Z247⟩,⟨(R Z1100 u24 24),Z4844,(R Z7748 u40 40),(R Z1100 u24 24)⟩,⟨Z2108,Z5355,Z2108,Z2108⟩,⟨(R u49 Z2932 49),(R Z6142 u40 40),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4096 u76 76),(R (R Z7121 u40 40) u94 94),(R u65 Z437 65)⟩,⟨Z1330,(R Z4978 u76 76),Z1330,Z1330⟩,⟨(R u46 Z2349 46),(R Z5519 u91 91),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R Z3097 u44 44),(R (R Z6356 u24 24) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),Z4344,(R (R Z7275 u40 40) u82 82),(R u79 Z660 79)⟩,⟨Z1504,Z5101,Z1504,Z1504⟩,⟨(R u113 Z2568 113),(R Z5662 u96 96),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3256 127),(R Z6500 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3579,Z6776,(R Z87 u82 82)⟩,⟨Z973,Z4722,(R (R Z7564 u24 24) u88 88),Z973⟩,⟨(R u38 Z1875 38),(R Z5245 u91 91),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2801,Z5994,Z2801,Z2801⟩⟩,⟨⟨Z294,Z3849,(R Z6986 u94 94),Z294⟩,⟨Z1168,(R Z4904 u76 76),Z1168,Z1168⟩,⟨(R u46 Z2143 46),Z5400,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z2978,(R (R Z6190 u82 82) u94 94),Z2978,Z2978⟩⟩,⟨⟨Z478,Z4130,(R Z7157 u40 40),Z478⟩,⟨Z1395,(R (R Z5005 u76 76) u96 96),Z1395,Z1395⟩,⟨(R u46 (R u38 Z2365 38) 46),(R Z5562 u112 112),(R u46 (R u38 Z2365 38) 46),(R u46 (R u38 Z2365 38) 46)⟩,⟨(R u108 Z3117 108),(R (R (R Z6375 u24 24) u40 40) u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4410,Z7340,(R (R Z720 u94 94) u110 110)⟩,⟨Z1520,Z5130,Z1520,Z1520⟩,⟨(R u113 Z2623 113),(R Z5733 u96 96),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3273 63),Z6562,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z139,Z3639,(R Z6822 u40 40),Z139⟩,⟨(R Z1020 u82 82),Z4753,(R (R Z7636 u40 40) u94 94),(R Z1020 u82 82)⟩,⟨(R u46 (R u38 Z1941 38) 46),Z5290,(R u46 (R u38 Z1941 38) 46),(R u46 (R u38 Z1941 38) 46)⟩,⟨(R u127 Z2846 127),(R (R Z6046 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3911,Z7036,(R u79 Z334 79)⟩,⟨Z1271,(R (R Z4924 u76 76) u91 91),Z1271,Z1271⟩,⟨(R u108 Z2177 108),(R Z5427 u112 112),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3004,(R Z6228 u82 82),Z3004,Z3004⟩⟩,⟨⟨(R Z508 u76 76),Z4188,(R (R (R Z7205 u24 24) u82 82) u88 88),(R Z508 u76 76)⟩,⟨Z1411,(R Z5054 u76 76),Z1411,Z1411⟩,⟨(R u49 Z2515 49),Z5586,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3184,(R Z6408 u94 94),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z748 79),(R Z4462 u91 91),(R (R Z7437 u40 40) u94 94),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5174 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2673 u36 36),Z5818,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3372,(R Z6602 u40 40),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,Z6712,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4544 u96 96),(R (R Z7511 u24 24) u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1796 100),Z5200,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2707 49),Z5868,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3722,Z6893,(R u1 Z212 1)⟩,⟨Z1081,Z4812,(R (R Z7705 u40 40) u94 94),Z1081⟩,⟨(R u100 Z2062 100),Z5333,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2907 u88 88),Z6108,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z401,(R Z4052 u76 76),(R (R Z7094 u24 24) u88 88),Z401⟩,⟨Z1301,(R Z4959 u76 76),Z1301,Z1301⟩,⟨Z2295,(R Z5495 u112 112),Z2295,Z2295⟩,⟨(R u127 Z3050 127),(R Z6306 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z618,Z4286,(R (R Z7240 u82 82) u94 94),Z618⟩,⟨Z1490,Z5080,Z1490,Z1490⟩,⟨(R u113 Z2540 113),(R Z5646 u91 91),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3237 63),Z6464,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3539,(R Z6751 u82 82),(R u1 Z40 1)⟩,⟨Z941,(R Z4680 u112 112),(R (R (R Z7532 u24 24) u40 40) u88 88),Z941⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5228,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u38 Z2767 38),Z5968,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z261,Z3799,(R (R Z6956 u24 24) u88 88),Z261⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R Z4855 u96 96) u112 112),Z7767,(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2116,Z5360,Z2116,Z2116⟩,⟨(R u113 Z2947 113),Z6164,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4106 u76 76) u112 112),(R Z7130 u40 40),(R u65 Z447 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z4984 u76 76) u91 91),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u46 (R u38 Z2353 38) 46),Z5527,(R u46 (R u38 Z2353 38) 46),(R u46 (R u38 Z2353 38) 46)⟩,⟨(R u108 Z3105 108),(R (R Z6361 u24 24) u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z677,(R Z4355 u112 112),(R Z7291 u82 82),Z677⟩,⟨Z1508,Z5108,Z1508,Z1508⟩,⟨(R u113 Z2573 113),Z5691,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3260 127),(R Z6528 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3602,(R (R Z6793 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z980,(R Z4733 u76 76),(R Z7571 u40 40),Z980⟩,⟨Z1912,(R Z5254 u112 112),Z1912,Z1912⟩,⟨(R Z2805 u102 102),(R Z6003 u40 40),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z298 u102 102),Z3861,Z6993,(R Z298 u102 102)⟩,⟨(R Z1180 u88 88),(R (R Z4908 u76 76) u91 91),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u46 Z2153 46),Z5407,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨Z2987,(R Z6196 u82 82),Z2987,Z2987⟩⟩,⟨⟨Z483,(R Z4140 u91 91),(R Z7175 u82 82),Z483⟩,⟨Z1399,(R (R Z5011 u76 76) u96 96),Z1399,Z1399⟩,⟨Z2401,Z5569,Z2401,Z2401⟩,⟨(R u63 Z3128 63),(R (R Z6380 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4420,Z7361,(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5136,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),(R Z5737 u96 96),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3295 127),Z6568,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3649,(R Z6836 u94 94),(R Z164 u36 36)⟩,⟨Z1025,Z4768,(R Z7645 u40 40),Z1025⟩,⟨(R (R u38 Z1947 38) u40 40),(R Z5299 u112 112),(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R u127 Z2852 127),Z6054,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3982,(R Z7043 u82 82),(R u79 Z343 79)⟩,⟨(R Z1285 u91 91),(R (R Z4933 u76 76) u112 112),(R Z1285 u91 91),(R Z1285 u91 91)⟩,⟨Z2189,(R (R Z5439 u91 91) u112 112),Z2189,Z2189⟩,⟨Z3008,(R (R Z6238 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z513 15),(R Z4210 u96 96),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u15 Z513 15)⟩,⟨Z1420,Z5059,Z1420,Z1420⟩,⟨(R u49 Z2524 49),(R Z5597 u91 91),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3195,Z6416,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z754 79),(R Z4470 u96 96),(R Z7473 u40 40),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5178,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2681 100),(R Z5834 u112 112),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3397,Z6623,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,Z6719,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4552 u96 96),(R (R (R (R Z7515 u24 24) u40 40) u88 88) u94 94),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1800 100),Z5206,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2727 113),Z5872,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,(R (R Z6906 u82 82) u94 94),(R u65 Z226 65)⟩,⟨Z1085,(R Z4822 u112 112),(R (R Z7715 u40 40) u94 94),Z1085⟩,⟨(R (R Z2080 u102 102) u112 112),Z5338,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R Z2911 u88 88),(R (R Z6116 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4064 u76 76),Z7106,(R Z405 u88 88)⟩,⟨Z1305,(R Z4965 u76 76),Z1305,Z1305⟩,⟨Z2338,(R Z5505 u112 112),Z2338,Z2338⟩,⟨Z3071,Z6318,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z645 79),Z4302,(R Z7249 u82 82),(R u79 Z645 79)⟩,⟨(R Z1494 u94 94),(R Z5084 u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2544 49),(R Z5651 u91 91),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3247 63),Z6472,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,(R Z6756 u82 82),(R u1 Z44 1)⟩,⟨Z962,Z4706,(R (R Z7544 u24 24) u88 88),Z962⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5232,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2781,(R (R Z5976 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨Z268,Z3828,Z6970,Z268⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),Z4884,(R Z7801 u40 40),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2130,(R Z5368 u96 96),Z2130,Z2130⟩,⟨(R u113 Z2956 113),(R (R (R Z6177 u24 24) u82 82) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z455,(R Z4114 u76 76),Z7136,Z455⟩,⟨Z1350,(R (R Z4990 u76 76) u91 91),Z1350,Z1350⟩,⟨(R u46 (R u38 Z2357 38) 46),Z5531,(R u46 (R u38 Z2357 38) 46),(R u46 (R u38 Z2357 38) 46)⟩,⟨(R u108 Z3109 108),(R (R Z6366 u24 24) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u46 Z689 46),Z4362,(R (R Z7308 u24 24) u88 88),(R u46 Z689 46)⟩,⟨Z1512,Z5113,Z1512,Z1512⟩,⟨(R u49 Z2595 49),(R Z5703 u112 112),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3265 63),Z6536,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R (R (R Z6799 u24 24) u40 40) u88 88),(R u65 Z116 65)⟩,⟨Z990,(R (R Z4740 u76 76) u96 96),(R (R Z7581 u40 40) u94 94),Z990⟩,⟨(R Z1922 u102 102),(R Z5261 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2814 63),Z6022,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3868,Z7000,(R u15 Z305 15)⟩,⟨Z1241,(R Z4914 u76 76),Z1241,Z1241⟩,⟨(R Z2160 u44 44),(R Z5413 u112 112),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2992,(R Z6204 u82 82),Z2992,Z2992⟩⟩,⟨⟨Z492,Z4158,(R Z7185 u82 82),Z492⟩,⟨Z1403,(R Z5039 u76 76),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5577 u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3154 127),(R (R Z6394 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4440 u91 91),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5143 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2647,(R (R Z5743 u96 96) u112 112),Z2647,Z2647⟩,⟨Z3320,(R Z6575 u40 40),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z173,Z3677,Z6842,Z173⟩,⟨Z1052,Z4777,(R Z7660 u40 40),Z1052⟩,⟨Z2004,(R Z5307 u112 112),Z2004,Z2004⟩,⟨(R Z2880 u40 40),Z6064,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z353,(R Z3998 u91 91),Z7058,Z353⟩,⟨Z1289,(R Z4938 u76 76),Z1289,Z1289⟩,⟨(R u108 Z2217 108),(R Z5457 u96 96),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3012,(R Z6252 u94 94),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z531 15),(R Z4239 u112 112),(R Z7215 u82 82),(R u15 Z531 15)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z5065,(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨(R u113 Z2528 113),(R (R (R Z5604 u91 91) u96 96) u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3208,Z6438,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z760 15),(R Z4498 u112 112),(R (R Z7493 u24 24) u88 88),(R u15 Z760 15)⟩,⟨Z1712,Z5186,Z1712,Z1712⟩,⟨(R u100 Z2685 100),Z5846,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3417,(R Z6642 u40 40),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3436,(R Z6652 u40 40),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),Z4512,(R (R Z7502 u24 24) u88 88),(R u15 Z765 15)⟩,⟨(R Z1763 u102 102),Z5191,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u100 Z2690 100),Z5851,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u100 Z183 100),Z3699,(R Z6863 u40 40),(R u100 Z183 100)⟩,⟨Z1064,Z4785,Z7677,Z1064⟩,⟨Z2015,Z5312,Z2015,Z2015⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6076 u40 40),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4032,(R (R (R Z7084 u24 24) u88 88) u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1294,(R Z4949 u76 76),Z1294,Z1294⟩,⟨Z2235,(R Z5484 u112 112),Z2235,Z2235⟩,⟨Z3017,Z6272,Z3017,Z3017⟩⟩,⟨⟨Z576,Z4254,(R Z7226 u82 82),Z576⟩,⟨Z1452,Z5070,Z1452,Z1452⟩,⟨(R u113 Z2533 113),(R Z5633 u91 91),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R (R Z3227 u94 94) u110 110),(R Z6450 u94 94),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,(R (R Z6734 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z888,Z4656,(R (R Z7522 u24 24) u88 88),Z888⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5215,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2739 113),Z5943,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3764,(R (R Z6932 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z1096,(R Z4833 u91 91),(R Z7741 u40 40),Z1096⟩,⟨Z2104,(R Z5350 u91 91),Z2104,Z2104⟩,⟨(R u49 Z2921 49),Z6134,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4078 u76 76) u96 96),(R Z7111 u40 40),(R u1 Z420 1)⟩,⟨Z1317,(R (R Z4975 u76 76) u112 112),Z1317,Z1317⟩,⟨(R Z2344 u110 110),(R Z5514 u91 91),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3094 u44 44),(R (R Z6352 u24 24) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z657 79),Z4322,(R (R Z7265 u40 40) u82 82),(R u79 Z657 79)⟩,⟨Z1501,(R Z5091 u96 96),Z1501,Z1501⟩,⟨(R u49 Z2549 49),(R (R Z5659 u96 96) u112 112),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3252 127),(R Z6495 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,Z6767,(R u65 Z66 65)⟩,⟨(R Z969 u91 91),(R Z4716 u112 112),(R (R (R Z7551 u24 24) u40 40) u88 88),(R Z969 u91 91)⟩,⟨Z1871,(R Z5240 u91 91),Z1871,Z1871⟩,⟨Z2794,(R Z5988 u94 94),Z2794,Z2794⟩⟩,⟨⟨Z285,Z3842,Z6979,Z285⟩,⟨(R Z1153 u24 24),Z4896,Z7841,(R Z1153 u24 24)⟩,⟨Z2136,Z5390,Z2136,Z2136⟩,⟨Z2972,(R Z6184 u82 82),Z2972,Z2972⟩⟩,⟨⟨Z471,Z4122,Z7150,Z471⟩,⟨Z1366,(R Z5000 u76 76),Z1366,Z1366⟩,⟨(R u46 (R u38 Z2362 38) 46),(R Z5539 u96 96),(R u46 (R u38 Z2362 38) 46),(R u46 (R u38 Z2362 38) 46)⟩,⟨(R u108 Z3114 108),(R (R Z6372 u24 24) u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z708,Z4404,(R (R Z7317 u24 24) u88 88),Z708⟩,⟨Z1517,(R Z5125 u91 91),Z1517,Z1517⟩,⟨(R u49 Z2610 49),(R Z5730 u96 96),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3270 63),Z6546,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,Z6817,(R u65 Z128 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4750 u76 76),Z7611,(R (R Z1017 u82 82) u88 88)⟩,⟨(R u46 (R u38 Z1932 38) 46),(R Z5266 u96 96),(R u46 (R u38 Z1932 38) 46),(R u46 (R u38 Z1932 38) 46)⟩,⟨(R u127 Z2837 127),(R Z6036 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3881,Z7015,(R u15 Z320 15)⟩,⟨Z1260,(R Z4921 u76 76),Z1260,Z1260⟩,⟨Z2171,Z5419,Z2171,Z2171⟩,⟨Z3001,(R Z6222 u82 82),Z3001,Z3001⟩⟩,⟨⟨Z505,Z4182,(R (R (R Z7202 u24 24) u82 82) u88 88),Z505⟩,⟨Z1408,(R (R Z5051 u76 76) u112 112),Z1408,Z1408⟩,⟨(R u49 Z2509 49),(R Z5583 u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3166 127),Z6402,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4456 u91 91) u112 112),(R (R Z7409 u24 24) u88 88),(R u79 Z744 79)⟩,⟨(R Z1630 u24 24),(R Z5168 u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2670 u36 36),(R Z5750 u96 96),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3352,Z6596,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,Z6703,(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R (R Z4538 u96 96) u112 112),(R (R Z7506 u24 24) u88 88),(R u79 Z786 79)⟩,⟨(R Z1787 u36 36),(R Z5195 u91 91),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2695,(R Z5863 u112 112),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z201 1),Z3716,(R Z6884 u82 82),(R u1 Z201 1)⟩,⟨Z1074,Z4797,(R Z7695 u94 94),Z1074⟩,⟨Z2027,(R Z5327 u91 91),Z2027,Z2027⟩,⟨Z2897,Z6096,Z2897,Z2897⟩⟩,⟨⟨Z392,Z4042,(R (R Z7089 u24 24) u88 88),Z392⟩,⟨Z1298,(R (R Z4953 u76 76) u91 91),Z1298,Z1298⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5491,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3037 63),(R (R Z6295 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4270 u96 96),(R Z7235 u82 82),(R Z589 u44 44)⟩,⟨Z1465,(R Z5075 u91 91),Z1465,Z1465⟩,⟨(R u113 Z2537 113),(R Z5637 u91 91),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3233 63),Z6456,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3531,Z6747,(R u1 Z37 1)⟩,⟨Z934,Z4664,(R (R Z7528 u24 24) u88 88),Z934⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5222 u91 91),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2750,(R Z5962 u82 82),Z2750,Z2750⟩⟩,⟨⟨Z250,Z3774,(R (R Z6950 u24 24) u88 88),Z250⟩,⟨(R Z1102 u24 24),(R Z4852 u96 96),(R Z7752 u40 40),(R Z1102 u24 24)⟩,⟨Z2109,Z5356,Z2109,Z2109⟩,⟨(R u113 Z2940 113),(R Z6143 u40 40),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4098 u76 76),(R Z7127 u94 94),(R u65 Z440 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z4979 u76 76) u91 91),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u46 (R u38 Z2350 38) 46),(R Z5520 u91 91),(R u46 (R u38 Z2350 38) 46),(R u46 (R u38 Z2350 38) 46)⟩,⟨Z3099,(R (R (R Z6358 u24 24) u88 88) u94 94),Z3099,Z3099⟩⟩,⟨⟨Z669,Z4350,(R (R Z7277 u40 40) u82 82),Z669⟩,⟨Z1505,(R Z5102 u91 91),Z1505,Z1505⟩,⟨(R u113 Z2569 113),Z5686,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3257 127),(R (R Z6508 u40 40) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z88,Z3585,(R (R Z6779 u24 24) u88 88),Z88⟩,⟨Z974,Z4724,(R (R Z7565 u24 24) u88 88),Z974⟩,⟨Z1885,(R Z5246 u91 91),Z1885,Z1885⟩,⟨(R Z2802 u102 102),Z5996,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R Z295 u102 102),Z3854,(R Z6990 u94 94),(R Z295 u102 102)⟩,⟨(R Z1176 u88 88),(R Z4905 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2144,Z5401,Z2144,Z2144⟩,⟨Z2981,(R (R Z6192 u82 82) u94 94),Z2981,Z2981⟩⟩,⟨⟨Z480,Z4134,Z7160,Z480⟩,⟨Z1396,(R (R (R Z5008 u76 76) u96 96) u112 112),Z1396,Z1396⟩,⟨(R u46 (R u38 Z2366 38) 46),Z5564,(R u46 (R u38 Z2366 38) 46),(R u46 (R u38 Z2366 38) 46)⟩,⟨Z3119,(R (R (R Z6376 u24 24) u40 40) u88 88),Z3119,Z3119⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),Z4414,(R (R Z7346 u40 40) u94 94),(R (R Z721 u94 94) u110 110)⟩,⟨Z1525,Z5131,Z1525,Z1525⟩,⟨(R u113 Z2624 113),(R (R Z5734 u96 96) u112 112),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3274 63),Z6563,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z141,Z3641,Z6826,Z141⟩,⟨(R Z1021 u88 88),Z4754,(R Z7640 u94 94),(R Z1021 u88 88)⟩,⟨(R u46 (R u38 Z1942 38) 46),(R Z5294 u112 112),(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨(R u127 Z2847 127),(R (R Z6047 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z3958 u112 112),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u79 Z335 79)⟩,⟨Z1280,(R (R Z4926 u76 76) u96 96),Z1280,Z1280⟩,⟨(R u108 Z2178 108),Z5429,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3005,(R Z6230 u82 82),Z3005,Z3005⟩⟩,⟨⟨(R Z509 u76 76),Z4190,(R (R (R Z7206 u24 24) u82 82) u88 88),(R Z509 u76 76)⟩,⟨Z1412,(R Z5055 u76 76),Z1412,Z1412⟩,⟨(R u49 Z2516 49),(R Z5591 u91 91),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3186,Z6410,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z749 79),(R Z4464 u91 91),(R Z7446 u40 40),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5175,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2678,(R Z5819 u112 112),Z2678,Z2678⟩,⟨Z3392,(R Z6603 u40 40),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,Z6713,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4546 u96 96),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1797 100),Z5201,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2717 49),(R Z5869 u112 112),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3724,Z6899,(R u1 Z213 1)⟩,⟨Z1082,Z4819,(R Z7710 u94 94),Z1082⟩,⟨(R u100 Z2063 100),Z5335,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R Z2908 u88 88),Z6110,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4058 u76 76),(R Z7096 u94 94),(R Z402 u88 88)⟩,⟨Z1302,(R (R Z4962 u76 76) u112 112),Z1302,Z1302⟩,⟨(R u46 Z2300 46),Z5502,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u127 Z3056 127),Z6310,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4294,(R (R (R Z7241 u40 40) u82 82) u94 94),(R u15 Z621 15)⟩,⟨Z1491,Z5081,Z1491,Z1491⟩,⟨Z2541,(R (R Z5648 u91 91) u112 112),Z2541,Z2541⟩,⟨(R u63 Z3238 63),(R Z6466 u40 40),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3540,(R Z6752 u82 82),(R u1 Z41 1)⟩,⟨Z949,Z4684,(R (R Z7536 u24 24) u88 88),Z949⟩,⟨(R u100 Z1856 100),Z5229,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2768,Z5970,Z2768,Z2768⟩⟩,⟨⟨(R u38 Z262 38),Z3800,(R (R Z6957 u24 24) u88 88),(R u38 Z262 38)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4856 u96 96),Z7768,(R (R Z1125 u82 82) u88 88)⟩,⟨Z2121,(R Z5365 u96 96),Z2121,Z2121⟩,⟨(R u113 Z2952 113),Z6166,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4108 u76 76) u112 112),Z7131,(R u65 Z449 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R (R Z4987 u76 76) u91 91) u112 112),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u46 Z2354 46),(R Z5528 u112 112),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3106,(R (R Z6362 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u46 Z681 46),(R Z4356 u112 112),(R Z7292 u82 82),(R u46 Z681 46)⟩,⟨Z1509,Z5110,Z1509,Z1509⟩,⟨(R u113 Z2575 113),Z5692,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3261 127),(R Z6530 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R (R Z6794 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z984,(R Z4734 u76 76),Z7577,Z984⟩,⟨(R Z1918 u102 102),Z5256,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,(R Z6004 u40 40),Z2806,Z2806⟩⟩,⟨⟨(R Z299 u102 102),Z3863,(R Z6994 u40 40),(R Z299 u102 102)⟩,⟨Z1181,(R Z4909 u76 76),Z1181,Z1181⟩,⟨(R u46 Z2154 46),(R Z5408 u112 112),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2989,(R Z6200 u82 82),Z2989,Z2989⟩⟩,⟨⟨Z484,Z4142,(R Z7176 u82 82),Z484⟩,⟨Z1400,(R Z5034 u76 76),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5570,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3151 127),(R (R Z6390 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4422 u91 91),(R Z7380 u40 40),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5137,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z5739 u96 96) u112 112),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R (R Z3316 u96 96) u112 112),Z6570,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3651,(R Z6837 u94 94),(R Z165 u36 36)⟩,⟨Z1046,Z4770,Z7646,Z1046⟩,⟨Z1977,Z5302,Z1977,Z1977⟩,⟨Z2855,(R Z6058 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z344 79),Z3986,(R (R Z7046 u40 40) u82 82),(R u79 Z344 79)⟩,⟨Z1286,(R Z4934 u76 76),Z1286,Z1286⟩,⟨Z2203,(R Z5441 u91 91),Z2203,Z2203⟩,⟨Z3009,(R (R Z6240 u24 24) u88 88),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z517 15),Z4228,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u15 Z517 15)⟩,⟨Z1435,(R Z5060 u91 91),Z1435,Z1435⟩,⟨(R u113 Z2525 113),(R (R Z5600 u91 91) u96 96),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u46 Z3196 46),Z6418,(R u46 Z3196 46),(R u46 Z3196 46)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4472 u96 96),(R (R Z7489 u24 24) u88 88),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5183 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2682,(R Z5839 u112 112),Z2682,Z2682⟩,⟨Z3399,Z6624,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,Z6721,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4628,(R (R (R Z7516 u24 24) u88 88) u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1808,Z5207,Z1808,Z1808⟩,⟨(R u113 Z2731 113),(R Z5886 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R Z6907 u82 82),(R u65 Z227 65)⟩,⟨Z1086,Z4824,(R (R Z7717 u40 40) u94 94),Z1086⟩,⟨Z2083,Z5339,Z2083,Z2083⟩,⟨Z2912,Z6118,Z2912,Z2912⟩⟩,⟨⟨Z406,(R Z4068 u76 76),(R Z7107 u94 94),Z406⟩,⟨Z1306,(R (R Z4966 u76 76) u91 91),Z1306,Z1306⟩,⟨Z2339,Z5507,Z2339,Z2339⟩,⟨Z3073,Z6342,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z646 79),Z4306,(R Z7251 u82 82),(R u79 Z646 79)⟩,⟨(R Z1495 u94 94),Z5085,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2545 49),(R Z5652 u91 91),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3248 127),Z6482,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3557,(R (R Z6757 u40 40) u82 82),(R u1 Z45 1)⟩,⟨(R Z964 u91 91),Z4708,(R (R Z7545 u24 24) u88 88),(R Z964 u91 91)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5234,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2783,Z5978,Z2783,Z2783⟩⟩,⟨⟨Z275,Z3829,(R Z6971 u94 94),Z275⟩,⟨Z1129,(R Z4885 u112 112),(R Z7802 u40 40),Z1129⟩,⟨Z2131,(R (R Z5369 u96 96) u112 112),Z2131,Z2131⟩,⟨(R u113 Z2958 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z459,(R Z4116 u76 76),Z7139,Z459⟩,⟨Z1355,(R (R Z4991 u76 76) u96 96),Z1355,Z1355⟩,⟨(R u46 Z2358 46),(R Z5534 u96 96),(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3110,(R (R Z6367 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u46 Z690 46),Z4366,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u46 Z690 46)⟩,⟨Z1513,Z5114,Z1513,Z1513⟩,⟨(R u49 Z2596 49),(R Z5704 u112 112),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3266 63),Z6538,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,(R (R Z6803 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z1004,(R Z4744 u76 76),(R Z7587 u94 94),Z1004⟩,⟨Z1923,(R Z5262 u96 96),Z1923,Z1923⟩,⟨(R u63 Z2815 63),Z6024,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3874,(R Z7009 u40 40),(R u15 Z308 15)⟩,⟨Z1242,(R (R Z4917 u76 76) u112 112),Z1242,Z1242⟩,⟨(R u108 Z2164 108),(R Z5414 u112 112),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2994,(R (R Z6206 u40 40) u82 82),Z2994,Z2994⟩⟩,⟨⟨Z495,Z4170,(R Z7187 u82 82),Z495⟩,⟨Z1404,(R Z5040 u76 76),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5579,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3162 127),(R (R Z6395 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4444 u91 91),(R (R Z7401 u24 24) u88 88),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5144 u96 96) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2656,(R Z5746 u96 96),Z2656,Z2656⟩,⟨Z3324,(R Z6576 u40 40),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3680,Z6846,(R u100 Z174 100)⟩,⟨Z1053,Z4779,(R Z7667 u40 40),Z1053⟩,⟨Z2006,(R Z5308 u112 112),Z2006,Z2006⟩,⟨(R Z2881 u24 24),Z6066,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z374 u24 24),Z4002,Z7062,(R Z374 u24 24)⟩,⟨Z1290,(R (R Z4939 u76 76) u91 91),Z1290,Z1290⟩,⟨(R u108 Z2218 108),(R (R Z5460 u96 96) u112 112),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3013,Z6256,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z551 79),(R Z4240 u112 112),(R (R Z7216 u82 82) u94 94),(R u79 Z551 79)⟩,⟨(R (R Z1444 u76 76) u91 91),Z5066,(R (R Z1444 u76 76) u91 91),(R (R Z1444 u76 76) u91 91)⟩,⟨(R u113 Z2529 113),(R (R Z5605 u91 91) u96 96),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3214,Z6442,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z761 15),(R Z4500 u112 112),(R (R (R Z7494 u24 24) u40 40) u88 88),(R u15 Z761 15)⟩,⟨(R u38 Z1729 38),(R Z5187 u112 112),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2686,(R Z5847 u112 112),Z2686,Z2686⟩,⟨Z3418,(R Z6643 u40 40),Z3418,Z3418⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37485 ok37485)
