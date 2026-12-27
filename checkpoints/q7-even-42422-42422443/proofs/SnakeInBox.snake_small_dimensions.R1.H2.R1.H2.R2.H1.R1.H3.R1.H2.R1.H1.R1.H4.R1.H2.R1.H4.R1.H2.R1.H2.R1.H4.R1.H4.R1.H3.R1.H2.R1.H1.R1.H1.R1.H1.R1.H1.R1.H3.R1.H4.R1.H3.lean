import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s18982 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116985074618056744) (lf 57349) (lf 57349)) (node (lf 11544125578) (lf 1004406082405629994) (lf 11544125578) (lf 11544125578)) (node (lf 119861130461395) (lf 103365233573926) (lf 119861130461395) (lf 119861130461395)) (lf 3326247)) (node (node (lf 13624369291) (lf 900814488306450476) (lf 13624369291) (lf 13624369291)) (node (lf 101717107957927) (lf 122609640308818) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890977949) (lf 846777892263657528) (lf 123709890977949) (lf 123709890977949)) (lf 3285391)) (node (node (lf 117108525670533) (lf 102262098051124) (lf 117108525670533) (lf 117108525670533)) (node (lf 68723839311925) (lf 909801898767892488) (lf 68723839311925) (lf 68723839311925)) (node (lf 7584194665) (lf 108858899480644) (lf 7584194665) (lf 7584194665)) (lf 954842293356625936)) (node (node (lf 8117414157133615890572) (lf 981894677446475848) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13826089098) (lf 7674593213570546450452) (lf 13826089098) (lf 13826089098)) (lf 1007735) (lf 774704900902060060))) (node (node (node (lf 9463472261) (lf 92366493450280) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 14966784056) (lf 3154468903) (lf 3154468903)) (node (lf 12544308438262509764628) (lf 91267250618406) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3506497)) (node (node (lf 774704907479523466) (lf 8265096202707324796972) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 66524279136309) (lf 14966227052) (lf 66524279136309) (lf 66524279136309)) (node (lf 778331) (lf 8117477220718175928376) (lf 778331) (lf 778331)) (lf 3391869)) (node (node (lf 31337759285257) (lf 1008922871206674484) (lf 31337759285257) (lf 31337759285257)) (node (lf 532543) (lf 666609717644263436) (lf 532543) (lf 532543)) (node (lf 13724936101522781667380) (lf 852036) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 1116985074618007576)) (node (node (lf 1237135) (lf 1135026961187209306) (lf 1237135) (lf 1237135)) (node (lf 6241787917) (lf 101165002326036) (lf 6241787917) (lf 6241787917)) (lf 1958111) (lf 900805692213329948))) (node (node (node (lf 13355835527) (lf 1008898683024703528) (lf 13355835527) (lf 13355835527)) (node (lf 7583670289) (lf 122608163913788) (lf 7583670289) (lf 7583670289)) (node (lf 51133398278219) (lf 11409063978) (lf 51133398278219) (lf 51133398278219)) (lf 3162451)) (node (node (lf 114908697059465) (lf 7516618798) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524279021593) (lf 765686708007419912) (lf 66524279021593) (lf 66524279021593)) (node (lf 9445746397716005126304) (lf 101162855235640) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 6198808649475800924176)) (node (node (lf 14698111123) (lf 1135009369000771642) (lf 14698111123) (lf 14698111123)) (node (lf 98531217785703672605851654) (lf 828739304229896204) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13872528070710259417144) (lf 990902975944425546) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 4295393304)) (node (node (lf 352291) (lf 122604674252808) (lf 352291) (lf 352291)) (node (lf 113813078204559) (lf 81371108769812) (lf 113813078204559) (lf 113813078204559)) (lf 17249018081) (lf 85769423683612))) (node (node (node (lf 756683911430455428) (lf 94562295382060) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 33538930286643) (lf 122608835002438) (lf 33538930286643) (lf 33538930286643)) (node (lf 6241869909) (lf 8117414167024857743410) (lf 6241869909) (lf 6241869909)) (lf 3408225)) (node (node (lf 10403094675) (lf 113257214492718) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 103363220307976) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181262891) (lf 909830486607085628) (lf 7181262891) (lf 7181262891)) (lf 8264916043329066860560)) (node (node (lf 86322065875085) (lf 1135030259721961536) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120437257) (lf 8117477196528920117260) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727329366077) (lf 14764834908) (lf 68727329366077) (lf 68727329366077)) (lf 109958679560216)) (node (node (lf 2751782921) (lf 1004400583371014164) (lf 2751782921) (lf 2751782921)) (node (lf 62128917192721) (lf 990873289130475540) (lf 62128917192721) (lf 62128917192721)) (lf 3326229) (lf 9298167905236374257692)))) (node (node (node (node (lf 1106053) (lf 900812289283096616) (lf 1106053) (lf 1106053)) (node (lf 4094009387) (lf 14966669354) (lf 4094009387) (lf 4094009387)) (node (lf 119861130453138) (lf 11140628518) (lf 119861130453138) (lf 119861130453138)) (lf 3244337)) (node (node (lf 1946296333) (lf 981879282807078956) (lf 1946296333) (lf 1946296333)) (node (lf 135802102669463) (lf 1564776) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103322218709) (lf 936849882932084792) (lf 139103322218709) (lf 139103322218709)) (lf 3178869)) (node (node (lf 954848892909928580) (lf 116553870213172) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33538661785629) (lf 945830696323792904) (lf 33538661785629) (lf 33538661785629)) (node (lf 7584161873) (lf 111057654333508) (lf 7584161873) (lf 7584161873)) (lf 774704900767711256)) (node (node (lf 221207) (lf 1135017065582559304) (lf 221207) (lf 221207)) (node (lf 7315529803) (lf 747678909788897300) (lf 7315529803) (lf 7315529803)) (lf 2105595) (lf 7379472334386467536924))) (node (node (node (lf 1155205) (lf 7896107275837910876200) (lf 1155205) (lf 1155205)) (node (lf 7583686701) (lf 122607895478328) (lf 7583686701) (lf 7583686701)) (node (lf 14295908500) (lf 828755794488393770) (lf 14295908500) (lf 14295908500)) (lf 3195205)) (node (node (lf 5301723147) (lf 981879284283686956) (lf 5301723147) (lf 5301723147)) (node (lf 31339772715033) (lf 630578721601978376) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827035) (lf 114361557975096) (lf 1827035) (lf 1827035)) (lf 3383707)) (node (node (lf 10330428896601853558792) (lf 1135030259721961524) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564855) (lf 747674511205515276) (lf 1564855) (lf 1564855)) (node (lf 8121147479) (lf 120953527566404) (lf 8121147479) (lf 8121147479)) (lf 94562295316504)) (node (node (lf 8191210140627507527822) (lf 12818677855) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315431437) (lf 846758098370002964) (lf 7315431437) (lf 7315431437)) (lf 8658067577) (lf 1134992876326256668))) (node (node (node (lf 1122313) (lf 9298275998224501112872) (lf 1122313) (lf 1122313)) (node (lf 7583834129) (lf 778308) (lf 7583834129) (lf 7583834129)) (node (lf 138003542139091) (lf 909820590465564714) (lf 138003542139091) (lf 138003542139091)) (lf 3539285)) (node (node (lf 114909770817673) (lf 102262098051118) (lf 114909770817673) (lf 114909770817673)) (node (lf 136351858475176) (lf 6936777487219280986120) (lf 136351858475176) (lf 136351858475176)) (node (lf 7047274535) (lf 936852081955340348) (lf 7047274535) (lf 7047274535)) (lf 7822176171160722800656)) (node (node (lf 8043618171440365453450) (lf 109958679560256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 963883583378350214) (lf 7674692288364302270476) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 140754200477880) (lf 13959528528) (lf 140754200477880) (lf 140754200477880)) (lf 100059853537304)) (node (node (lf 1384581) (lf 860288693293219852) (lf 1384581) (lf 1384581)) (node (lf 8781650092016033906830) (lf 909808495837659156) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3195139) (lf 7896107269240841109532))) (node (node (node (lf 900812294115631236) (lf 981879282806980652) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 64325524299827) (lf 111057922941002) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725718605853) (lf 108863597101106) (lf 68725718605853) (lf 68725718605853)) (lf 3514795)) (node (node (lf 14161207443) (lf 1135023662652096558) (lf 14161207443) (lf 14161207443)) (node (lf 1548349) (lf 846751504521461768) (lf 1548349) (lf 1548349)) (node (lf 68727060930605) (lf 936852084371357756) (lf 68727060930605) (lf 68727060930605)) (lf 79168327237648)) (node (node (lf 121506572230797) (lf 7822347338732888768584) (lf 121506572230797) (lf 121506572230797)) (node (lf 114912455614601) (lf 8117504218126684389388) (lf 114912455614601) (lf 114912455614601)) (node (lf 114852675792889672658288700) (lf 950380) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 136347495825432)) (node (node (lf 7046897705) (lf 1004413777510744084) (lf 7046897705) (lf 7046897705)) (node (lf 123159329751240) (lf 81371645968404) (lf 123159329751240) (lf 123159329751240)) (lf 3490073) (lf 6862963506918730334248)))) (node (node (node (node (lf 1204359) (lf 819747495453573160) (lf 1204359) (lf 1204359)) (node (lf 59926403964941) (lf 122607492431922) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995624981) (lf 114360350015526) (lf 51132995624981) (lf 51132995624981)) (lf 3424567)) (node (node (lf 95117487743115) (lf 1135001672419377196) (lf 95117487743115) (lf 95117487743115)) (node (lf 9076653869361651925158) (lf 884831) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232520916) (lf 101162049634360) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3408249)) (node (node (lf 5838675991) (lf 136347495432244) (lf 5838675991) (lf 5838675991)) (node (lf 103916399599773) (lf 74774576168968) (lf 103916399599773) (lf 103916399599773)) (node (lf 8255332403) (lf 990906273405468740) (lf 8255332403) (lf 8255332403)) (lf 92362064068632)) (node (node (lf 1319063) (lf 1117005965339525198) (lf 1319063) (lf 1319063)) (node (lf 5033730061) (lf 8117333085738890510356) (lf 5033730061) (lf 5033730061)) (lf 2105535) (lf 9297933718055750565916))) (node (node (node (lf 4764803079) (lf 8265069178910537269288) (lf 4764803079) (lf 4764803079)) (node (lf 4362461201) (lf 1004413780195098684) (lf 4362461201) (lf 4362461201)) (node (lf 12618104422856248672278) (lf 846770192997908522) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162439)) (node (node (lf 9731956871) (lf 1116987273641852972) (lf 9731956871) (lf 9731956871)) (node (lf 35737953542169) (lf 7305577260705321746440) (lf 35737953542169) (lf 35737953542169)) (node (lf 12987084341976450695248) (lf 115461069619256) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 756690503801831452)) (node (node (lf 3959660571) (lf 1116992771199598646) (lf 3959660571) (lf 3959660571)) (node (lf 581699) (lf 6936777489418304241676) (lf 581699) (lf 581699)) (node (lf 16577650871) (lf 7785513028) (lf 16577650871) (lf 16577650871)) (lf 94565516541976)) (node (node (lf 6509830173) (lf 1004406080123928584) (lf 6509830173) (lf 6509830173)) (node (lf 44535523106831) (lf 846758101054357524) (lf 44535523106831) (lf 44535523106831)) (lf 8658034801) (lf 837755300114546716))) (node (node (node (lf 79791760605869319544422404) (lf 94562295332908) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 92487031301390908245950482) (lf 12818677828) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120410684874907) (lf 11409391658) (lf 120410684874907) (lf 120410684874907)) (lf 3359067)) (node (node (lf 936836693155233932) (lf 117653516058670) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 94905178124558541550665754) (lf 828737102790721544) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 62129454243913) (lf 103361341325372) (lf 62129454243913) (lf 62129454243913)) (lf 9297915697060171284496)) (node (node (lf 51131384569877) (lf 981901273039798336) (lf 51131384569877) (lf 51131384569877)) (node (lf 1646665) (lf 936825693676273676) (lf 1646665) (lf 1646665)) (node (lf 8389615707) (lf 114356994768976) (lf 8389615707) (lf 8389615707)) (lf 109955995140120)) (node (node (lf 88859811120682653817520134) (lf 891817738975625228) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7583965263) (lf 115458653700116) (lf 7583965263) (lf 7583965263)) (lf 3350935) (lf 8043735265026314502172))) (node (node (node (lf 5033517067) (lf 819749697698054188) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864341) (lf 13959422032) (lf 64325255864341) (lf 64325255864341)) (node (lf 8389402717) (lf 936846586813218866) (lf 8389402717) (lf 8389402717)) (lf 3260771)) (node (node (lf 1220629) (lf 138546787516462) (lf 1220629) (lf 1220629)) (node (lf 68723839311931) (lf 9127362568) (lf 68723839311931) (lf 68723839311931)) (node (lf 1957999) (lf 990895279094595644) (lf 1957999) (lf 1957999)) (lf 1116971880478523408)) (node (node (lf 121506572181645) (lf 8265096218100487585864) (lf 121506572181645) (lf 121506572181645)) (node (lf 114362699792520) (lf 9396092940) (lf 114362699792520) (lf 114362699792520)) (node (lf 141304224522429) (lf 7785513064) (lf 141304224522429) (lf 141304224522429)) (lf 756690503600504860)) (node (node (lf 11342766217) (lf 1004423673115541524) (lf 11342766217) (lf 11342766217)) (node (lf 1728595) (lf 801732000385220646) (lf 1728595) (lf 1728595)) (lf 3490077) (lf 9297933724652820332584)))) (node (node (node (node (lf 872488965) (lf 900812289283194920) (lf 872488965) (lf 872488965)) (node (lf 12684992683) (lf 122607492825138) (lf 12684992683) (lf 12684992683)) (node (lf 64327672045637) (lf 945847188998209574) (lf 64327672045637) (lf 64327672045637)) (lf 3350935)) (node (node (lf 95118293082253) (lf 9298059827641410191404) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515577) (lf 1826932) (lf 1515577) (lf 1515577)) (node (lf 1135028616763703452) (lf 108863999754296) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3506553)) (node (node (lf 12282159239) (lf 109958679560244) (lf 12282159239) (lf 12282159239)) (node (lf 103916332482716) (lf 666609715228344332) (lf 103916332482716) (lf 103916332482716)) (node (lf 68727597867061) (lf 990907372917112900) (lf 68727597867061) (lf 68727597867061)) (lf 900812289282998296)) (node (node (lf 1269911) (lf 9298167936022699835476) (lf 1269911) (lf 1269911)) (node (lf 6241787973) (lf 7674647256766074994708) (lf 6241787973) (lf 6241787973)) (lf 2056383) (lf 1008892084880785436))) (node (node (node (lf 10134560903) (lf 963862686750916648) (lf 10134560903) (lf 10134560903)) (node (lf 3020234769) (lf 1004423675799896124) (lf 3020234769) (lf 3020234769)) (node (lf 1108007568553951382) (lf 8117414162626811232298) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3391821)) (node (node (lf 5435957261) (lf 4295393326) (lf 5435957261) (lf 5435957261)) (node (lf 66524279119897) (lf 666607519426314248) (lf 66524279119897) (lf 66524279119897)) (node (lf 12987084341976450596896) (lf 12348915768) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 4496818228)) (node (node (lf 10537361547) (lf 963872580610555962) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 7453313345080875483148) (lf 1630279) (lf 1630279)) (node (lf 66528306077753) (lf 936859780147445834) (lf 66528306077753) (lf 66528306077753)) (lf 4295344152)) (node (node (lf 10805813393) (lf 9127583752) (lf 10805813393) (lf 10805813393)) (node (lf 131405666967755) (lf 945837291111743508) (lf 131405666967755) (lf 131405666967755)) (lf 8657969217) (lf 954848888547180572))) (node (node (node (lf 110510650499207) (lf 94565516558380) (lf 110510650499207) (lf 110510650499207)) (node (lf 12483739827) (lf 13289119814) (lf 12483739827) (lf 12483739827)) (node (lf 9224371956382669815962) (lf 6936804531906789441586) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490139)) (node (node (lf 3422724115) (lf 138546787123246) (lf 3422724115) (lf 3422724115)) (node (lf 138001394393267) (lf 828737106011947016) (lf 138001394393267) (lf 138001394393267)) (node (lf 66527500509225) (lf 891816087292264508) (lf 66527500509225) (lf 66527500509225)) (lf 7379472327789397770256)) (node (node (lf 85837127663781805736280084) (lf 1135023662652096576) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729796874311) (lf 76973062258700) (lf 57729796874311) (lf 57729796874311)) (node (lf 16980598971) (lf 990907374527807570) (lf 16980598971) (lf 16980598971)) (lf 123151745286168)) (node (node (lf 100066833784966) (lf 1004423672578670604) (lf 100066833784966) (lf 100066833784966)) (node (lf 7584096337) (lf 9932963860) (lf 7584096337) (lf 7584096337)) (lf 3326217) (lf 8265123215508996046876))) (node (node (node (lf 13624254603) (lf 7822257251347178405932) (lf 13624254603) (lf 13624254603)) (node (lf 11363716799950966136852) (lf 14966997074) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6241820701) (lf 7674692312553558081592) (lf 6241820701) (lf 6241820701)) (lf 3211625)) (node (node (lf 46732801187861) (lf 102258876825652) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064438813) (lf 7674737322161552801800) (lf 33539064438813) (lf 33539064438813)) (node (lf 7584210991) (lf 103361878523964) (lf 7584210991) (lf 7584210991)) (lf 954842291477413904)) (node (node (lf 8117288054694580748428) (lf 8043744296414825070664) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7181393995) (lf 76973599424524) (lf 7181393995) (lf 7181393995)) (lf 139104999932092) (lf 8264898035527627112476)) (node (node (lf 90068884532266470469812234) (lf 12819152934) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020455122562727954) (lf 846767993974652966) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3162407) (lf 900812289283047464))))) (node (node (node (node (node (lf 90119) (lf 1134999473395974184) (lf 90119) (lf 90119)) (node (lf 102266125508746) (lf 105014769516586) (lf 102266125508746) (lf 102266125508746)) (node (lf 981902380739747986) (lf 8117414160427787976742) (lf 981902380739747986) (lf 981902380739747986)) (lf 3162411)) (node (node (lf 13624500363) (lf 927836086473326636) (lf 13624500363) (lf 13624500363)) (node (lf 101717107957911) (lf 14765514844) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766869) (lf 846777892800528440) (lf 139103053766869) (lf 139103053766869)) (lf 3408241)) (node (node (lf 85771907383428) (lf 1135009369000722484) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738221912093) (lf 114358336749576) (lf 35738221912093) (lf 35738221912093)) (node (lf 8657969261) (lf 936859778536783940) (lf 8657969261) (lf 8657969261)) (lf 1116971880479064080)) (node (node (lf 270363) (lf 1008916275210747976) (lf 270363) (lf 270363)) (node (lf 14631395466) (lf 7748380189865518874644) (lf 14631395466) (lf 14631395466)) (lf 1007727) (lf 774704901304713244))) (node (node (node (lf 10000343173) (lf 1116985074618204200) (lf 10000343173) (lf 10000343173)) (node (lf 3154485289) (lf 1004423675531460664) (lf 3154485289) (lf 3154485289)) (node (lf 121510330785941) (lf 97867943788586) (lf 121510330785941) (lf 121510330785941)) (lf 3522881)) (node (node (lf 774704907278172292) (lf 954857686519414828) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737953558569) (lf 5460866824533992112136) (lf 35737953558569) (lf 35737953558569)) (node (lf 778327) (lf 909828286778523704) (lf 778327) (lf 778327)) (lf 3416479)) (node (node (lf 84626873552489231146975240) (lf 116555749425204) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516155) (lf 666609717912698892) (lf 516155) (lf 516155)) (node (lf 13724936103172250435636) (lf 884804) (lf 13724936103172250435636) (lf 13724936103172250435636)) (lf 1134999473395925016)) (node (node (lf 1826967) (lf 1135030259722092640) (lf 1826967) (lf 1826967)) (node (lf 7315529741) (lf 8117396136133673811988) (lf 7315529741) (lf 7315529741)) (lf 1958079) (lf 954848888547082268))) (node (node (node (lf 11208417415) (lf 9298167911833444024360) (lf 11208417415) (lf 11208417415)) (node (lf 4362412049) (lf 111063492804676) (lf 4362412049) (lf 4362412049)) (node (lf 104576584825608357357961242) (lf 93465468239914) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195219)) (node (node (lf 88520417976457) (lf 136347495333934) (lf 88520417976457) (lf 88520417976457)) (node (lf 136901614297257) (lf 7674611221371986198536) (lf 136901614297257) (lf 136901614297257)) (node (lf 1153045214564843680) (lf 101162855268408) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 6346436645261274316816)) (node (node (lf 12550627467) (lf 1135009369001164858) (lf 12550627467) (lf 12550627467)) (node (lf 118211393167559) (lf 828739304498331660) (lf 118211393167559) (lf 118211393167559)) (node (lf 13872528070710125199416) (lf 111057923014730) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 109955995041816)) (node (node (lf 417827) (lf 860268902083624972) (lf 417827) (lf 417827)) (node (lf 8191291231262545068174) (lf 81371645640724) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 141304157634784) (lf 1116978477548437532))) (node (node (node (lf 900799099506311300) (lf 900814488306352172) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339638579221) (lf 13557555274) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398294557) (lf 846774593728774194) (lf 51133398294557) (lf 51133398294557)) (lf 3440993)) (node (node (lf 12013707411) (lf 1008922871206674478) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029082) (lf 8117414143935113560072) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7584194667) (lf 114361826410556) (lf 7584194667) (lf 7584194667)) (lf 774698308261478416)) (node (node (lf 103914386186389) (lf 136347495825472) (lf 103914386186389) (lf 103914386186389)) (node (lf 57729259970569) (lf 909804097791148044) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727329235005) (lf 14764900444) (lf 68727329235005) (lf 68727329235005)) (lf 113257214492696)) (node (node (lf 7046766631) (lf 105013293121556) (lf 7046766631) (lf 7046766631)) (node (lf 114912858284177) (lf 990873289667346452) (lf 114912858284177) (lf 114912858284177)) (lf 3375385) (lf 1116978477548830748)))) (node (node (node (node (lf 1138821) (lf 954855485616848936) (lf 1138821) (lf 1138821)) (node (lf 3020251149) (lf 122606955954218) (lf 3020251149) (lf 3020251149)) (node (lf 1744981) (lf 91266713419814) (lf 1744981) (lf 1744981)) (lf 3162419)) (node (node (lf 3020136461) (lf 1008900880973955116) (lf 3020136461) (lf 3020136461)) (node (lf 100617327796375) (lf 852063) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709890928797) (lf 945857082321043512) (lf 123709890928797) (lf 123709890928797)) (lf 3277173)) (node (node (lf 116558702747780) (lf 119852807749684) (lf 116558702747780) (lf 116558702747780)) (node (lf 68723570810925) (lf 9127657480) (lf 68723570810925) (lf 68723570810925)) (node (lf 111225898279995991999184976) (lf 111057922768964) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 85766202163224)) (node (node (lf 221199) (lf 9298276015816687157320) (lf 221199) (lf 221199)) (node (lf 5436432397) (lf 6936741465019331723284) (lf 5436432397) (lf 5436432397)) (lf 2105591) (lf 7822194192156302082076))) (node (node (node (lf 1220741) (lf 8043681228427855724584) (lf 1220741) (lf 1220741)) (node (lf 4362461225) (lf 105015977476156) (lf 4362461225) (lf 4362461225)) (node (lf 120960574963860) (lf 7674674290458467172394) (lf 120960574963860) (lf 120960574963860)) (lf 3260741)) (node (node (lf 5301723143) (lf 9298140892434703007788) (lf 5301723143) (lf 5301723143)) (node (lf 66524279136297) (lf 630578721870413832) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827031) (lf 936849884542795832) (lf 1827031) (lf 1827031)) (lf 3506559)) (node (node (lf 10330428900450345598984) (lf 136347495825460) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4362575929) (lf 747674511742386188) (lf 4362575929) (lf 4362575929)) (node (lf 8121147447) (lf 120954064437316) (lf 8121147447) (lf 8121147447)) (lf 927836086473162776)) (node (node (lf 1318945) (lf 1004384089891045384) (lf 1318945) (lf 1318945)) (node (lf 7315628045) (lf 7674692292762348781588) (lf 7315628045) (lf 7315628045)) (lf 8658067569) (lf 837755296893321244))) (node (node (node (lf 40133852274697) (lf 94561490026540) (lf 40133852274697) (lf 40133852274697)) (node (lf 11216124825265393434640) (lf 1826884) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 121510733439131) (lf 114360618450986) (lf 121510733439131) (lf 121510733439131)) (lf 3359063)) (node (node (lf 720655664502898824) (lf 109955995140142) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16644513960) (lf 97865662087176) (lf 16644513960) (lf 16644513960)) (node (lf 7986798663) (lf 12617023548) (lf 7986798663) (lf 7986798663)) (lf 8043537100045640073232)) (node (node (lf 1286173) (lf 1117002666804314176) (lf 1286173) (lf 1286173)) (node (lf 113263121064070) (lf 846753702739410956) (lf 113263121064070) (lf 113263121064070)) (node (lf 16712122552) (lf 13959594064) (lf 16712122552) (lf 16712122552)) (lf 100063074762776)) (node (node (lf 11544100996) (lf 1004406080392364044) (lf 11544100996) (lf 11544100996)) (node (lf 1712209) (lf 936830093333495828) (lf 1712209) (lf 1712209)) (lf 3219847) (lf 8265042150715703230492))) (node (node (node (lf 2885787659) (lf 94565516607532) (lf 2885787659) (lf 2885787659)) (node (lf 64324987412501) (lf 122609103372362) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510321749) (lf 909824988512075826) (lf 6510321749) (lf 6510321749)) (lf 3539297)) (node (node (lf 12013756563) (lf 1135026961187029038) (lf 12013756563) (lf 12013756563)) (node (lf 35738222026805) (lf 891787497708224520) (lf 35738222026805) (lf 35738222026805)) (node (lf 7584194605) (lf 12617318460) (lf 7584194605) (lf 7584194605)) (lf 79169132544016)) (node (node (lf 103914654638221) (lf 7896134315027861192776) (lf 103914654638221) (lf 103914654638221)) (node (lf 13960290502) (lf 936825695286984716) (lf 13960290502) (lf 13960290502)) (node (lf 114852675792889672121417788) (lf 120953527664732) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 756690502392545308)) (node (node (lf 7046766601) (lf 12819005460) (lf 7046766601) (lf 7046766601)) (node (lf 114912791167120) (lf 6936741474914936373286) (lf 114912791167120) (lf 114912791167120)) (lf 3375389) (lf 774711499179786280)))) (node (node (node (node (lf 1204363) (lf 9150404808059149271080) (lf 1204363) (lf 1204363)) (node (lf 4094009357) (lf 12819251250) (lf 4094009357) (lf 4094009357)) (node (lf 64327135158341) (lf 936839988938145830) (lf 64327135158341) (lf 64327135158341)) (lf 3522871)) (node (node (lf 95118293049483) (lf 7822320301741961707564) (lf 95118293049483) (lf 95118293049483)) (node (lf 9076653869361651925142) (lf 1826924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008927827197329564) (lf 101162318069816) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3424633)) (node (node (lf 5838921751) (lf 138546787123252) (lf 5838921751) (lf 5838921751)) (node (lf 139100906021037) (lf 74774576201736) (lf 139100906021037) (lf 139100906021037)) (node (lf 7718199347) (lf 114356189265988) (lf 7718199347) (lf 7718199347)) (lf 92362466721816)) (node (node (lf 1319055) (lf 1135020364117442638) (lf 1319055) (lf 1319055)) (node (lf 7315628107) (lf 765693307761541140) (lf 7315628107) (lf 7315628107)) (lf 2056439) (lf 85765397004316))) (node (node (node (lf 2617368583) (lf 927833889731887144) (lf 2617368583) (lf 2617368583)) (node (lf 7583834159) (lf 1004418178241675324) (lf 7583834159) (lf 7583834159)) (node (lf 12618104422856248573974) (lf 7453331375972059414570) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3211591)) (node (node (lf 13892722831) (lf 1135001672419770412) (lf 13892722831) (lf 13892722831)) (node (lf 66524816023605) (lf 7748299118475156291592) (lf 66524816023605) (lf 66524816023605)) (node (lf 12986944728738600452128) (lf 945857084602859576) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 94565516541987)) (node (node (lf 6107144219) (lf 900819988549009462) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 801717706734059532) (lf 680003) (lf 680003)) (node (lf 2039929) (lf 114362497499206) (lf 2039929) (lf 2039929)) (lf 1116987273641295896)) (node (node (lf 4362346521) (lf 122604673859592) (lf 4362346521) (lf 4362346521)) (node (lf 100949364644900102929465358) (lf 846758101591228436) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8658034785) (lf 9297996768450533867548))) (node (node (node (lf 79791760605869320014209030) (lf 900814488306303020) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 92487031319405306755432466) (lf 14966161476) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8191345281055680184474) (lf 11409457194) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3391835)) (node (node (lf 936836693155233928) (lf 123151745286190) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 94905178124558541550600218) (lf 7674674271766769500168) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66528037642313) (lf 103361878196284) (lf 66528037642313) (lf 66528037642313)) (lf 774698303832293392)) (node (node (lf 51131384569869) (lf 1008922871206674496) (lf 51131384569869) (lf 51131384569869)) (node (lf 44535120453701) (lf 9395798028) (lf 44535120453701) (lf 44535120453701)) (node (lf 8389615675) (lf 114356994801744) (lf 8389615675) (lf 8389615675)) (lf 113254932676632)) (node (node (lf 100616656707719) (lf 12818939916) (lf 100616656707719) (lf 100616656707719)) (node (lf 62128917192783) (lf 8117513229723985657876) (lf 62128917192783) (lf 62128917192783)) (lf 3178761) (lf 8265096193911231774748))) (node (node (node (lf 9597722763) (lf 9297978762848117375020) (lf 9597722763) (lf 9597722763)) (node (lf 64325524299797) (lf 14966980688) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510321693) (lf 11946229810) (lf 6510321693) (lf 6510321693)) (lf 3309923)) (node (node (lf 29139004497941) (lf 100059853537332) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064504365) (lf 74773770567688) (lf 33539064504365) (lf 33539064504365)) (node (lf 7584211051) (lf 990895279363031100) (lf 7584211051) (lf 7584211051)) (lf 79169132593168)) (node (node (lf 121508719730837) (lf 954873079682203720) (lf 121508719730837) (lf 121508719730837)) (node (lf 13960290440) (lf 9396125708) (lf 13960290440) (lf 13960290440)) (lf 140754468946140) (lf 7822176177757792567324)) (node (node (lf 12416524425) (lf 81371108990996) (lf 12416524425) (lf 12416524425)) (node (lf 50033618231379) (lf 6936804525309719674918) (lf 50033618231379) (lf 50033618231379)) (lf 3522845) (lf 92362466770984)))) (node (node (node (node (lf 1409359877) (lf 954855485616947240) (lf 1409359877) (lf 1409359877)) (node (lf 11611234445) (lf 105015709040696) (lf 11611234445) (lf 11611234445)) (node (lf 51132995510293) (lf 11140956198) (lf 51132995510293) (lf 51132995510293)) (lf 3408193)) (node (node (lf 6346382602072256233604) (lf 7822347323339725979692) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737953558581) (lf 120953527591004) (lf 35737953558581) (lf 35737953558581)) (node (lf 1135030266232471708) (lf 891813888269008952) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3539321)) (node (node (lf 14429642887) (lf 1135017065582231604) (lf 14429642887) (lf 14429642887)) (node (lf 138551150198956) (lf 7453151215494289850380) (lf 138551150198956) (lf 138551150198956)) (node (lf 66528305913909) (lf 115455700910148) (lf 66528305913909) (lf 66528305913909)) (lf 963862685005709336)) (node (node (lf 1269903) (lf 1135023662652325972) (lf 1269903) (lf 1269903)) (node (lf 7315529797) (lf 6936804515414115024916) (lf 7315529797) (lf 7315529797)) (lf 2023663) (lf 85769423536156))) (node (node (node (lf 11208302727) (lf 9298122875837170237480) (lf 11208302727) (lf 11208302727)) (node (lf 7583670313) (lf 103361341284412) (lf 7583670313) (lf 7583670313)) (node (lf 1108007568553853078) (lf 846770195413827626) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3359055)) (node (node (lf 5435957257) (lf 109955995041838) (lf 5435957257) (lf 5435957257)) (node (lf 35737953443865) (lf 6936723444023752441864) (lf 35737953443865) (lf 35737953443865)) (node (lf 141302345474257) (lf 12348981304) (lf 141302345474257) (lf 141302345474257)) (lf 79167924404240)) (node (node (lf 12550643867) (lf 1008908577555349562) (lf 12550643867) (lf 12550643867)) (node (lf 47834058006599) (lf 7674674273965792755724) (lf 47834058006599) (lf 47834058006599)) (node (lf 113643749955258445950943288) (lf 936859780415881290) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 7516569624)) (node (node (lf 15100813469) (lf 14966390792) (lf 15100813469) (lf 15100813469)) (node (lf 114912858300559) (lf 9932668948) (lf 114912858300559) (lf 114912858300559)) (lf 8657838145) (lf 963856087936139292))) (node (node (node (lf 92918464454789) (lf 1116987273641312300) (lf 92918464454789) (lf 92918464454789)) (node (lf 12215279762) (lf 13288333382) (lf 12215279762) (lf 12215279762)) (node (lf 1810525) (lf 7674674294856513683506) (lf 1810525) (lf 1810525)) (lf 3539291)) (node (node (lf 5570207763) (lf 954873077803057198) (lf 5570207763) (lf 5570207763)) (node (lf 103916399583387) (lf 846751501300236296) (lf 103916399583387) (lf 103916399583387)) (node (lf 13282196226605860044840) (lf 891816087560699964) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 7822194185559232315408)) (node (node (lf 85837127663781805736280076) (lf 119854284357696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 44535120453641) (lf 76973599129612) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846119099) (lf 115455969525842) (lf 16846119099) (lf 16846119099)) (lf 7516717080)) (node (node (lf 12215181446) (lf 76973062479884) (lf 12215181446) (lf 12215181446)) (node (lf 62128917192777) (lf 9932996628) (lf 62128917192777) (lf 62128917192777)) (lf 3293453) (lf 9298140883638609985564))) (node (node (node (lf 11476787339) (lf 8264979109117012951084) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 1004423677276291154) (lf 1499191) (lf 1499191)) (node (lf 8389369885) (lf 103366441533496) (lf 8389369885) (lf 8389369885)) (lf 3309929)) (node (node (lf 83418980840614172431630340) (lf 900822184887795764) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 68723570860061) (lf 108860778528776) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449731119) (lf 936857579513495620) (lf 7449731119) (lf 7449731119)) (lf 79172353916944)) (node (node (lf 8117414157133615939732) (lf 8265105225299742343240) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 58829979639883) (lf 76973599457292) (lf 58829979639883) (lf 58829979639883)) (lf 140754468700348) (lf 756690506821730332)) (node (node (lf 102815948431499) (lf 14966636582) (lf 102815948431499) (lf 102815948431499)) (node (lf 120410953392339) (lf 7305757421183091310630) (lf 120410953392339) (lf 120410953392339)) (lf 3211559) (lf 954855485616799784))))) (node (node (node (node (node (lf 155659) (lf 819747494782468136) (lf 155659) (lf 155659)) (node (lf 12483649674) (lf 122606955561002) (lf 12483649674) (lf 12483649674)) (node (lf 117661972979858) (lf 846767996659007526) (lf 117661972979858) (lf 117661972979858)) (lf 3195179)) (node (node (lf 7453250302387237781643) (lf 954857684640202796) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669491) (lf 14764728412) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733455517) (lf 891813885987291192) (lf 121510733455517) (lf 121510733455517)) (lf 3457393)) (node (node (lf 116558702747794) (lf 109955995140148) (lf 116558702747794) (lf 116558702747794)) (node (lf 68723839311917) (lf 936823496263729160) (lf 68723839311917) (lf 68723839311917)) (node (lf 7584194641) (lf 13556596804) (lf 7584194641) (lf 7584194641)) (lf 1134986279256981520)) (node (node (lf 270359) (lf 9298167929425630068808) (lf 270359) (lf 270359)) (node (lf 119860593516682) (lf 91269397528596) (lf 119860593516682) (lf 119860593516682)) (lf 974959) (lf 6862963500321660567580))) (node (node (node (lf 1122437) (lf 1134999473396121640) (lf 1122437) (lf 1122437)) (node (lf 4362461229) (lf 105015709368376) (lf 4362461229) (lf 4362461229)) (node (lf 14765695186) (lf 801734199408476202) (lf 14765695186) (lf 14765695186)) (lf 3547567)) (node (node (lf 774704907479523460) (lf 9150539918246993887276) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 35737953558553) (lf 6936606350433440595976) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 909828287046959160) (lf 778319) (lf 778319)) (lf 3506557)) (node (node (lf 10330320810210796666888) (lf 1135023662652096564) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516151) (lf 6936723446222775697420) (lf 516151) (lf 516151)) (node (lf 8121147507) (lf 950340) (lf 8121147507) (lf 8121147507)) (lf 94561087356952)) (node (node (lf 1564815) (lf 1135043453861691504) (lf 1564815) (lf 1564815)) (node (lf 7315628101) (lf 828743702276407316) (lf 7315628101) (lf 7315628101)) (lf 9445859000902036996286) (lf 1008892084880834588))) (node (node (node (lf 13355901063) (lf 1116985074618597416) (lf 13355901063) (lf 13355901063)) (node (lf 7583834153) (lf 115461539381316) (lf 7583834153) (lf 7583834153)) (node (lf 104576584825608357357895706) (lf 93465736675370) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3277139)) (node (node (lf 114908697043081) (lf 100063074762798) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416630952) (lf 765686710423339016) (lf 12416630952) (lf 12416630952)) (node (lf 13060808272824844697634) (lf 891816085010546748) (lf 13060808272824844697634) (lf 13060808272824844697634)) (lf 756683905322778640)) (node (node (lf 14698111115) (lf 954873077803057216) (lf 14698111115) (lf 14698111115)) (node (lf 113812943986823) (lf 846753700323491852) (lf 113812943986823) (lf 113812943986823)) (node (lf 17181909238) (lf 111058459918410) (lf 17181909238) (lf 17181909238)) (lf 7516618776)) (node (node (lf 11611218053) (lf 1004384090159480844) (lf 11611218053) (lf 11611218053)) (node (lf 8781650092566125297806) (lf 891794097059708948) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3162371) (lf 1134992876326354972))) (node (node (node (lf 900812293645844612) (lf 927836086473228332) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64325255864371) (lf 13556768842) (lf 64325255864371) (lf 64325255864371)) (node (lf 8389369947) (lf 846774594265645106) (lf 8389369947) (lf 8389369947)) (lf 3473761)) (node (node (lf 14161191059) (lf 116555749425198) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150619963546) (lf 846751503716155400) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389501035) (lf 936852083566051388) (lf 8389501035) (lf 8389501035)) (lf 9150359758868735950864)) (node (node (lf 121506572230805) (lf 138546787516480) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729796874249) (lf 909804098328018956) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792364093) (lf 884840) (lf 68726792364093) (lf 68726792364093)) (lf 116555749425176)) (node (node (lf 57727112241161) (lf 122605479165972) (lf 57727112241161) (lf 57727112241161)) (node (lf 123709085573265) (lf 81371109064724) (lf 123709085573265) (lf 123709085573265)) (lf 3408153) (lf 774711497971826728)))) (node (node (node (node (lf 1204357) (lf 981877083783725096) (lf 1204357) (lf 1204357)) (node (lf 7315234859) (lf 1004406082942500914) (lf 7315234859) (lf 7315234859)) (node (lf 51132995625029) (lf 91267250290726) (lf 51132995625029) (lf 51132995625029)) (lf 3326259)) (node (node (lf 80999653353768227677749252) (lf 94565516705836) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 135801968418983) (lf 1826920) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218653) (lf 12348588088) (lf 139103322218653) (lf 139103322218653)) (lf 3309941)) (node (node (lf 1237015) (lf 123151745286196) (lf 1237015) (lf 1237015)) (node (lf 68723570810909) (lf 9127690248) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852679251) (lf 111058459639876) (lf 7852679251) (lf 7852679251)) (lf 1008892084880637976)) (node (node (lf 86441664369572614215221262) (lf 954876378217087054) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6241738821) (lf 765693305077186580) (lf 6241738821) (lf 6241738821)) (lf 2105583) (lf 8264916049926136627228))) (node (node (node (lf 1105927) (lf 900812291967615016) (lf 1105927) (lf 1105927)) (node (lf 3154452497) (lf 122608163520572) (lf 3154452497) (lf 3154452497)) (node (lf 14765695124) (lf 101166478721066) (lf 14765695124) (lf 14765695124)) (lf 3293509)) (node (node (lf 5301985295) (lf 1008900882047959084) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136281) (lf 6936642379230459625480) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827023) (lf 936849884811231288) (lf 1827023) (lf 1827023)) (lf 3539327)) (node (node (lf 10330428900450345582600) (lf 138546787516468) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 96718788228421268288241696) (lf 6936741460621285212172) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16712130775) (lf 7248609348) (lf 16712130775) (lf 16712130775)) (lf 954857684640038936)) (node (node (lf 2214830105) (lf 1004400582565707784) (lf 2214830105) (lf 2214830105)) (node (lf 12249124504285802430476) (lf 103364025614356) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 8658067553) (lf 7379535384781250838556))) (node (node (node (lf 40134926082057) (lf 819749693805674540) (lf 40134926082057) (lf 40134926082057)) (node (lf 1466419) (lf 122610311200836) (lf 1466419) (lf 1466419)) (node (lf 138003542139083) (lf 936842187961401386) (lf 138003542139083) (lf 138003542139083)) (lf 3408215)) (node (node (lf 7674566190327676371080) (lf 113254932676654) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 33539064487979) (lf 801715507710803976) (lf 33539064487979) (lf 33539064487979)) (node (lf 7986798631) (lf 990895278289092668) (lf 7986798631) (lf 7986798631)) (lf 8264898028930557345808)) (node (node (lf 33537050976269) (lf 1135017065582231616) (lf 33537050976269) (lf 33537050976269)) (node (lf 117661167575174) (lf 846753703007846412) (lf 117661167575174) (lf 117661167575174)) (node (lf 140754200477880) (lf 990906274479308880) (lf 140754200477880) (lf 140754200477880)) (lf 1116992771199516696)) (node (node (lf 1368103) (lf 105012756250636) (lf 1368103) (lf 1368103)) (node (lf 5436465225) (lf 936830093601931284) (lf 5436465225) (lf 5436465225)) (lf 3285391) (lf 900805694897848348))) (node (node (node (lf 5033271307) (lf 1135001672419278892) (lf 5033271307) (lf 5033271307)) (node (lf 33538930286613) (lf 122609103437898) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725987057749) (lf 114361155321906) (lf 68725987057749) (lf 68725987057749)) (lf 3162467)) (node (node (lf 14161240211) (lf 123152819290158) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026797) (lf 936823494653018120) (lf 35738222026797) (lf 35738222026797)) (node (lf 8389500973) (lf 12617351228) (lf 8389500973) (lf 8389500973)) (lf 954842291477266448)) (node (node (lf 121506840682637) (lf 8265069196502723313736) (lf 121506840682637) (lf 121506840682637)) (node (lf 114362699792520) (lf 936825695555420172) (lf 114362699792520) (lf 114362699792520)) (node (lf 114852675792886373586534460) (lf 120954064535644) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 756690502795198492)) (node (node (lf 57728185999369) (lf 9932890132) (lf 57728185999369) (lf 57728185999369)) (node (lf 123159329751184) (lf 765703203366191142) (lf 123159329751184) (lf 123159329751184)) (lf 3391773) (lf 7379472340983537303592)))) (node (node (node (node (lf 80273610948740) (lf 837761893963087912) (lf 80273610948740) (lf 80273610948740)) (node (lf 7315365933) (lf 14966734898) (lf 7315365933) (lf 7315365933)) (node (lf 46734814781461) (lf 936839989206581286) (lf 46734814781461) (lf 46734814781461)) (lf 3359035)) (node (node (lf 86321394720901) (lf 8265042159511796252716) (lf 86321394720901) (lf 86321394720901)) (node (lf 9076653869361651826838) (lf 1564788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9298167940976811344028) (lf 101162854940728) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3449251)) (node (node (lf 12282159251) (lf 954873077803057204) (lf 12282159251) (lf 12282159251)) (node (lf 139100906021021) (lf 6124985642184786214924) (lf 139100906021021) (lf 139100906021021)) (node (lf 68727329415221) (lf 114356457701444) (lf 68727329415221) (lf 68727329415221)) (lf 819747494782369816)) (node (node (lf 1564833) (lf 8265123246295321624660) (lf 1564833) (lf 1564833)) (node (lf 6241738765) (lf 6789203541226405904404) (lf 6241738765) (lf 6241738765)) (lf 2056431) (lf 837755296490569756))) (node (node (node (lf 4765048839) (lf 954855487496159272) (lf 4765048839) (lf 4765048839)) (node (lf 7583686673) (lf 12819333180) (lf 7583686673) (lf 7583686673)) (node (lf 135804116164807) (lf 7674692304856976687146) (lf 135804116164807) (lf 135804116164807)) (lf 3293511)) (node (node (lf 1187857) (lf 9298276000423524368428) (lf 1187857) (lf 1187857)) (node (lf 31339638497305) (lf 666607518621007880) (lf 31339638497305) (lf 31339638497305)) (node (lf 12987084341976450695200) (lf 120958627840056) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 94565516730412)) (node (node (lf 6107389979) (lf 900822184887844922) (lf 6107389979) (lf 6107389979)) (node (lf 5704851525) (lf 6936804511016068513804) (lf 5704851525) (lf 5704851525)) (node (lf 66528440393833) (lf 936857581124190278) (lf 66528440393833) (lf 66528440393833)) (lf 1135001672419213336)) (node (node (lf 6509830169) (lf 891817738707189768) (lf 6509830169) (lf 6509830169)) (node (lf 100949364644900102929432590) (lf 891794094777991188) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8658034753) (lf 900805692213428252))) (node (node (node (lf 79791760605869320014209028) (lf 954857684640055340) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 102816619585683) (lf 12818743364) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675162) (lf 93465736970282) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440987)) (node (node (lf 936836693155217544) (lf 7516717102) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 103916399648939) (lf 101164197019656) (lf 103916399648939) (lf 103916399648939)) (node (lf 66528037642281) (lf 7674737350748855124028) (lf 66528037642281) (lf 66528037642281)) (lf 774698304234946576)) (node (node (lf 85835946946058649289785356) (lf 116555749425216) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729259987013) (lf 990868890010025996) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255135803) (lf 14093713490) (lf 8255135803) (lf 8255135803)) (lf 116553870213144)) (node (node (lf 12215189671) (lf 9396019212) (lf 12215189671) (lf 12215189671)) (node (lf 6510223433) (lf 945837292588253204) (lf 6510223433) (lf 6510223433)) (lf 3211529) (lf 954848890426392604))) (node (node (node (lf 10403029131) (lf 837764092986343468) (lf 10403029131) (lf 10403029131)) (node (lf 11363464596172608782356) (lf 14094426194) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 68725987057693) (lf 846777889579302968) (lf 68725987057693) (lf 68725987057693)) (lf 3342691)) (node (node (lf 46731190542357) (lf 100063074762804) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064504349) (lf 74774039003144) (lf 33539064504349) (lf 33539064504349)) (node (lf 7584211047) (lf 103361341620284) (lf 7584211047) (lf 7584211047)) (lf 954842291477315600)) (node (node (lf 121508719730829) (lf 9150539933640156676168) (lf 121508719730829) (lf 121508719730829)) (node (lf 1663051) (lf 990868891083964428) (lf 1663051) (lf 1663051)) (lf 140754468946108) (lf 7895963154052764991516)) (node (node (lf 101166412513416) (lf 122605479493652) (lf 101166412513416) (lf 101166412513416)) (node (lf 102158438020456222141603906) (lf 101166210285606) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 3359007) (lf 837761893560336424)))) (node (node (node (node (lf 4630585349) (lf 981877083783823400) (lf 4630585349) (lf 4630585349)) (node (lf 12684992653) (lf 891817741928415288) (lf 12684992653) (lf 12684992653)) (node (lf 64327672045589) (lf 11141021734) (lf 64327672045589) (lf 64327672045589)) (lf 3440961)) (node (node (lf 702640716170477700) (lf 8265069181109560524844) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339772813353) (lf 122610311331932) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826911) (lf 7674755362948341383224) (lf 1826911) (lf 1826911)) (lf 3187075)) (node (node (lf 14429905047) (lf 1008919572671742004) (lf 14429905047) (lf 14429905047)) (node (lf 138551150198940) (lf 81373255860236) (lf 138551150198940) (lf 138551150198940)) (node (lf 68727329169461) (lf 115456506216516) (lf 68727329169461) (lf 68727329169461)) (lf 981877083783626776)) (node (node (lf 1564827) (lf 8265123247394833252438) (lf 1564827) (lf 1564827)) (node (lf 5436383245) (lf 828743699860488212) (lf 5436383245) (lf 5436383245)) (lf 2023647) (lf 837755296490618908))) (node (node (node (lf 13355786375) (lf 981877085260431400) (lf 13355786375) (lf 13355786375)) (node (lf 4362444817) (lf 103361341546556) (lf 4362444817) (lf 4362444817)) (node (lf 9076798001593970114710) (lf 846770195682263082) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3408207)) (node (node (lf 79724190736521) (lf 116553870114862) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023593) (lf 747672312182259720) (lf 66524816023593) (lf 66524816023593)) (node (lf 1013431976714698912) (lf 990893080339775544) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 79169132363792)) (node (node (lf 14698127515) (lf 102262098100282) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821735768226848834) (lf 101164465455116) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13872528070710259515448) (lf 13556842570) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 136347495284760)) (node (node (lf 15100813457) (lf 1004423672310235144) (lf 15100813457) (lf 15100813457)) (node (lf 131405666967751) (lf 990873288056537108) (lf 131405666967751) (lf 131405666967751)) (lf 17249050873) (lf 981870486714056732))) (node (node (node (lf 110510650499205) (lf 1135001672419229740) (lf 110510650499205) (lf 110510650499205)) (node (lf 12483715218) (lf 14966898758) (lf 12483715218) (lf 12483715218)) (node (lf 6510321755) (lf 828760195756130354) (lf 6510321755) (lf 6510321755)) (lf 3318163)) (node (node (lf 5570453523) (lf 1008916274136809518) (lf 5570453523) (lf 5570453523)) (node (lf 102816351084699) (lf 7453331357280361742344) (lf 102816351084699) (lf 102816351084699)) (node (lf 13282160193960348811304) (lf 8117477222917199183932) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 7895981161854204739600)) (node (node (lf 85837127663780156267462668) (lf 1135026961187029056) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729259986953) (lf 7674755338759085572108) (lf 57729259986953) (lf 57729259986953)) (node (lf 2072701) (lf 115456506396754) (lf 2072701) (lf 2072701)) (lf 136347495432216)) (node (node (lf 1384489) (lf 122604942622732) (lf 1384489) (lf 1384489)) (node (lf 53331750363153) (lf 9933062164) (lf 53331750363153) (lf 53331750363153)) (lf 3178773) (lf 1008892085954936860))) (node (node (node (lf 13624270987) (lf 837764096207568940) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 115455969452114) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890978005) (lf 8117414170323392626744) (lf 123709890978005) (lf 123709890978005)) (lf 3342697)) (node (node (lf 83418980840616371454885892) (lf 954865381221548084) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738221977645) (lf 891787499989942280) (lf 35738221977645) (lf 35738221977645)) (node (lf 1958094) (lf 13288128580) (lf 1958094) (lf 1958094)) (lf 1116971880478670864)) (node (node (lf 8117414157133615939724) (lf 963880278936961096) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14631420107) (lf 6936723450620822208532) (lf 14631420107) (lf 14631420107)) (lf 1056891) (lf 9150341751067296202780)) (node (node (lf 102266125508746) (lf 1004423674323501094) (lf 102266125508746) (lf 102266125508746)) (node (lf 118211795902611) (lf 7453331373773036159014) (lf 118211795902611) (lf 118211795902611)) (lf 3227943) (lf 1008898681950552104))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 92363272126504) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 12819185706) (lf 1417261) (lf 1417261)) (node (lf 119860996235410) (lf 945847186716393510) (lf 119860996235410) (lf 119860996235410)) (lf 3244331)) (node (node (lf 1155085) (lf 963864884029161516) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 14967079004) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766813) (lf 909828284765208632) (lf 139103053766813) (lf 139103053766813)) (lf 3482023)) (node (node (lf 116558232961156) (lf 113254932676660) (lf 116558232961156) (lf 116558232961156)) (node (lf 68723839311901) (lf 936823496532164616) (lf 68723839311901) (lf 68723839311901)) (node (lf 8657969257) (lf 990902974870536260) (lf 8657969257) (lf 8657969257)) (lf 756690501989793816)) (node (node (lf 270351) (lf 1117002666804641864) (lf 270351) (lf 270351)) (node (lf 5436432453) (lf 747678909252026388) (lf 5436432453) (lf 5436432453)) (lf 115457138689183988937637950) (lf 774704902110019612))) (node (node (node (lf 10000375941) (lf 7600959370658021179432) (lf 10000375941) (lf 10000375941)) (node (lf 3154485265) (lf 122607895412792) (lf 3154485265) (lf 3154485265)) (node (lf 120960574963860) (lf 6936804527508742930474) (lf 120960574963860) (lf 120960574963860)) (lf 3178821)) (node (node (lf 1171471) (lf 963864885774172204) (lf 1171471) (lf 1171471)) (node (lf 66524816023607) (lf 630578719186059272) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843423) (lf 909828287583830072) (lf 1843423) (lf 1843423)) (lf 3539325)) (node (node (lf 10330428900450345598996) (lf 123152819290164) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564859) (lf 91268860657676) (lf 1564859) (lf 1564859)) (node (lf 8121147495) (lf 120953259130948) (lf 8121147495) (lf 8121147495)) (lf 94561490010136)) (node (node (lf 1826959) (lf 1826879) (lf 1826959) (lf 1826959)) (node (lf 6241689613) (lf 828743703081713684) (lf 6241689613) (lf 6241689613)) (lf 2105473) (lf 85769423585308))) (node (node (node (lf 13356032135) (lf 1134999473396514856) (lf 13356032135) (lf 13356032135)) (node (lf 7583637521) (lf 122609640030276) (lf 7583637521) (lf 7583637521)) (node (lf 121510733439179) (lf 93466273546282) (lf 121510733439179) (lf 121510733439179)) (lf 3391829)) (node (node (lf 114909770817677) (lf 102258876825646) (lf 114909770817677) (lf 114909770817677)) (node (lf 16644513974) (lf 765686710691774472) (lf 16644513974) (lf 16644513974)) (node (lf 7047274567) (lf 909830483788464188) (lf 7047274567) (lf 7047274567)) (lf 756683906530738192)) (node (node (lf 14698373275) (lf 1008916274136809536) (lf 14698373275) (lf 14698373275)) (node (lf 117661570236615) (lf 7453331359479384997900) (lf 117661570236615) (lf 117661570236615)) (node (lf 140754200477880) (lf 13959495760) (lf 140754200477880) (lf 140754200477880)) (lf 136347495333912)) (node (node (lf 1417385) (lf 1004400582834143244) (lf 1417385) (lf 1417385)) (node (lf 8781650092566125265038) (lf 8117477200926966628372) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3187075) (lf 7600959364060951412764))) (node (node (node (lf 900812294115631238) (lf 954857684640104492) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 33538661834773) (lf 14966931530) (lf 33538661834773) (lf 33538661834773)) (node (lf 6241869853) (lf 97863783186482) (lf 6241869853) (lf 6241869853)) (lf 3490145)) (node (node (lf 12013723795) (lf 1117009263874179118) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 846751503984590856) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389533805) (lf 936852083834486844) (lf 8389533805) (lf 8389533805)) (lf 9297933711458680799248)) (node (node (lf 103914386186381) (lf 1135043453861691456) (lf 103914386186381) (lf 103914386186381)) (node (lf 12101532530700077023300) (lf 114358605185036) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 114852675792889672658419772) (lf 950376) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 123152819290136)) (node (node (lf 3825541129) (lf 891817739512496148) (lf 3825541129) (lf 3825541129)) (node (lf 123709085524113) (lf 81371645935636) (lf 123709085524113) (lf 123709085524113)) (lf 3424537) (lf 774711498374479912)))) (node (node (node (node (lf 1138823) (lf 92366493351976) (lf 1138823) (lf 1138823)) (node (lf 59927477723179) (lf 105015306387506) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327672045651) (lf 909818391442309158) (lf 64327672045651) (lf 64327672045651)) (lf 3424565)) (node (node (lf 86321394720907) (lf 1116987273641459756) (lf 86321394720907) (lf 86321394720907)) (node (lf 7010591510958326464662) (lf 1564780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053717661) (lf 990893079265837112) (lf 139103053717661) (lf 139103053717661)) (lf 3252619)) (node (node (lf 3691192343) (lf 7516717108) (lf 3691192343) (lf 3691192343)) (node (lf 68723570745373) (lf 9127755784) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852679219) (lf 13959299140) (lf 7852679219) (lf 7852679219)) (lf 85769423388696)) (node (node (lf 1319067) (lf 1008919573745631310) (lf 1319067) (lf 1319067)) (node (lf 7315480645) (lf 7453250299084138692628) (lf 7315480645) (lf 7315480645)) (lf 2105567) (lf 774704905331245084))) (node (node (node (lf 2617319431) (lf 9298059825442386935848) (lf 2617319431) (lf 2617319431)) (node (lf 7583686697) (lf 1004411581171810364) (lf 7583686697) (lf 7583686697)) (node (lf 47834326425623) (lf 828755797172748330) (lf 47834326425623) (lf 47834326425623)) (lf 3342661)) (node (node (lf 9731956875) (lf 9298167914032467279916) (lf 9731956875) (lf 9731956875)) (node (lf 35737953542185) (lf 666607516205088776) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843297) (lf 936849885348102200) (lf 1843297) (lf 1843297)) (lf 756690501989851164)) (node (node (lf 1269787) (lf 100063074844726) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 765688909715030028) (lf 565315) (lf 565315)) (node (lf 16712130743) (lf 7785480260) (lf 16712130743) (lf 16712130743)) (lf 981879282806915096)) (node (node (lf 4362346525) (lf 860288693024784392) (lf 4362346525) (lf 4362346525)) (node (lf 1695823) (lf 846758100785922068) (lf 1695823) (lf 1695823)) (lf 8658067521) (lf 8264979100320919928860))) (node (node (node (lf 79791760605864921497911300) (lf 837764092583591980) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 32439284441139) (lf 12818645060) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733373595) (lf 936842188229836842) (lf 121510733373595) (lf 121510733373595)) (lf 3424599)) (node (node (lf 936828446616682632) (lf 116553870213166) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 67623924949035) (lf 6936804508817045258248) (lf 67623924949035) (lf 67623924949035)) (node (lf 6912794663) (lf 103361072889916) (lf 6912794663) (lf 6912794663)) (lf 756683909751963664)) (node (node (lf 51129237020685) (lf 113257214492736) (lf 51129237020685) (lf 51129237020685)) (node (lf 117661570228358) (lf 909804095509397516) (lf 117661570228358) (lf 117661570228358)) (node (lf 17181909176) (lf 114356457898064) (lf 17181909176) (lf 17181909176)) (lf 102258876825624)) (node (node (lf 88859811084653856798556166) (lf 122604942295052) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6510223439) (lf 936830094138802196) (lf 6510223439) (lf 6510223439)) (lf 3326211) (lf 927827292662120476))) (node (node (node (lf 2885804043) (lf 819749694476828716) (lf 2885804043) (lf 2885804043)) (node (lf 64325524332597) (lf 13960208464) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332555767837) (lf 936846586276347954) (lf 53332555767837) (lf 53332555767837)) (lf 3195235)) (node (node (lf 14161436819) (lf 136347495825454) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026781) (lf 945830694041976840) (lf 35738222026781) (lf 35738222026781)) (node (lf 13429788193594314407980) (lf 12617416764) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 79172353769488)) (node (node (lf 103914386137229) (lf 927851481917931592) (lf 103914386137229) (lf 103914386137229)) (node (lf 13490503816) (lf 120955675049996) (lf 13490503816) (lf 13490503816)) (node (lf 139105067049149) (lf 120954064568412) (lf 139105067049149) (lf 139105067049149)) (lf 6715371533333206204444)) (node (node (lf 12416524455) (lf 14966489108) (lf 12416524455) (lf 12416524455)) (node (lf 123159329702032) (lf 97867675353126) (lf 123159329702032) (lf 123159329702032)) (lf 3440925) (lf 774711502401011752)))) (node (node (node (node (lf 1089541) (lf 837761897184313384) (lf 1089541) (lf 1089541)) (node (lf 7315234829) (lf 122607492759602) (lf 7315234829) (lf 7315234829)) (node (lf 64327135158293) (lf 115459861659686) (lf 64327135158293) (lf 64327135158293)) (lf 3522875)) (node (node (lf 95117487743109) (lf 900814490990870572) (lf 95117487743109) (lf 95117487743109)) (node (lf 9076653868811560468630) (lf 950367) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520860) (lf 7674737348549831868472) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3473785)) (node (node (lf 14429642899) (lf 1008916274136809524) (lf 14429642899) (lf 14429642899)) (node (lf 139100905906333) (lf 6789068428839538032652) (lf 139100905906333) (lf 139100905906333)) (node (lf 68727597867093) (lf 14093533252) (lf 68727597867093) (lf 68727597867093)) (lf 92363272028184)) (node (node (lf 1826977) (lf 1008922872280514644) (lf 1826977) (lf 1826977)) (node (lf 7315480589) (lf 6936777493816350752788) (lf 7315480589) (lf 7315480589)) (lf 2056415) (lf 85766202310684))) (node (node (node (lf 9597689991) (lf 9298113868637915480104) (lf 9597689991) (lf 9597689991)) (node (lf 4362444841) (lf 14966816828) (lf 4362444841) (lf 4362444841)) (node (lf 135804116066455) (lf 103365502009386) (lf 135804116066455) (lf 135804116066455)) (lf 3424585)) (node (node (lf 1140957193) (lf 102258474123310) (lf 1140957193) (lf 1140957193)) (node (lf 66524279119913) (lf 666607518889443336) (lf 66524279119913) (lf 66524279119913)) (node (lf 106390194929471084095471648) (lf 12348883000) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 4295393315)) (node (node (lf 10537361555) (lf 954865381221597242) (lf 10537361555) (lf 10537361555)) (node (lf 11953868501719538221060) (lf 828739301813977100) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 70926621122665) (lf 13288407110) (lf 70926621122665) (lf 70926621122665)) (lf 3490037784)) (node (node (lf 6510092321) (lf 12818907144) (lf 6510092321) (lf 6510092321)) (node (lf 114912858300615) (lf 909808493555908628) (lf 114912858300615) (lf 114912858300615)) (lf 8657969249) (lf 927827290380304412))) (node (node (node (lf 92918464454791) (lf 1008900880973807660) (lf 92918464454791) (lf 92918464454791)) (node (lf 102266796662930) (lf 14966227012) (lf 102266796662930) (lf 102266796662930)) (node (lf 9224371956933029609626) (lf 93466273873962) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3473755)) (node (node (lf 1204243) (lf 136347495432238) (lf 1204243) (lf 1204243)) (node (lf 103916399648923) (lf 828737105206640648) (lf 103916399648923) (lf 103916399648923)) (node (lf 62129453998121) (lf 108864268189756) (lf 62129453998121) (lf 62129453998121)) (lf 774698305040252944)) (node (node (lf 85837127537679366701088780) (lf 1117009263874179136) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 40136939708425) (lf 76972793823244) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980599003) (lf 14093811794) (lf 16980599003) (lf 16980599003)) (lf 119852807749656)) (node (node (lf 11275657350) (lf 14966423564) (lf 11275657350) (lf 11275657350)) (node (lf 7583965257) (lf 945837293393559572) (lf 7583965257) (lf 7583965257)) (lf 3293449) (lf 9298113862040845713436))) (node (node (node (lf 11476770955) (lf 7379535393577343860780) (lf 11476770955) (lf 11476770955)) (node (lf 11363716799950966136882) (lf 14093639762) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8389369941) (lf 7453331383668640809016) (lf 8389369941) (lf 8389369941)) (lf 3178857)) (node (node (lf 46732801155093) (lf 1116992771199516724) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723570860085) (lf 74774575874056) (lf 68723570860085) (lf 68723570860085)) (node (lf 7584211023) (lf 103361878491196) (lf 7584211023) (lf 7584211023)) (lf 79172353818640)) (node (node (lf 6936696433977169445004) (lf 9298113886230101524552) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 6107553867) (lf 76973062553612) (lf 6107553867) (lf 6107553867)) (lf 1153060609606779068) (lf 8043537106642709839900)) (node (node (lf 90068884478223274941366282) (lf 122605479559188) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438002440724053245970) (lf 828753598149492774) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3522847) (lf 92363272077352)))) (node (node (node (node (lf 4630683653) (lf 1008898681950699560) (lf 4630683653) (lf 4630683653)) (node (lf 103365704237196) (lf 12819300408) (lf 103365704237196) (lf 103365704237196)) (node (lf 64327135043605) (lf 91266713714726) (lf 64327135043605) (lf 64327135043605)) (lf 3473729)) (node (node (lf 774698310208405636) (lf 927836088755142700) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339772813337) (lf 122610311397468) (lf 31339772813337) (lf 31339772813337)) (node (lf 794719) (lf 111063023042616) (lf 794719) (lf 794719)) (lf 3219847)) (node (node (lf 963870385950048390) (lf 113257214492724) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138551150084252) (lf 8117234002149041668108) (lf 138551150084252) (lf 138551150084252)) (node (lf 13724918087124272185396) (lf 14764703812) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 92366493253656)) (node (node (lf 1826971) (lf 9298167939321234718810) (lf 1826971) (lf 1826971)) (node (lf 7315628113) (lf 7748461254658811691028) (lf 7315628113) (lf 7315628113)) (lf 2023615) (lf 85766202359836))) (node (node (node (lf 11208351879) (lf 9298140890235679752232) (lf 11208351879) (lf 11208351879)) (node (lf 7583834157) (lf 122608163848252) (lf 7583834157) (lf 7583834157)) (node (lf 1794139) (lf 936842186350690346) (lf 1794139) (lf 1794139)) (lf 3457359)) (node (node (lf 114908697059469) (lf 123151745187886) (lf 114908697059469) (lf 114908697059469)) (node (lf 66524816023577) (lf 6936741458422261956616) (lf 66524816023577) (lf 66524816023577)) (node (lf 1153045214564941984) (lf 101162318364728) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 79172353589264)) (node (node (lf 12550627475) (lf 1116994970222854202) (lf 12550627475) (lf 12550627475)) (node (lf 98530627489893313900199942) (lf 8117396131735627300876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13872496543863466164280) (lf 13556875338) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 100059182432280)) (node (node (lf 319523) (lf 74774039224328) (lf 319523) (lf 319523)) (node (lf 114912858267791) (lf 81370840334356) (lf 114912858267791) (lf 114912858267791)) (lf 17249050849) (lf 1008892084880932892))) (node (node (node (lf 110512261177481) (lf 837764092583641132) (lf 110512261177481) (lf 110512261177481)) (node (lf 102266796662930) (lf 108858899685446) (lf 102266796662930) (lf 102266796662930)) (node (lf 53332555816989) (lf 7674692309255023198258) (lf 53332555816989) (lf 53332555816989)) (lf 3375457)) (node (node (lf 10134659219) (lf 109958679560238) (lf 10134659219) (lf 10134659219)) (node (lf 7010609527555859234970) (lf 7674692286165279014920) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315742763) (lf 909830486070214716) (lf 7315742763) (lf 7315742763)) (lf 8043555114444149587984)) (node (node (lf 85837127663781805736230924) (lf 123152819290176) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57729796874309) (lf 111060070252556) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727329366109) (lf 14764802140) (lf 68727329366109) (lf 68727329366109)) (lf 138546787123224)) (node (node (lf 3825541159) (lf 122604942688268) (lf 3825541159) (lf 3825541159)) (node (lf 62127843385361) (lf 990873288862040084) (lf 62127843385361) (lf 62127843385361)) (lf 3293461) (lf 9150593952646429409308))) (node (node (node (lf 11476885643) (lf 9297996777246626889772) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407757334) (lf 122609640243282) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218715) (lf 846777891995222072) (lf 139103322218715) (lf 139103322218715)) (lf 3178861)) (node (node (lf 117108525670547) (lf 1008908577555300404) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738221977629) (lf 7674755336560062316552) (lf 35738221977629) (lf 35738221977629)) (node (lf 62129722695761) (lf 108858631045188) (lf 62129722695761) (lf 62129722695761)) (lf 1134986279256588304)) (node (node (lf 8117414155484147122316) (lf 9150548940839411433544) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 119860593516682) (lf 747678906567671828) (lf 119860593516682) (lf 119860593516682)) (lf 1056887) (lf 9297915703657241051164)) (node (node (lf 12483657899) (lf 122606687518758) (lf 12483657899) (lf 12483657899)) (node (lf 120410953375891) (lf 7674692302657953431590) (lf 120410953375891) (lf 120410953375891)) (lf 3309863) (lf 92366493302824))))))
set_option maxRecDepth 524288 in
private def p18982 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13120c6c5f70319001e2e780068b93172400345c58b8a001a168c6a90c2a09ac19182d085a70c8c16944438942110a218c4a3086110ce2518432876b12941da43f986660fe225ac49f096912c624f84b08967127c2594dc3836e370a6e9c1f11b81041625481048cf70c9c33d467f807a19fa34fc3230d3d17e601585f8879312b41e443c3895a0f0a1e3c4ad078d0a461948290852b0ca414a429786520a5a173c32705cd0b8619382e085bf0c9c16f443d895610f221dc4ab087510e62558438851f0ca4147429386520a4a25fc4a7097d1166254845888ab12a422a44538952114a22bc4a908ad12f625384bc8983129c260469989561a626cbc3291b2d371e6e380d29ba3049c6e7c6630bcf1a542f3410981ca04226e6c01f066d184634a86109b9704ec0bb4dc98a3e1a3619b862d0d192e2606c80fa97072e0c5c445df8bbe1a326e3c03f03ad3716023834e866f0cbc19b4dc3893e16ec25a4dad891212fa68bc23904761bea603c5bb08de03d438a85ed1b592f465e8841708262eea5e8cbd1083e345a5c2cc09083e2e125c1cdc31706107c6034dc3882e104c5bf4dad835e0bbc09881589a33105c68c4d1b883e105c68d4d59836219ac0ac85f38c4a17ca25cc49f097134ae33186938d2a1a4a38ac49f036211bc25a42ab855634ac38b82a70e2934ae15f82ad10210aae16082ab057a1d225b2c38f07522d9260ccbe31a5610546ac48138b16164c2b940fb865e007c07d8dad066d1d36409874c97132e2460c841518192a064fb8a81082a295a498c0ef08091f7e23c846b0fbd0b8e19382e2902724c415d82a5102524c641182a912611d363a6872105461d726e0c03b03b136fe25484ab080109460e182509b7b1bf44b18dbb846a235a33dc55905c5175e33d865d0bad0b9619382e49b730c9c2ac82e48407020c1014db78b5214642b44b2f837202640684b2d965e2cb41068b4c965f08541048b2e926f084c49b4b4f969e34841ae8cfc969f0d8c1ab8d3691ef23dc5a78b55071e2dd25a7c8f7169e0e345ac4db586c60cda5b0c1ef0526076a5a7c39311ef2d8c5b083a5169d1d1e15087471b6a23cc15f88f69b6b0a9415689108e8f0a843a3873f054e1d026d9c02b020536c62c985890a990e561ca83911a5118b632e862c8bbf19742ef4daf8052072a6d6c62f0bc318642f04dab81f205621e2c4a707ca02cc1e246838d421a8c3414da98b5e0cb26cec4ad09560d3a457c07103ed182e34e860a81ab13ac27388ae819f03540c980ce9b3708bc12286ea9b3302cc0664d4d81de102213ec32504f9171e2e3862896cf343c1d48b669a7701e41bf4d118956362400a81370351340e24f84b702ae17b633080a58d4617b2050c0a10016029265bc07907012d765ae8d1516a2340a5aecb5d07220e3c5b64b5d9a760ea45ae4aff95da2c1c1c78afe996b04cc2224b51872e0e3c5a84c9f80f20e0a64ccc991a2a0e9c5b64c99874a0eac5a84b6996d235341d48d1097eb1884333c6690ccd2b56013864500291a7e2aa813505a1175625483270ab616920c0c0ef04b505fe0bf818f030103f6135841f01b203f22e3c69f0ba913be2778cb68a9f009c081454b8a9e162c2a544ef997213bc56a8c8d17ea171c1c78c9e97eb007464645c78b8e0cbc64645c78b8e3232318c64b0d52178a2e3ccbb17ea13bc56a83631932189c2e386310702366c654cca9073632e264cc3370832104c6cc838297eb2fd465c44ef997213bc5facd9d191919fe1b4834a89df2fd465d80251972005464c8501040e035c646832f19720ea459e821d043631ec616856109be13bc33f85c70c820e3c1d28c9f196a0e0c21f84471962104c28683f8993332e46468c991b45369e01281ca9933009465c8c8d0736369a5facbf5185a326459e821b0401326664683a919712fd601d8bf5191a32e401e8c99098e00b465d8da91b46081c26f81bf043a31ec2b0850103c6088427781cf1b1619fa6d4cc8d197200241d4839b167a369e6548da5818a027a6d1c3a9167936862b085209b3f140426e4d9d871e0ea464f80791679366e1d783b71932131c01883409b3332d42238cb09b2f14c408e82929b2b105c06d80fc8d3314c408e84388beb06c40c684b50bea1aa432f410b8bd219a434c41058aae1152034c10b001a0412033c0690012019a261c4a70985364e32281029b23020c1c04d8f990207bc6024c29985214e4623464581c2037c0d445f983de072a2bdc6450bf115e62bc85890af518066c381a88ba3174430046358bfe197431a46798b8e18c2322c69d0ced180e34e86028b9b173432245cb8b9619e2319c5cb0c6517ee34f85fa8c0b17ec34f86049b1b16c429e4d8b8d3a17e2303c68f0c0d362608b811b0029361e08c811500293616071825a9b07015c02d80148543360c6c282b905421d226c2cd8312620a7c3ae4d8385660a6c158874c926f085c1058c3c85e70bcc49b4d818a12141465f4d7f827204f41c14caf995e32941d48c86995f0e5c1c88c9298b70ea466342619afe098462d8269195d0986137826118e135fe62f8c7904ca33a26bec193033605f257dc35506c62bea6bdc0e3002935e6282850919e925b61eb83d907a225b26bbc03f008606a2378c23304921bc26bac02702112dbe5b78b73074e35825b7c3a9074a2dba6b9c1b70659) (ReplayFast.packedGroup 6 0x12a46a645df8bbe14826d6cdad0ad1398607284089cbb12ac2548e5c9cbf038c6d94e5d81ca100a50ec4dd143a013a72dc03d06913966219835d0a81394e2ad814705c91446288855304a5392e023834c9b3f07ac6cf4e498c8217722fdc491093604f422c4341898e0d74018834083b30a040ec41d1899207422e8c5d10bed17262fd85c89c8b020404182e4887b14c421e4609868e0d3c01e837283f707ec0a182de8497073c12586090bf9370600980a29b4316d41968a258c1a14f206ec0dd0a260fe2002c00504a5287611a81ce8d370bc4430460d8c461a6a037c2530c1a17da019c1bf00de00cc0034a1b891e1e024fcc00f013d279e0108e4493a30034009809c93930c9c18d80990639270e20b850d1b4126d602785d709b926be33b84dc8cfb089c11e88d48b8f08d412487388b3f007419b85c7009d07564fc832903aa071c5448e59144a07bc33e8a03143616442cf8a550a8e14e45288501041a22c233eca2503de07746e08e49065226d433e89af003a270c4e88a1d139200c402780b5013e003c0ed49d1944a07bc72549c3803a39246e089b5144a07bc0ee802b005227244f380b7138639444e849e7809e0154018812113cd272650e89c90062394a4d7cdc1135e392e2c883290b3e151c3a34a25865207524dac35506c626d233ec5d90cfa39242c883290b3e07540ee81ef0a8e1d1c5128a1d098e392a72cc32703fd37060f88dc09caf042c0934e55849208d44674e31888e1002402ce3110092e2620f8b88917722ec4824e53816e013a728c03102420142727c32706520962726c5cb09b9392e50e83551b3d081604182049c930ca4723c04703b53916031800f01390c9626383249c87111c64f4e41807a0d3271fc0ef04bd38f61938e349c77243c11888c092070bbc4814e398026041a6bac1711ae938de3cf879d05e21ea271ac07703f90fde28980dd07ed22ee45d8233123138ce07281069c6338c415182a90e8138c638982a5100d38be19482c49c5b16442cf85449b830ca46e04e2b86020c82714c58d098513ee05684fa97770ea45dd4e278a5204442194e25804a0052711c529022216cc0da81270bc6179c3258663086612e419c83cb06d938860a3855b08a9387e2de85489c3b02bc05880149c37122c351c5c10d4538661898db88863044429484309c2f198c33286930d0238562a085850a152b5603b8ad49c2701dc05140d59c26035445645ed836204cc22f85ed096935061568d4084ff0ab4087852b04fd384e06a84ed134521262698848887b047421e4e0b8a5214f26a0c10f1c15341e47b83951a0e0ea46a040e981da03a40d44e119a7e2dcc1c88d228fb711c4239845d0fb5383e1e483e896df2dbc68f4e0d88e211cc23587d69c1716cc6d4c1b51b513826004800f014538160d98e049c0f06ec24584bc9c0b0c042d782b10659380e193813b0351380609d82e49bff155468b4dfd869a0f226fdc3fb0871074601781d09bf303cc0d68158851f008c0314115822a0a3a6fbc63f0cc9184e07182568877047421d45878c26161a6fac011020537ce0a081a88137009c04d466f8b9619ba6f8c3fb0d3137be6778bad083e332a6eac19b01a51c560d880f51baa1c526f6c13d090205f26f5c1bd1bd316fc2614de78c9e198a6f2c6530cc1378e2f88620993316fc64c4de18c96197c25c4ddf8cce0cc25a8c5bf16a104e609b81391b05377604a8d109bb704dc09c801485170a2c12d463d8ca618f26ecc13701fe05ea6ebc4b91bab373c0964db586ee13ee27d83b285a704c42a982d29b5b19d430d4da98972373c0954d9b88fe12fa6b9c55506ee1112495c32d0bd204aa488cd870529230e2ad84588d4f025c04880148227044c21946a59256244411988c28ad7139c2d5847b026615441bb856b0d4a11122f9c5f30d4d345e09a84449a0700ec0eb4cb5822204aa64cc1bb091a1302352c6190d492da61a183c70b3610ea5b0c6210cce12e25a8c48d0d4517b62f6815a915f2fd4198474d80f2028a22bc55708ad1ab60de84be8d570f9c354c1bd098517a62f486208d4706ec25f43f387e6110a350c21d1b5d17362e6862a8b9f18b42e7469d806e00e40d444c58ce613122bbc5510aed1a56077825c8adb19d42b6468f810e033a2facb6103ad127e24f85f48d1706c4681468799322da2342c4a71b5919a611b8d16872b0e5c1ca465d803a36d2155c2ab0e9919661238d9a86430c846d444e189c222ba2bbc4a1196912de1c48b5081fb007c07e433d8b7a15da0fcc1c103f107de0e081f68663127c25b432586620cf213fc32504fd07460df81d0839f06fc0e742538386094a312c3211ae50cb6190832c87ef0ccc1fb433f86620cfa1a0c33106810fd619983f4888b128422243b3894a0eca0c6c6250319188e31286228c2f189430b46138c4a184a2f8c6690be1186633486588bd319a42f440078c32001a2ecc6190bb1183630c860c8bb719742ed46818d0e1a1231fc6870c7d183e34a860e8c9f1a5432746378d2a18da33ac6a30d41194e35186528c8f1a8c32346398d4618e2328c6a90ca1192e354864a8c771aa431d46158d521852339c6810d15182634786088cdb1a7433645c58d3a1712320c69d0c81161e35685868ce31aac2c344c58ce21312337c66f098919b633684c48bef19d426245cf8ce6)) (q (ReplayFast.packedGroup 6 0x5da07dc5950b1a15d407d850904be14dc0f181eb073618a410a88b310fa15841708c0c8c530e6c56d8d0317f114de3f387ee84bf03ec28485950b1a15d412f853703c624b42ca858d0aea2d2433f45378b961fba12fc5091692334467c8bb106be007c20f8537066e301431484c903c6393207dc5950b1a15d407d850104be085428388b310fa078c2b082e1181a0ea46d78b2a84bf03ec28085950b1a15d412f8217041a1f9c0f181eb0fd22ffc55d8b2517d6009403b8da48fd32a746d78b2c8fcf13b4423425f8a021fbc0f181eb04be2fe45ff838f07522ff42c38b2484bf2d24170825f039621ac0128ae9155a09ac5644587877232da07dc5950b1a15d407d85870b9608ec49645cb925a08fc412830b100d161e5a48ce719a233e45d88535003e107c19b86270c52362c2e58af90a6e30142648bdf0452137229bccd116922ec400f8cf9083e0cdc31586730c4e182c51e8a3b09e20734170825f18c6143c13580d90a6d03ee2ca858d0aea2d2407d850703c6161c33fc87d05c230845c3827310d5161e07d85950b1a15d4283824509aa166c2a2888e8a0f1fc43f383010fd503ee6738af90fde334429a8cf916922ec400f841f066e189c57c87ed1b16141c07d8c0517be08d427e83e30d8503ee5a48bb119f2334451e8a3b09e2073454e82e1187a097c3f48c63059e03ea29ac36306aa19fc57340fb84d6143c20f801f1b9214d42c380fa99b70f2c5fc835f189f0dcc44b45538a3a21aa29bcdc904a6094429085370a5603ec2a9858685c3165454e82e105ca0a04075825a95f307ac57c492d925a0c2c182890e925b24b417e896495d716542c6857515d622ca5efce6713a22b9c01a867f99b60ef433f4b498056072a57ec1b901952be66d38ae692cf03644b34aed84862232575c86b0602223243ec8b310fa0bc44464a1d805e189c31786291b1617642e58a1c953f2a7c10a821316d92a7e5a4821719cd2a760eb8a7f801e0802170c59505c20b8c03f820084bf0a040ec801104bd29ee53d82150412313a53dcce7041a30d2288c4170a2129ae0da8dd6938709cc4e14a4d815a36d24fec1351ae5084610889fc83a704640e941d183ca074251cc1bb1bd9289e2df86848cbb0cbc32e44e183821382312c5bb0c49035607880d494470c6c18f813b05cd27f603584df03ed27d62238382887714c421d427d8a5609f24f8c3311bee0ed24f4c1bb09792776022834893b301040d441d383a60a524e2c1b9016206a24dec419083e2f7a1adc9d9137a27141ae835a937b27644de8aed06b22bca4ecc9dd138a27641ad49dd937a2baa4ecc9c506ca33ea1adc35b1a2527161b089c493a313240e749c586c60d5c69a435b86ca0d6c67f49bd937a2c141aa8af8937b0d7c1a98afc934b12b405981a8934706cc09349a193420e941c78cdc934333341c98cc68eab26844d1890901e61d524d1c0f901ea1d024d0c70b0f3e03dc3dc498185d60bbc3d2497f8b1a16542b9497b8b7a15124bcc4a91be525ae0d8815a815729b40558a0a92cf143c128495d8b6606d46f0843092870d546e648ab9a76299a418c3e914e517b62d985ec8f9307cc0324617882a29e22e2c3d11061165e525841f1531158e00d8e508a3f004412d40fb803e0cdc313860b01b2094413f80fa89ff362c2e9449f8382082411084e0885f01dc10043b193de035606a8e5d14f203542b1849f076210ba24fc1710052165c2c784a70952171424b8575043a028c0078d9c885f12ac256834714b90ec62ce80d50b1e15142b1817108b62a3419c85c50cb6147c2178a991526127c53983b109fe14dc4c3449f894e12b41f443b19526269c54684a7095212b453984ff0f9a25bc4c1898102660ec424f451f8c2e129c25584a9095a25fc3e4896b12f225ec2d981330a3e1a2a32dc355149517160b8836b06de03142b2c9d11b65158e30b89d681ab165c2c78573138a185c06a856313be2a8454f85650b8a29022b1c65b0abe158c4ee85c5147d196e4ec8a9d0ac228e42e2c21d02de0c7a220c25b05cd03564e28617151a165c0cf80d50b8a11044ec8a9d043a086c2808a3905ca25944a182eb1259171625489a10b8a2572220c8ab0a0227742ef865b088122ae25388aa91e30ac42fcc1270bd317a419640d58b1e2a342ce80d50a8e17e42808aa1144e14e445a823f12cd17e62fc84a709522684455c45d134517e654e8a9f1446140429c89a481ab00ac2fc81cb03ba07cc32d80d5153a2a7c4fe8a4d137a29ec280802f06c6104c45988f1044e167a06ac4a7095212b41be88ab0882117406a444194d6110453f48ab9156268411488ea938b27c44fa8617138a12a42568d3b072627a226dc66f09b5185e30b8a929cdb13242638e60849708841254e6b8026040a734c0e3020512560a5855d0929399e264802f03ca073a72ec4231cb9399654c85391441398625584ad13f6371452e497d8076019232dc4ab0952398232ac0e304b9185e1d48a4a8bbf12a42568d3a8a3f129c255897b07a625f2288c50d0bbe3652169c1b50b6612d40c6cd2b0a8100ce28785e1065e09ac07e80d90a42147c0d681330a22094c128846908860bec08786550cb6184430b818d04fe00cc16948e9807a36722e2c23311d50e164ac899b046623a2055c4a9095a020c1c240a9815202ac2e24e638956) (ReplayFast.packedGroup 6 0xba42ca85a10b1a22342ed88b10b6a1fc41e584fd01661a6c0698573035605ac22d832d0f1e1cc431080f30be2057a3f8c88d116216d4043829900da0ba42ca85a10b1a13f4059869b0ae6116c0ba878f035e0cb431086670be20cc40ad88ad026611fc45447ed9b862fd431247e9915a1cce2dd8b610c49175e2eb804e8d87223435ac6e3046221620ecc4890ae5072e4358b490fde072c0f181eb001200945898abd03b22ada29ac5350b3616342a386c30a121b9426986b509fa0f8c373c8810466214a372c88f0dab08cc42d46c38b3616342a386c30da713bc29c8d688d87223c12486e48d6b32b429c8d528aa703cc7114535896e07cc0f781dd0a12154c2ed86b3019e13f429a83e304662204269888e8aa701b425b81f303de077428485db0aa602d427e86b50a6a08cc430888f09a6146c44083e31a2a3054583802f0b3d14d605a885b09a6214c1f185348d6b02d42848d311842354c58983e30a6e0d8c11988808d370c6c18f808f02d6380c2c3cd87058d154e284869b0aba0c7c0ba85870aa61b5428c86e48aa709242a98dbc8b0f34c46a98d6f071a161c6a246b38d6608d411986d68d67214412486d28d3716542c6869b014315cc0ba80a08d37224412486e68cdf03a420445db8b1a166c2a244b78b1a166c2a282ca83b309ac0ec8acc80db01b425b85da8cab063425c462d90c20ae4394462981ee1e2a302c5a310fa269427e4239847a08e441045ff8bfe1b5c12286c28bff091c12487ea896f16542c685750bfe072425b8215041a30ec10b8605169512de2ca858d0aea18a4575862909ce12dc448462999ee16342cd8629116621ac28c8545116118a62fe823309ce2172302c69b1c6917fe2ff8217042a36bc5a545ff8bfe18143f7860784562162302c24509ce1fc22ffc88d0bfb139c44845db80da35922a9c51910c10b96332809f8d02142a036c09f00da0b942cd858d0a8e14042a985d18ba2176c15982b10ed1176e35282bf0e8917464b1890f05721d6a2a9c20d042a085c59a842f184d14564108845057e1c7a272c30111650b96280858d111a16542cd85750a8e22cc4588aeb0a0221ac28c82b31905027e04f806d05c9136e170896285cb16342ca857505ca24b411f822911720c2c46c42e58b3616342a38cf9190214e41708963044a23ba170c23f0452235a04fc06d0b1a16542cd85750a8e027c17282e110c112de119884b06022172172c32b19710b86448888f0a3235a207dc55301f60c04175887e81f721d417b8890813f33e46408539011b223c35282b10e6501b603680fb013e085410b85950392023417282e10d36127e5a3838f16890b9610a821705ca2a7c1cd8b44811b083410a8217093e0e6c0468605071e2d1c71a8c32893f30c471a8b44813f140435986b503ba16542c681ef03e62bac2ba886b1166139426d84b7093e39141708201013d127e28086b50d6616542c685751166139426d84b70c0a127a26dccd317f2145428c84c909b512de272838f17fa2b7467084c906c614543378d9e893f027c71a8203096e2d741cd8cc6813f139428086b30d6a027c1cd8cdb15b630c4264802f0176092a04fcadf17fe33a461a802f0992145411085d113a101b603680fb0b2a16342ba81dd03de07cc0e4809f093e0b8434d84e1042624b45948b5915560904114853689c31384668449f83ba165424f892d0a12090411485359a2a2c1c29b8c14893f07246688ce7073a0b945a6409f83e607bc0ee8299013e023424f8213041224b412082290a6a38d45948b590a6e2aaa29acbed188a14dc563449f83ba33446c78ae70bfa14d42648c3d044218a45ef409f83e6077414c8509125a33446c78ae70bfa02ec61e82210a6d023653d8e35153d01b607d81dd0b2a16340f781f3039215d404f8aeb0a12181c24f865505c21a6c0368af516020e44555406d839207bc0f9809f15d61424303849f0b2a07742c685750caa1a6c17087e90c5a34c45ac8d0b04d209cc00c80b700da319c5e08d8501c609ec0e88db30bfe052c2ed808c8c5b00bc1b187e704d209cc3f6839116662c8c6c280e304f6074408385ff081618b432e47ed83ba2d8c6358bc9016e36142cf82c30a3a146c45a47e98fda1b543f484fd077a0f8c680835d10c521f60c7819b01951fb612488608fd30d8c43186d507c613f23f3cd311a8a0e445bd469b8b2a0b9232acd53160e3454017836305ca2db406780b70dce1b5428e859e893f16542c685750aa61a6c30287e70fd2127c3f683911a6209a41398c670caa2f023f6cb7b04d209cc599865516451fa6589826904e62b3432a8ab68c0b0ee427e449f9c6a161c3f3849f18ae09a41398c250caa2e4a24fc221093e181473347e79a8a09a41398c6b0caa2f2234dcd5304d209cc63786551799181e2ca858d0aea30546108c0b0c0e0b84607839116520b9621782e48cff0a0c073825a85cb0b9470081430145181e2a9826904e62fc432a8b868aa721b434d885e813f16542c68575039207cc0ee829919a2363c67c8ae706c600bc04f8ce70a1202ec45985530b3d027e04f8c3d0bfa0b8466f8391085e2d322fece35040613865a6839119bd027e1108bdf0a6e17f405a80b70c0e2d34270809f00f2337a314c5371b1609044d74537803a0d8c0178e6709fe013a170c595077239141c0425f8372))) (q (q (ReplayFast.packedGroup 6 0xb866b28b710752348213fc0cb116a033a0c2c6530c3504b60eb812c824703cc0914183837a38a2096c12d04fe181a0aec15d0306057a096c27f0fdd04a60968185025108e60c48158814308e42ff87ef15da1b8a036c06d014216342cd854705c213ba2a9c5530475234611f82410df11cce09f8d828dd705d418f469b8b6a17b233ec8ef044e1c0a2f7c5ef108919a6656820d18550b86170866909610b8611f822905c119a63348225056623ba334c75b0572258a170c2e10e720ae445c46559b0232b42808caa8c230ac4407460590660f3c42045fd85821d6a2f7c2bf104117b60d9892a80db1684036455387aa154a2d1c695052d16860f98da68477168411f82291195075e0eb823f045208ec3fb45a191be08944a4457b828e0b9a111c4ed1311075e1118821044a1ffa023c04703ad08de2bd8236847308e42bdc229048208fc37544e98992399c25bc57b09b90b5e196860d0a8109d64aa81ab8fd2265a0b5c9550fda265a05dcb0b15f62bc2045c2d704b901b6036816b014208dc05d84fc80db01b40b580a1096e07240f7823709d20f2c25885530bb60a64163808b09fa02cc2d185950b421634302842f03961a6c0d48573050605d432a408b85d216542c6859b035606440dc8733052e0c7c3e0824d0ae6022c13a45d38ae605d418c44e980da02840b584b7046e033c04381c905320ba42ca858d09fa10bc05980d30356063c0dc831f063215cc173824d096213a413a855392be0894476427588b61fb44b187c104ea17b4241895a89d30b0c6e0825a84eb1f043aa815f04ea183c2f744b1921e0894460427d836a14ac08785b304f908de33e86fb044a1bba111c2370446235211cc2390cd21b3a13ec4b90cc6179c308869304fa049c135853c809f174c027416b814212c42ed84b703de05ac2fe823b0452090411f85950b1a1bcc37e86bd09d21bfc2b9848d091201a44d786f882d701b405084b10bb608a4120823f05321bac27e82e111721ce446983e30166033c069836d02d60d0c3cb855311a1199651d8a1a89d313a428c892d1626308429b8d3089e3351c2808d488963176c0508229048208fc2ca858d0dd613f417088b91196134c49688d90ae6116c05d84b111a502ee1f280ba8963134c2d884f107b612c4332868109d6142a51ecbbf137a2f9a51dc5090a0a2f9250dcbcd0a022f2a4d7c0f70a362f9c2808be884f303dc28d8278925b13a428c8d70916b06f41f4487f8b52146429e485b8016003c03246078c0e223201dc03b00720a5a429c5b30fe306d425c46d387c6034a32ac2e7063117f61f380ba8a07043c6d443b989ce226213bc3bd03b3011c1a541cb80ea059c05140bb837a214a05cc5b30ca902861dc8277039601b417485950b1a166c446886b0142151c45882b30b6a3304648851903b222cc4568573036e189422d86210736377a050c3b900da09dc2ed82cb03e6072439888b10532223417480a110b6033c30283cb037a14d445640a190d61b8c28180b901762c440508aa88a071b8c17485b503660cb430e869310d6140c29a88ad03b22de405b8b1083b316542c681d88a6b06cc399450390d602842a143b98da6072c282827700da1acc3f8827f0392140c39383b905661ca21dccc91195613f41dc838f1945140e3f282b91922140c1d48b408a070ae466085190a36141465585030b2a163406380bf0bfa14d41198ba510aa21740798a1b0ae51fc62cd858d0a8e1b923f5c4e710d91b4e03681cb04ee09fc0f982990a06141417487eb15e62c1435986d30fca1fc411984fd0e4a0f940d9887e8fe30a6439485fd07522aa23f5c7eb0e5208cc39247eb8d6601b40e5827f03e6072436985330fca0a64281850505d21fac11981b3065a18842f887f1019e13f41f2887f8e66215a3f8c2e90b2a16842c6808709fa02cc34d857308b605d43f887808fd70a642fe80cf09fa0f8c1de8b4f110117f617485950b1a021c2fe831f0f0e15cc0d680f308b6057c2f780a50c1e198413c83310a36222c24488848fcb2184119884a8da716342cd85450dc91ad66e884b88bfb05d44bf85fc8d2f0cec219427f84fe08cc12287e484ff1fac117885084ef072c03682e90a021ad443f87310a02166c2c68547116221ac34b827f111a163428086970b2a166c2da81b3065a18742f3860f0d261b4c56c827703e2093414888710a5614f213fc04903ea07342808731111a16542c685b503660cb430e86210c1e1844349866704fe21c445a851b0a32228c459857308b6122425a88ac916b09dc1268e0b1b2e229a43fc7ef03d213ba0ecc51b0a32228c0ec88b28d6b072c28086b50e611fa60db87328d6b072c280806d05d212dc0f9888d0bb6072414c81b30d6a216c06784fd07960f943f4485b85320ba444688b10b6a06cc19686210be221ac2ca85a10b1a021c27e80b30d3615cc22d81750f1e1fc6079815e8d6b140435a46d38a36146409688a3116603cc2b9848f0f1d072e0e58d648d2f0ae439840a18b2a163428c80a1116514d62d185a102de364a04fc09f0d2d072e29a81cb0b3616342a386d31161072e29a806d05d216542c68299039607cc36187f1019e0f2c30281ab037206f4446831f115a15cc2dd862508b622ba302c60510b30684065485381a602cc27e47f1810e01b429a86c3039607240f9886b0532) (ReplayFast.packedGroup 6 0x325420b8c8a95672bbc5578ab308262ae2577caef083e10545844aef95ee105c5774109804e108c0844b93801a3702569c50d0a41257e117873891a7257c11788d2902f205c177877a8ffb210411987fc959324045dd80d3134a01023fcc7f9103208cc4164827905a0f444134ac599122b4c1b18caa92df0f3c4b74ac389121302560cac915822b141af8ac295932b241b28c4295bf2e4c5728adb06be2b7a5c9cb9306ca0d8c6644b93999e0d846724987803e107c6e448dd82422e4a43bc8770f7d1e263c487b511020be449a470d8e1a2372499cc7707b20f5c4a347cf87ae0f343e7487792760be444542a7930e0a9c49947898f120c0c17788768f131e2417687ac984b2d0c1c58ca493072bb41af83591909237661288dc880703a4201496d92da260a5e9cbd308262ef2621c361188531de4a483d512bd21ee43d87af05da1e3243dc30305de21ea066c19103420332637c0ef0851110e2a8813308d2110a47bc4830ae50e5647b8d07072a0eac1d38d0a98d7188c702460d8a3218347024c678eaa2e82583c2ff17591836306853e90ff183443f42f785ea0bdc3e248ef98ea32041c78c768be70c342f9415f81e6057a21ec33908791c0e583887e8dfb39544aa823111c91bb637c870104661bb2379c501182918962dd8624831b16cc0c64343868610ea374c0ef080d018e01080628d7f1afc37446f19c76092411a88b88d7f1bdc11986f28d7b06bc63346bb8d761af44b1823111dd1af63788dba8d771bf438145c78d7e171c35e82330d751afe3ad86bf04621cea633c2ff05ad1bf637886fc98c703942124c5d85ea24d262cc0c10d51144600f85108e67050c3994c51837a02cc1f280d0987f16e41964c3d83e630f22cac5950b1a15d261ec1f1052930d62da832c91c708cc4714c3381e612d2617c7550cc930ae673850119c90e461c88bc0917f22fc48647a78f4e243c49e82f50f810b5e2da82d68a1332a464644f189e214242828d64984b06dc0d881b50e15305660d822118a1303e690838f1a79302e6758ccb06c62b823ccc7990f7d2ffe5818d0f06c6351a5fec1b90132032a5fac4290925255e35683e890b3064442c47b18fd21ec2473c9570466239a5f8c26718b92f366418b9b04d63162512c7410e8a08cc39b47b385d60bfc18087b2920306445e6470d836606bc0db870c91bb1d640d687be8bf304442fc47b191ba260a0afc2ff144a378c0af47998fba08cc3cc4155835e0bfc5128de302a91e5617f82eb0f291e9e3d887a705de24023d8c2ff05d61ec25f4c2e706392f7e05983e891bb08cc46e48bf924e08cc45f407380ea01cc0d4404180820d2a599c075166501fe03f81a886e30d3c1b84bdb82c2028a5ddc18f1ba92cb615c88068d0b06f43424af3879e12ca56cc1911775219615f88648da702cc02f86d28be7154423481330be5150629481111cae150249bc937042a08246174937984e0834640460f926e2cb213cc60f057209e2237c46f0969063656c8529031928960d782ff065911b62368af290d306cc2da8e2b08ee0c04512861b0b0219d46db423981e60bfc11c4865822214a40d985b5060e0c842f6861d0c9e1a4c72c4239835a08e4196485f90ca0ddc43442398c3a18842f385f1047117ce0ac85f31b6d18c631884308f0b1e143c182ef10bd1e1617f82eb0f092db62d680f316d92f360d080d2977706840684a25857e381428c8a24813f16c428c84e7013e14ea5d2c19902092de609882f51b552dc60348bac96db11d425a4b619a5614fa25ac1ad096a198c33085e7014a08e611c81268f0308cc3c04b4f90aa08cc44241259b9e04925a3c2b10bf12d0618687868e6b2f6c2808bd88217042c4d1456b8ad61cd2397ccb91b4632322b5c56b0e5d17e60d980f305fe17e2599c16901452cae0108064963b155409a84428e4f0d3c1b7470987e210aa2bfc6290e4e1cb407c87088a872f6c5dd8b1c8a7f150c2bf853e962314a42a04625836e0bfc3124b078b0236da582c2b10d492be61d58b52931701ec1004977931625dc28d891a949b351c68783551a6518f64fe863d149915b62d48305036615b457c4afb8a3a1a9257cc305057e0c8229ec6930cea14f229ac2bf0a6914f628c853c8c8f11dc19a80f70a3a191c0934af386021fb2576ccab192e0d54644462d8c5a0afc159872695d7017c1b94ae99a06371a56ec6950851191e21086470bc922be2dd81b308e222bc7024ad98b6612e2566cdd109651a2e07982b90b661a2c35a4ac9989a0d8c61f4abd823a0a5a3eacabd0faa1e9a55ec0f301ea248a3eac0f70fa918a655e86290f052af607980f510cd2aa66ac83308a7b159c2c0853c85cb0f6c17248b5821e22d254fc05f046d2a760c78454947706e44d24a1b891210b2172c1b505c91a2e0c4868a8c4b11cc31249978b76189645786248d2319d4348492d8b6e12e2495c4c50a4102ee5a780ba8dcf1b9c44b47258e521c94119873091b32364114823f0e7123663ad82250e75047e322811e8a570f9435442ad8a560ab42a042e58b6e0b9425c45e9961614045864129836603cc17f85e9025115b62b6861a916b16dc1ed8da890af32bc5a18b37071e2ce23f7c23310ad1b860a3813f080d1b0e08e82948d670f6c3704607846e1acc361408b81d6022a27fc4ff1ccd17fe0d783070641)) (q (ReplayFast.packedGroup 6 0x92441241bf9abe14046b04113848a091c37f406f80de080a06ece370f660bdc3d5406f951e01bc54a409d84420842037c06f082629d420f89eb01ca1064541840b075235d44e9406f864e01bc5038205071e298a037c1d500de0ea41cd838f074a274c5378a631506009c03c8171013a02d406289b716122a22037c3a913d6137c19781d513a6393c0148a130a1e0364135838f074a01bc5318a7501ba177434480fd1386052c51a821d0e9903760df860b0c8219b4128825301ba0fdc26784cd059e345c326811280df09ac06c850f0052137c19781d5037e0e6c1c783a514de298c5418079088e0dfc1db8a59099e19b403785dd059a03f451a814b043a028a0c3c47916f104d61bb8555026a27f403f8657030e18fc1d943c5885a27d4214418380f2060c1e2417b837205ea03fc3311bca111203dc1fd00f601fa1d0cab915fd0e7e1d0839f16b1145e28b839d0752353a28bcd2d0746344a261cccf19920d64662411f823e06a2192c39b12990a9e0dd89e9054e0c9426184a70b22172405e808f02d21a746ee444f887206a40728e1c854f0a9c01281bb0986164449184a70a2e016402f856d0556376c22785fd017a023c300444f9a92348c1ce8b730c12023c6c3844e8adb017c2b6805f0bfa026409645fd96ce0e8c1cd8b528bdb0af42fe458d8ed20aec4b145178376130c2c683c7064a0a9c1be851701320e2a2b6c2cb1971145e02f812c854f00940dd84c30b2216342d389e90916116c4918c990092129c3098099017a023c0ba81690d3a06a41a6810d078e361c278884b0a2e1d844a482a713120c142f64517949a237c1e682150f92145c4c98991129e15b43b1484b9146225c44f83cd1905184e0dd83250b93314406880af0ae70dfc1c542f18a5e0a4a085c5b50222042c588424f9bb605da0e7c5c9039d080e7278a0f040625a452883270652293c28088c9118a093c460420394a20c9c1028a4304060e5c4e64203843629441788e3d139a0c9c101839714850bc652883270652280c4b4820d109e2134178884b0c26093c50742f185e228ac194884d064e213c4f18573141e093c42545738b320c9c2c883291c7e291452a831b0632105c2b9848f10a90bc6193884f10a216642c882e905e215d442e496983aa0884501494d8d0e0e741cc8b7492371914011810691a702dc469489d87b2227229ec3d910f10c862d782b30642187429e861a91fb036c20b88d18a1a0fe2461c71f0ef603cc4074653827a06ec240817a8c9b194c3264145837202640be4141828a0502440c021110112f60de84bc9133051c2ad82e282bf0ac40af45179326145c4c847c992d20f5c4c6414182820052321c00b1cd518ce0a388c2878f02cc1e3449d81662cba1fac0250f910f062e08054864b12044f440179492005c1cc8a84802f0e745458a97113212744ea88d1082617341fa8017003a007c3218633064a0e6c1c389f314be26a44df8a6902e223f403c8cb7002a037c1e048d188b60e6c1c388d091fb1294251802d007a0cfc52f45cd88260cdc2e683f491a32a6c4ed8a691c8629f21fac4a1094614341fa489994920d7c545444f818626921e0c021193e0f0403c844f0352030c04e488180f20052289c07700290c9625284a3064909462898250886724b46f3843290f316dc19841b7836e265a3fbc3290a5e1692380c08307051bf66bb81da8de325dc37889150a3225d237ccbe117820e345e446f18a2e2bea25bc4c9096d1bb62ac82e68d9f288450f81a880ab14b42a240538b7a15ca000c0550002014a094c2b1025108d611a87ff0d9e08c441046c58dfa1bb235fc6f10d7d08d611a824904661b1211ac7f7046a1b1a36dc5c1097d1a463488566847b1b6c4408249047a228a36dc6db0df10bce179870110ce0bac43c470185fa0bb447e42f3910a0bcc48446db8e0208fc36d4881910a23444aa468d8d1a34ba431c91b10c6220418088989237253448283051235253617e830b1299320e19a8d0e98ef0c042d78dad1c09310e24785788b47047421d8699008e168a5f3c5890b261512491c5c109851bd6491890904921bd2469c0310a0207ac263835d13691dae3b5877b04661dc22d6c5b70b5a25923fec8d30ff92bb64c28947060e1f2a4c1caed130632441a98c9a9003200411988228517039c145410982e20422561c5bf15852d762e086aa8d8714c4361406f838601ba59cc3bd0695226e1d1838916710e2e5ae889b07152e7e5cf8be707360e8c59b4be796760ea46444b9f995a324c1ce8b42973b0e246434b63837a1302092c1b502492656062836a92a300340088064871725441c5839d1a1525465ac838716c5237e675835f1995232e4a987b908be25423fcc7f91196237c1158948919708bc12288ca931f0d4c1af8cd88f9f0f5c1ea83cd131d11560cc845488a3119c23989948293020422881488f8f1f3c3e3468d9aba10545f34605803e107c34685228b8b18141ec85c491cb08ac12288e491c308ac47047c78f8e0f443e648ed837a0f946cc48d391a608ac12288ec8ffb1ff440f4acd8e3e1c5c1198710902f205c410489b87460e245af487b836a2b3243bc87b10ed0f4e45188a107a6226a584c2210a6d2c063fd881b046620d257fcb9d174e104c5cf4aef95fe0e1c1cd8b008a6f079429b4ab99572107c20a8cb29573) (q (ReplayFast.packedGroup 6 0x30f46d340518532234402889c085430a642ce81a3039a0a542c7854d054107b61358b8880a307b400d80510ac6212a468ca2913ee04844e048c5918a007c00e89aa918b279400d89b29103220415a82af0ea1220638c82b1103121fe011810290d31404529484f909e295a3bec4d309ae1df2427c38f14d920060d98800909b069c0d18197033e1b3a425c02f1cc11ad608886b4908b285c1358aa08d1321143448a66908b0e34525479584661e52408c02f00623982405c00913f1200e5238e6314211a2625484ad1a762a4c1d589d68c1b0ae4306460388fe2d8a2b0c5af08f602240af4521808e10ea002c50f0ac2137c29086890c06182c0024801822223c2234c13308d11fce02289d88777020c100433d87760cf23f3c3d90c491f5e15887ec8fa30fec6fd8483174906c60c285fe80ff04cc0d8807e87f3036c1fc47c98aae15d23d9c07517b51e8e23e84bf032237ea3b4c2b310fe38aa3afc105063915de232857683070f940c1432587960c923a2c55711ed17e62da85f88b5b06d43a24255827e09520f8c1f11a0512862dd85ac802f005c5384033894200ca3a6c1b115511a2e0da868a8e971f3c4b645f9857e17e20afc1b302bd1af615986bc8e8b11ac5794715857221a211cc2b104711c3e1868b6c8d370afc34d445188f2114217bc2eb05ed09f615c827c88d311a46fc47058dda0c6237fce1b05951a5e1ec81b68c9706f451343b58a5e0b1219dc33b0c76192c1da85850d2d095612a82e685f710bc16f424b841a092a11ac2fb122508b6116823488a71164229855709351bee37d830105fe1f5a37dc925060e1e8a377c5b70d691b463f38b651a1a0e5c5ad46bf9342337c668838d19e518261e78608826b11741e781348d6b06d435a45cf9286131c2e746bb8222268a34ec2b505821a9233ec2bf0bfd19de05983c88cb30c1c6fc8de31c0915de1bb857682b306bc09981588ad315442d78568852314bc148465782760b7a302ccd706aa33aa1a9ca4d06a60d7c69b45fd8c0a17f231fce110c7e34141cb8b528c9b125c319831c8c7f0e3c1d48b5e882b2f446928bdd082a355a2a3c5470c6b164c2ba460988ba18f2302c30701b917f606e87b3120517be16082bd0ebd171e15987e886230c446e545a7852a14c472045a39002211228bc45d08e611ac3e8406590b60e02001c003007a0094032449d893a201a289c1bd124514260898846899b0ac414f8810893b203c11987f2889b200c42382331049090e382824312c90e0e3ea870f01f21d12166cddb037206a4068808f1b0d0a6e2978e1e81df0944077869883bf0e3c64e409d859a0a6c152829f121d018608b825280070e0c0018061013a1d6c0ef8745055e13ba04ec3830006018404e84ee887f06f4068409d80be152c2f7804701390e0e1b484f080070da427880030d76171c35f82b90939000e1c181f10006004c0308025087e1274166844d05371d1414d875a889b0a7c152844c893b01841b48508887f14bc4884383804a0e0a1ccc30d12810cde6bc8c2a80c307cc012803d00c207cc02380030026027414c802506d201240968acd058a0b2c19b8d8716ba14bc3b583990ffa151414b85a701de1c542148835101603cc33243898a5a14c41644337813a000c19b81f31b4e0da404e803d0712162c11a849d058a168c1a74389807a0da41c4849d05960b141a785310a890e26001800d070700f4030433783e6369c19b809904690cde188800d07061332166c8f50e960ac449741f7843216820efc05f0e3d000e0ef82cd0736000a06bc52d069d000e1b48c1101ae0b34280809d06a2132426e86770c06362c0018369189607dc2fe4003841a000a166c3691a9200f40ef839d16e622041c38d3e83bf348c06b809d0a02077c1038217041a0b342d0854b1852211402f867c859b2d4c0fbc03d0042144a0efc1df06d200f401280151a1e020c1c48d0483bf027406b850118120d4426484dd0cee180c6c58c410007088426f89d1000607da06bc369059a035c03c81df1a9e344c1c78d3883bf01e40ef8d64859b00f471240d78a2e2ddc28b80d716d5077e1cd864c81af145c1cd8b56813b0da404e81e3182202740f18c1b0736184a04ec61306d2027460f839b182502761b480d703be32ac0ee8d511a9e184c6d38609004a0d4401e806107322f2c00f83370c4e180c04e8ce50ac209cc302853305950276350821916d6027462640d783be184c06b839b03ba369c0128369007a0b3403083998c6a0e0e06f80e30c7e0b2a06bc6130c120d4401e839b17ca35c400f83370c4e19041ce838707322ddc6a18d6b00f222044fa838301ae356c21f88d08c9b0e24684463f858a14bc14b46359b6638745974609804a1824309cc0903c63482304c609183a078c6b346098816104c30981e30c1238cc6aa461388162e147198c168c13107c5ec4601888e125a2eec8e5119e08bc4aa45c98936125c2b6c447085108b632c856d045a08ac37d456d8dde090c46a44cf816602bc1c042cd997e078c5fb41f9843610ba002c2cd000a07e2266c03d1bb6097c030444d86d213c448744458b8214b42a643f78b7a15d41ddc59312f50b3e11788b884a714b421c42518a622af2123c3410c6a399a00cc01911a508462268382840b0edc0ec407d80fa0eec1bf4203889a0df2089c1130da2) (ReplayFast.packedGroup 6 0x136e0ca81a501a5129e6c18e1d01090896112879a8483136c256824106c6129a261c4c3131e33941aa8cd489d336244ee44dd8482085c5a583631689090667a836319a1058610381611b5e369c12044a7841a30ea0b0c4a702c22a7c0fa44a783e6090410381f3085e129a254c1f306e5125643e825e848305841a8824109561254254821719ea089c66844a782c20d4426e84a709b612b411384df9876083467a44dd841208545f68c55158e089c62244db95ce083455f44ad9862083466844ab95ce085c55244a99696089c5a24241842a084c5558b7716522d64113c2410452089a253cbeb041a301224acb25042e301217dc07705f607f2237cd910c7d05860b08236882f105c10a82131685113e5c68b91071a2e3a20bcb35042e32020b0c41702c21126103860f0776138410b849e882f105c1f18cb7082e031c06280bf00520f8c0b081cd03aa081c35f8b3300d6112408e8dc506dd112620b80c5086f391c1b7441795d6011c681836c881f114c249437785720ac426d42f982422eb20b0c161042a084c5bb81d703de2d0c1958b7b0a72152c26d4161840e36bc20b80c7018a02fc1f18215041207340ea820703de0be4047840f0332058409d807b06ee2362207c029042a08240e681d5040e01ac01f8d891b0e10bc46c811f06ef2b1c46e893685f300a410a8209040e028c217807500f224dc624832b081e08a4466879705f20ddc1878e531b7223aa207c40f0f810be646382f90f2d10d60e681d500d6361c0cf44198b7a15d220bc1f106e5103e18782f912ca36e449e416982da05a4035423d882a08f2120c227048214da206c46b0fd9100e11b805f03ad089e01784c903d6007427484dd044e175a1f8c02f099226d21dcc7e510d50ec60088408873b04fc00a4333961a359460d8c150a6d0cbe21b834c859b04ac70442c9837203f2150c0f7056216ec17f846e850316fc6cd4043886a11242258071000e2ce201fc043007e01aa126c3d11139088e01180d483ef07dc1118bd708322ee2111c40d081e2f0a0fbcbd317c5048e0d782b1024507b60f683b9112d07b62758222839f01ac6ed80d4800f001c3f941c3800e0b3208fc007023d01ee003807a8353001c22741a7800e246a0d1c007080501ce0038072833f001c37e4197800e1fda095c007138903f60038e0281d3001c56a40d9800e03a206ac0071b2502ae003864480e3001c2d2406b800e06a201ac0070cdd00ce00381611b25006600387f30695001e5258007073a00d2003c007095a12ac00c83511cb6297432d8a8c800f00640358a7306d22974546800714f20ec454c8a4b0826250c317862b0bc219cc055400780d600645398a8d06d229744d38a4b0092001c3448a87094e12ac25483f11cba398c54c89ef142a007c20f894300e2143c313862f0c56261c30585e10ce614e4019896701fa350408781ad133a18c409540ab9496107c00f80f1000e1a2454384a709520fc46ca8ad308521252038ca4b1cc62a640f68a1480d7129c2568830806b275c25484ad070e22aa00cc019000e163c2ce85490d4a3994546401980320ec40f789fb006a2a3400f8e6d01aa01ac4dd8051083e36fc540406b80320ec40f789fb006a2a3400f8e6d081601444dd4035803207bc4fd8a8d000e00d443488c1044207e450240359366273c5468007034e065c0658869016e1bda00cca4b151a02ac01a806b151a068c2c7859d1cc615141648297039a26ec4eb8a9300323982035c3b101aa001c25584ad00d627ec2cb84291b8a0dbc48a406b81aa23141d880d9137500d625484ad1a76292c549838f14cd001e003803500d607cc68189fa800f01ac01a80070b1e1674546854513f639840f786a105920a040cf4035806a01c20e0c501049500d60f080d513de006c01a84ab095228545258d4d049a2a32038c1c1000e01ac0e181cf03e607dc5468a0903c6088403887fe839f035401a8689150e129c25584a9135a35345fa41c3800e1a24543817513ae01ac00381c3141207dc4dd41c3800e03544f78035041608840e1842907e2398c40183a91089070e3448a87094e12a4248831710a9070606a8035095612a40e08a191a9a2a020e0c0d513de00d420b841f100501460f18050833f03544f78035135a211400c89c681b32a340f282a081570d8c4dd4007800e02ac52b83a9154102ae00384ad13be2a8465b884e80e31404549405186c6287432e4007876209cc06c89cb03f228040e084a9095603540288d4d076209cc06c89cb1466036c2868333151a39b405585f7033e26c400d8811000e01c42ef8a30833f12a425580d500a235341d882731466105c2868333151a28b42e788e9145d03661d88273145a0ea451f40ab89be28fa028c035141a09cc4f04035806a09a413380d513ed00d651b8051034e068c0cb819f006a1b3a035c051109900d61d88a8d1cda09ac06c81c3015607cc0fb86a11416295c4ef81f100d60cbc00f88e913fe298411081e3006a073a055c0ab07610a86525824d9cda0d8c50e86170cb902ae546826b049a270415081dd03de27fc4228a570a020d8c2748221071e02aa150c26b049a1a844ef88450752295a004c0091be9014654680d5076209c413682a113f6165c7308a4100a208744ef8aa1003207c44e040518346167452b8355128618bc2ec80511ba6))))) (q (q (q (ReplayFast.packedGroup 6 0x9541b2836119210956568835f15ad090605580d9085107960f283f08477022c14b4237806200bc5fd422991363092112c49f072e316a10bccd115ce0d8c67a42118f92126a106c7130e2e0acc390420b85fa0c2418587c484131e842398916840f387457e41a581860692102c1310e99075e102892683ab01bc03841a5817a02ac6c14161804e1eca003c00703ad01ee104807a800f001c106854a800f001c106820b11b1001e003823702c206941068237000e031410388d904820ddc32a842f03aa19a2106c007040e1682102c76701e61f720d2c0c5018637a20b0c00703e602f406280c3004206940b0820711b208ec4e48241063e0c6c1bb808f130639043998d8900d507560d28552839b156c2bd41c980ae0fd20d2c403000d01ce03980a2827f04fc03580e705cd065607985f2824306540d280ca80831f541c18764800f01041948237000e033c090823b03ae058405d81c9039a07d47258277040a14c42248394839b0ca411b887d10b2033c0eb8161040e07bc03681d5039a0c620eac3290ab207543768285089201c41ca85bf076e0fa20eaca7f05aa09441a641cd95fa04ac1df834a808308dc003887d019e048411d81d702c2081c0e480bb1c8e07d40e681d515fa0efc02041d58632156437681811cbe075462883b708b22fd41ca41d58a3e0d2a0e6c20702c208dc06783bb0b1e0c641938a7f16720e54224834d0a5a0b1a0e4c1210476001c11b887d019e058410380bb06360c7c1938afd03720efc00c41ab837205e2003c1610052081c0e581ab0652048411d8237000e12c408c811d0a6d001e0d58329000e048411d823702c2081c1ad8241159210bc0dc8ac10632236410686ed1cbe089428741ab82c200a410381cb040e058400381d7046e048411d81ab03ea075405d81cd039107562c883270b32174a0e6c4b1065e16720e4c161046e048411d8007040e10bc05d84db159206e42a641ab9c8e02ea003c121047608dc0b0820713920c6c18f813b0372023c05d8ac9000e02fc6ee834c824306ac0b08237039a072412080cf07c621f446c81d515fa06e41148179091e121c03e86d110ae09c409082b109ba25520eac8d903aa075c0d581f502c2073411b81c9040e158c43e83190dda0a3470f81ab039a082e2b1824106ee082a0d5c16103ae08dc0e681c90482033c1f183e7079621f41a8829903de23641088afd037208a40bc8217091e03dc0d54211840e075c0ea806d0ac607340e481ef02c208dc194887d06a20c643768e5f050a085c224842d0b2d07260ea8329046e075c0e680cf07ce21f442c856302c2081c18d831f15fa04ac05782110a9209540e4801484230ca40b08207058607bc03685c304220b9c14280708423164c16c829683ab08dc0eb81cd10fa075457e81b9034a067c0fa8211039a08dc0ea80cf07c62bf405882c706de08fe06b897a8423075c0e6823710fa07540dc8afd034a08440cf81f48423075c2b181cd046e21f40ea8afd03de0d441038161019e0f8c11482170636090405a88d901ee0844173818108520d5427683331a4508460e6823710fa07540dc8afd02c2033c1f1822902f202bc108863e845302bc0b9822883ab075c0ea843684530e041ca41d583ae158c0e6823702c2081c18f831910fa1bb40f7818106a2397c10b84290b2d073611b81d702c2081c014823f03ea07340ea81cb051606e4047819f1b0e08a2145c20702c200a40e581d7047e07d40e681d5089e158c11b83190dda0a2c1144437886e07d211fc44f02c200a411b81d7040e07bc2d28329039608fc0dc808f062a05d43698d8710260b34258829706da1a5434c834e847f0584103802903961694194844f0ac608dc18c86ed050608a62588372844b03cc11482250f8108a611f82290f2d16960b0844f0052158c10381cb0a9a05d4409859d92f60b1a2a6c3191726096c376444f8052158c11b81d702c2081c4e4831b063e04ec0dc808f089e07d401f819f002a361c2a48254889f0a642b1820702c2075c11b831f02de05d404781b90da60e04227824106e60f2c1f388d901ee10b40d5c54d03562552227c44f041a1be22cbc8d90eaa08fc3ea458f90b22bf40dc8315034a01ea224c56f089112c606380bf00d50906258823f048115d61f384bc8ac7081c1dd863f040e10ba2a6c23f0452233a2a4c59305b20a4a29cc007069114de1a680ba832f16f40cb44df9726153a109c2131add12b620d81f6844f07dc20f8c18842f14dc10b84ad09be2adc1138bc08a6f12b45908aa3044e2c62287cbe517820d8c55b44df9642085c5f244dd89d60e4420b44ad962a085c5c344ab81b21012224c57100e1048622482170722048420f8af487230e445e44449882e048420f8aa6882f2c64591838f16350d564cd823f12b10b6e20f841d1a3d082e616820b1679085610a8bbf156a0d5c5e24215842a0d8c1aa8ab0842b2abc1ae8bb4824b04943f84213883e1074694420985b601aa0d5c16105d208fc0d54161840e08246d381608413058410481f3082e112410a821306562dec13784b1048308a445c416182c2082412084dd0955090610a821316b22aac1b18b7682c3058411d4209840e181c103842f02c208ec10484df095a09041af80c514f50826104821518aa31141af836314f6031456342f985f22b82197c045065d) (ReplayFast.packedGroup 6 0x24243f4892084cf099c5cc827318e1099e1338269179d0c3e18780dd074607da208ce5f1b66037c14b43bf86e60efc1b742f78fd22512103c0ff0202081a11acc0315c6333461c8b0919e1002e00581071b0e038c14b40dd846a03742fe82f6846b17f411a80dc85d70bac3d643eb92ae0faa0e8cab306ca07445c1440584a2052434c400b801638e21e8cd87052d0f3e4248846875711e423b877e844f145c11343a39ca61ba437082de873f118423c87d882931ba4729869481db03b40a440eb81d6096a1bbc8b911ae0ae439c43658d1a346c5ea8413177d077e1a683b70022077a1b0c173102509961b0827104ca2e5a1b0cbb304c6319203dc98b00f507660ec80ba86bf172c283408583420212154c2a906be0e9c1d48cbc86bf2d0c1d28b3e864b09a41398b9485770c9415d83a508810c966498cbd071a329215dcc8f0726321a154cc93191e0eac59b4291852209da14ec1cd092d09de14e827683bf124c2028452823f077c6498b9d191102061cb8c9c801f01f4040837f001e047a13bc277100907660ec86c3068d0a8e5ff82a316160d7c57842a386ca0d84690429d853a0aa43a082a30e7d0aa615d82a911e50bf617e886a861f1bec29d8908850f252c26a894884971a1c192839f1a520e8c5aa422788a21f4a0f1c141010106461ec83d1123904560cc8190804b0f544934003804a000c0338b2b007a031418740e7865200d408a4003804a000c4ca822c80cb2b340f1873b04561d6a02ec3cf113d00d6073824a804b009401a8023045a01941f38951020e21fc02cce1b041a1bfc27740258722152c1c88059045a009416240598722152c116805900ca0e4406480c1006a008c07883cb00920a6471782c5039e14bc143897b00ba16920fbc22703ee107420842b585960b142e0852f0a89078e122895e806b00d41c882c50a9500d61168035000610ec1948065019203042e784ab08290176170861306ee078c1d48b26806b01741c8822d0b821ab423e80650192030401a4277856a2b3201ac5c10a9610a402a8e2f006901761c8805d0a9500ee09e8416804b254442d8065004a369c4be8d870075017602e885b00060e4411682770ff10b3e167849c84ef0f142cc405d80060b1421d83910a5e019411680c9018201744bd8277085a163c213c5c90c7d09de194801301b209dc213448589b2175a20bc48503550e46165820d09dd0ad615a84cc86d7105c1c8839707522eda16ec107011701bc055403b81920304194852f007610dc045825d05ba087a157c1330cb109de1948d8712f201ac09b849681d703ac073827704b10a7615a82af053a1d22146c7d50ec901961468003173e0b2c116836b0bb60192167c553048a0b3a146c00306d60adc146445f947a174c22f43ff8ada10b2129c3ff04a50c460dc83108aa7243c11588c0889f249c1e7891e851b154c440857b12090836146820d089e2cb441145e1832e0b12187c36b056e1fe2181c30f0606244a2efc0e318dd0f1e3db84fb0f2d01961e380648bbb205411987f48bb30f5c1e688328b330adc2ed80c11c1d136626c859912c5175e2cc88208ba728f44de841b1ad916364b988db04662512275c5c10a8908be275822f048a1daa28ac5150bda16322e7c5dd160113ae27587c08b4b1ff42508a6b0b4a1c44119871e8b4b207c38b84a114d516763be87e309b21dea2ccc4d709a6208a275c76b04561e6a117c76b045e1e5a22fcd2f083a349a197c40b065d0dde6b281e3183506460c8817680ff117c03f400584d2001217ec4eb0fd50bb617687848417082c1bb42ed85fa0bb2085c2bf0215165e2df86028b2316c470b44db836623c21c1c40b07050e6e26d84770fc10e1e70684db0fa5077e1c3839b03bd0e1e65283871959163e214842d090a1022118c231103515366748cc9083e2eaa118c6c904621fea0cac1ad032900ee01d830a8a9304c46fc43078a92153418083070f4915ee15d87428ac7361c149455b8ea203cc3da44ad805635ea208c411095a34722a9c88110111536486830d0f7d15263f0896105fe24a229dc959061a1ee2225c49b092e112c214453798a62c3c6b38d2516123072290c7570e9e1d6439c86090ea5147e45c88f91216243430489068a1f0c4c56e44ed84322fa2220c38f19410e2e6408c79073631d2125c0eb00d50196032838a8287004c0a1844083d731fc0f58ace805f00bc264824a89bb1374276890d05ea24ea276c98105fe23fa26ec7bf13021eba26dc47908f626620aec9850f962bb44a385ff08f6378c0ae449f8af21f2424943998b52146429d4235846a23e217bc2f7073110e66c48438844f30641138d1903ed116606c8406811b18b4046444f857e2c1221bc0c9018201aa201c1d901750e56436839510c10dde1bb8b4111210fd60d9832186020c82040c08106fd0fc6047809500290ed6238889085930c7c164831a872b0c1c3c1437786020bfc3c843598e0a0c7a1aac52104a102160cc80851b0d0c16105879f060a1ea21a9c45d08e61dda199c08f012a0c2a15ec47105790cbe498841485db0bb4181879c86170ca46c3801500d603ac14b4309876a1512173c25b14450b06239846b0ee50af623d8778856f29341a98cfd06b23482146c69d051a0abc15b875c851b1a9416082bd0e810a2e088869a84ef0c9c0354255958a)) (q (ReplayFast.packedGroup 6 0x77c07b8665115a10344464011800207bc00881f910260874014897b058e050c0cc823a828712c41418d87011e0d62008c001043a0044090c4a900770a8c00384f1112d00462b78001005208740ba80c700e6028c0e5807706320d6414181428003000421681ef0242000400881dd0075060600387248077081c205887d019e02d410983ff07760df41f183e5076e17246dc80bb0f1200ea090c0010022087c31f805187fe1c0201dc303038201441d4823715cd004600080110076033c038c1bf15f9004600080111436071c18f4011800210a443e81ef00e20b0c5f38181002213b418f40118bb610b421480cf12f6120c2968409002203bc17383e9069a064c1e48701019e0fa41d780b50a6e02ec12188bb04d6150a077c3e30e4d01c6000842d03de0a64163856d084e10b4214874505d2033c1e5885901de11242988409002201c41a680bb11761ec42ad854280e30f8c038836e81df166c036850f052d01c6224853107620d3a000c87d000206ac42c81b9134a04ac06781c700e22d441f3848104ea13ac1a5852d08020482038c00103720b9c43e800104be071c0f781ab037203bc18d8859134a04ac03882c308de21f40d58491039a094c12d407186de033c18d82c7072a0944036807081df21f442c81b9134a04ac18a82e706de0d3c077823f058d03be077825d04a1094e43e81ab06de1244129834e8433133c31f4121882a02ec2b84001800204845f38419038e0862134cc0b0b19048600081ef038e048410cc20b08a6077e00384c88243033c09081bd0502032c03e821282430b1c06783cb10b20a642bc82110b160a5c09083bb042504860038405065e0e72000c29900020b0c2ed8be705d2033c42c887d038e0c7c4bd80530a5a08640ef81bd050204842008415000e117c39641df819e0f2c43e82e707d2064c0ef83c91c62105405d82f684330c7c4bd85bd07c60dbc10c80d714fe0d6210cc54504b6004406b4001819e00040de80cb043209a213ac34b01761bc40f68d6884d309a418f4219800206f406581ef038a086470e84cd037a032c06783e710b202d409080bb0a6e1bc4134c281037f01f431f400183de071c00082e9019e0f2c42c887d053202d4163831f063209a4409829705aa06fc29b89310dd210ec22b83b7000e0f4c29a82db0e6909a6163856d06320c7c06782e707d2124c0c982750b3614c414283bb14fe37f2000c1c703de0774067836f07c60d4417483cb10b20b1c18f831904d2204c14b82d500020f4a134c2c706320c7c2b6849304d209d6036844884d3166c298828514fe0d3a0dfc2e9089e07dc1348275037e239c29f85c71195117e44986290429084e27082ee800302d422f800705de14d428082130fbe146c4d78c211626315c11080008a6b1cc445688b10a6a2232108c211092515963aa87ed0ac91386368822504e60daa177c00707710946128834e85d70bbc27082ff05d515c600388928adb15c42e145658f3214fc07c88be8aa7156420c42f785ee25c229fc27511c6254a26cc4d30a7d0f4e00383b907a60e7426c888489ff1e043c7439d873a22143c582ff10cd136615986d5116113265a788a28427084c5f041c18606167c55d8ae5157e2b9c26481c086070c0c668402f986e33b45708c01005e33aa25dc4d909762f02270cc5d0f69136626c8273177e2e34557802f16fd13666068d2f15ee00bc62344bb84e634c2181cccf15b62fe40178c308417082c18142fd800e0bf21cac4bb0b850c0e1818394896f037411242ed85da21d417a8786894f162c31a4225844a1382090c12110fa136222ec87d06b10b9e22e80ce80f701ec173444f9c421d7a0c8c191089d11765ef80ca850f1214143424d905a139c417400189fe000202ec24d00ba22b2228c513092d0b362578473059910e61d2838f178d0ff600983fd08710c162ef825a86070c0c18241d197060d9425b81d0873b22143f488a0850b073414285d4853b0a7418e4107804e041a1cdc6cb107a092440e4243959631cc5f78c23048631a2028caa51696014459242bd857a11443bf420f841e1f6c3f084650fb107ee16f81fb07390e1e1c38e0d073511462398842859b1efc22e87bc83c301a4187402f83c200ba0cec2cd101500ce0ce803280a3007402843c38f9e1142107c473078500161078004862302641884253822e094a199c1b90665070e02d84a6831f0ca40e1402f8a0200ba019c18f00650146264805089e713cc27a866c8a77145c0a98151162d14e66ed817c81ff040407f80148a2f2e6c63e814f1669127624e86a484cb09945e64507997631ec1398ba0893b0ddc15f873684af00d412b43c388f61272123c34d0785090e11082468227044c121884685b318146654071850a0b6403841a7834e05da185c30b058d017e02f800289b3269429c402587ae009226ac5bf0d59133607782c6893b119c4cf446198c610b2104c2ef0411099e1338bab19d209ac62f42418482163a212c42d084a03946d94453881601a46f7420790fa081c12f44518e960f644b74441804e153c73480e105bd082648c8905122e082434b441d8a9e0e7e2b280df01c212c2177c8fb120a0bbc3d042278a2e0e7c113422b845e0bbc20e88170456232220ec2450bb9105e3ca8233117a1cdc45b8c070f25104e5c58ba9175e2ab45848b7c84d3) (ReplayFast.packedGroup 6 0x341fe40e980de03a20fec2c3000507de037841c83db001c37381c70ff107ae0de847d0db507a61108bf283cf000416240638a76145c59f814d174500e60378000806f018c4f38037007205a20f2c31d0e8e037463c41e183c2181a005c2c7059607bc00541e1838e08b20e8c3d1052e025c42c41cd80020b2a040c229195a020459d41cb83d607a40f38ae48383107c6e641bf83e600020aec3170af2310c0ae8c8d197606fc39781710a0e2e8420f86f4837f026439741a9864a2fc45d3415d862e05743a385bd0a8d067647c8dff1215059624e837705660ac439e415d8536050e0e3820c826706e404c82e682432d844294107997632346588511174103ee37c8439177a0e4c5db40db811a0aa2054c0db0036131c33c864109e619b41a083f906f602a41d940ef81de000418482ca81df0ca471682c681cb21f4070c1390005035e09983f28157000c069407b82e2107203bc077001d01862118e32808b0a44106403380662dba01dc74710ad00ce0198af91a4500ce1d383a516e500be23e83fb0f4612fc2c98a9c805b225c36c83e11129003e45687e91119000600780cf0002003c04c837300750006007802f0002033c0df83f7037e009c2a780e11cd2021c1b9851301e20a64016845b02860a8c06e815d04120cdc25087611292057c3e6402d80d211842a7400f800200bc161819d038e00b4019800f008a05940dc885905ce2694095836f0056035c0d480ee808b067401681b900660112007c121078223b451c81b9001e2f9c35181651b0a0b8c112800701f5011643e817c80670674017800102e600cc01fcbe700a500ce0ce800102c605cc0dc802d038e00bc1618be70d462164173807b0256039403080ee805b071c0ce81b9005e0b0c00081dd016a009c05f8033011e05bc0b880ab096215e40838015008a102c016803f06de361417d81c10176218a0e0c0bb03810676017800100d200240e3819d03960f8c1b780d7005636cc1fe80ee83970fdc1058c0b03da33b20cec001005e0b0c0e3819d00d21074004831f0b7a01543a285db060a03bc1f4834d0cee1c0422e419d883a01a40de88ed16ba17041e08a2707d60c7c105847d001e08920a4c5b3029101e60de8ac2805f00bc000807900d2086457e4079833a071c0178001058e07bc43e82070c86397c2088593094e0b8c10581fd00f10676017800110fa21640ce81c70002190c10080011cbe071c017845c833b04ac57e80af01fd058645184d3114904862468578805f04840e58001005e12a426f81710af2023c0dc8161120206744d280ff070200641ad81ed0de234c46b7838d1a8900be00080990242072c0f7821b088200ba090c001004e02fc063841d006601ac04785868233046409041cb800205bc0dfc21d09bd05ae07580f3030105262db88b0828719ec44c84968277001c44587ef115904de0de80b307ca034a090c89707b2225208cc3d507ae22b203bc0770dde222a03bc5b909b501ce1c3856480bb217444882331165004648781b7124d00060398011000201dc0e3802912022eec00381f90772046409081b9011e05ec09589a5002a122c02e85df04cd048600383b9041603ac6dc82f505fe21d208cc00715be0cdc627402f816a13c43d3802e80ef01cc0088001005207bc05f80c700ee071c21780070232082c07d86570cfe03f208cc0070772060405a841301e603ac047811902d23624120411982f635fc35f40eb800e13fc3c34079816a00ba03bc3cb00e60044000802903de0a642bc848908b6123c0e38b33014601dc6dc80b5000e06041dc82ed000e104c0798787036e1e32039c011000207bc03c8bbb00e615e40bd8121177605ec2bc821b03c203aa039c0791202004400081ef00e60464090808f02d208042678137016a001c0ef81cd03020ee425d833515de0e8c07b801d17060d9433281e4826f077c05a8007030206fc1dc4121841610bc09041198132086c24c8e5301ba03ae05a83370082104a039c07912020044000802903de0a6407581f9023232640de807282332eec6dc8901023205b40b489a5099e050c17980b5000e06041dc84bb00ba0cd457780f7003a19945c081e517950466090811910ed048605a81df0a9a35e41c1841281d707bc0088079177600040ee8099043638646f5845b12020a64108858b0b7a0b1c13d8297029203ac26e81198f4e105c61740eb95be0cdc0e8816a80f3004400081ef00f215e4075811907ca32dc090817b0ca604dc20381ca824315e410586be823300a408c817b027607da08cc0b50146082c03b8387046903ae2bc81ef016a026410d830f046a0e1c1f380b508260c0c20d858d070a0a3410b855f0a0233da03cc001002200a40f7807902422ccc25880eb03fe023c3298d89080204620ffc20b1bde077a075c029166612c406380bf093612440478d8701d622640fbc1ff039b02d400381df03020ee407d81bf81ee104a090c0990436126424d8e5307ce03746f7826880f3000406380bf038e01e41408459023310540ef4079800207bc0088029038e07e459984b1018e02fc1fb82c7051210146c38119066612ac03c840e80230044000821d024100460df842d000206fc008821d0052031c05f831f0592023c6c484ab039707dc0ef41bf8022000410e86ea8023000410e80110241050e00381810772))) (q (q (ReplayFast.packedGroup 6 0xc4060847d00d2010201dc01d0032034418f80eb041606f425e80c103b62eb40a680630156098c17e4031803231441bf80d1003a001c01180c108a20234040402380be034400e831f041607b400c8c51037a000c02d806b09d20b6200ec01918a2034400181bd00b604e415380c1041200f418d8031004600741be81c3010a04fc6d8803a806300642458e1b006100f60d3848b02f900660688003037a015c06280bd01c2006424583f1098200f401a82328033031406881bd0006016c02f820b063e028c03a818303da006426140e1817a0314068802301b60c7c02040db818a0a9a020c20b175a0cdc02040d18006016c00585bf01a2192c2a580070afe02345d040d1837a316406a40cd839a13ba05ccd83017a00d2058c26f04da2f72055c0c1018a032401a8c61029e2cc2050c6a70199008623e8020812b1f545b84093836a16cc25c86630c9e389c2f38529196a0d7405c408f8b7a1d1203ec5e1059501e604c820680ef1c8c273871e808710ec34c80430dd20d5200fc369003d01c61ed892c808b17bc39182bf104900f60dc8dd907e205fc0808538804701a40dc8022806f03cc5834031800e036a007c4f1001d005e00b8670805b02ec1b781ec801700f4005815c805301e401683dd07be22b2005c03703de07cc022800b00622d4401483ed07de00f418b81c50af2310c2538071012605b41b783bf068a0c2a038c3ed07de04541638343052e0cbc3624029805212a401b4029806e07cc0144045801600c44bd84a7102614b418b8487091e100411e400b807a0c5c0158c43008a25ec005404586c2129a01ec0310c0d00de01b8031014100de18b815d07ee0b2a018c03d037200dc01880bf011e025406280990af2059c21a8201025900f601b8031017e023c04a80c50372052c0ba8171090e123c0b48d891b0e068c2ae806f094e387c3a38507020d00c601b803d090e01c4018803d02e6123c01b80030182088a01ec1b9007a35f40be80e115f900f601880f1006e0f2c0dc8b5105d20c5c0b1803d07c60864173810d0092001c09d8181077201dc09282b10b6e223201ec3170062058c18a82e9000e00dc1e58b51007a017c57e80b1015e04ec0c083b901fe06d40ef846b0fae12cc43a88511106197c31e863b111213ec1ba8456807b011401b4031806200dc243848f007a017c57e849500fa0c5c00381810772077c07b836a807b123c243803703722d44173800300b6015c060824f062e077c1098414806f06e401b80d1015e02cc01e84870ae500f61258037806e00f405e8372806f00f40588037069600f405e8210807b06e405580d300ae017c01b808f012a07441a482b703d900de0dc80b30156034c369803702ce05d402b80b3011e02540dc8d8303a203641238105193d00de02b80b3011e02540dc81a5027207440bd8247090e327a018c0e503550086017858b0b12068200fc3b7007a0d2a00ec481027a06ec0bc4017802e292454883a51509005e5248237002e2a5c00f89b9003a00dc4f68021021217340e08a770c4e111c33c8d3b00620edc52d40379372007401b810986c62a2a01bca970b9a042453b401f846e005c062801f06a200da010ca91071e299200fca91002e08dc54b802113da007c2e6838f14ee390c5324021804205c41108102846f275454883a9149100c625284a300620d5c19f423584ee0bc410642338b12288a0c6c18d0b9d08a622d84d4844706e409c80c5034d06360e381de804f07542ab837c80470b740118027019502a617a8548809f06d408885290b6224b42198da90cc6197c01886930c76044429481b5086625742d88e0b031a1ad46d4850d003602a402741e789c624aa037c06f03cd0886037839e843301bc51d41cd80de073201bc06f006d06fe03781be842f01bc12b41a780de069a0b4c06f02d100d60378034842701bc22c420980de10da0f4c06f0891079603784b0808701bc02141cf80de073a0edc06f044500660378018834701bc0d1419f80de067a095c06f0255036603780d883a301bc68840d580de0352035c06f00d506866fd83fb08a9064e1438485103106460d2800283130c5c621416f857e30d20aac06f00be079a094c0f305fe2d1c09487e9031201241e5868f02a90486269812080ab16f402a411f876e0d1a071ce470d32371203cc02d0d661b8a022cb5107d100a615181ec800305bc00040058bb2209a000c001041200a470e80e3033607e416f8001008a02c405e80b3017e02bc0d0809900d2001428986a900f2162c06e856303ca1d1c6138c810a0a076c0f488c0800b038c0fc819108160012000c06f0052387407180bd017e02bc0c98000808b01bc0148e1d01c602f405f80af03260114000c00116922ba416281cd0a5e0742022c0291c3a038c05880bd016602fc0d0816f04c2076c0fa8045099e047a0edc06f03b617d2108c35b03d9076e2c586a903b60f0c6cb8370841301bc0c980291c3a038c05880bd016602fc0cd8209033e365c1a780bb06da07b20b7c1f900523874071819b043a05bc1ac4209817a36bc100c06f037e07d20a9c0af1b06000a0a6c14d17622c8c0a98be0829b08040a8814d16e908065a6814f19e507fe1e7882e800b352c6258c6d1a92001467140df9b66397c06f82f0834b01bc0d2407b80de01ea06bc46301ad04fe193813e801b) (ReplayFast.packedGroup 6 0x1164468731036621ac02788b10a5217e43b48044809f04b402587310586223443582b109dd012e02088ad009e2d4402c888d00961cc44358075012a122419e404b858e012a02cc88d05d20104456804f16a203ac2df804b053201b40d7886b063215640ea805908b6122423f88a3115203e40ac85eb014a194430d832d186a15f445880d70a5a229a02cc041115a013c2df86ad0c0d013e435888d009e22cc0258041115a0b1c39880590dc61a8c2b080ea809f22344598041115a013c24088a90aa2122c451873108b621ac28e8c76809f22cc02786e310d60166398804b008222b400482c716ba225a027c0eb10e2012c398810f08b622cc14c888d0b5e17fc30e85e710d6057c05b8122809722344388731054a13ba020c73110d622341588041009611cc075404b801611c44594045808a03aa020c86b0fda01042724045801622ca020c7ed001601d200ec06b04c9006e025800b0036007423b8112803b173c00d801d08e20104038881e80830164025401d8a12006e226801b08e21ff200dc04b08b6006c00e804f008a01040ff404f88b6012c0dc86da803b116c02581b9003a1b6c2d1401d80360074022c4770b9d007600d845b009620dc022801d105e01061f389e8803b14cc19a82cb1921006e226804b1c36168c22d85750296119400e804103260afc0278021027a01ec031861d0bce193c349805d049a20a441683f5022214a414584311b1a268c00d8d951c9223f202ec0630c3a193c269883905160d74713404f80ce20aa00ece1b0b46007438e881d0c1a203200ece1b0b4615d4010813d00f600740278719041a1c7c1eb805c809f16a403182bf009e187430f882910721a4c34083d709ce385200ec07b103220841eb85a3041a0074403407b85d205141af404f8a5206cc15f810b05ae03c417486528097012c15e8081009e01ec232847b0eee1dec383877103d6139c0d985a306421db203dc45b00960af4040804f0aea1dfc4238723104a119c2dc81ad107e01ec0f585a30a5201140ff82d702a21502040c04b07561dcc23d8836809f0214025847b0a11012e027804b0ff901c636682491081012e114804a80cf134c41e404b811211e4118808908ce01c41cd804b00421c6c38b808f0b46010429486bd0e25012e044807108ce0e6c025808f0101012e04788190d8e012c0338193161502062d182bf010101c62df846708f201c4355839a80e301c41f3859680e3155c11880710721022602787790b7e116c35680858ef61dc412486c081030b2c277404f88b611cc1a9846b0582155c38381b500a6168c2d9877b07b224b433186370d260224040804f0b3a021404982ad074a1dd43b7836707f610f2027c5a30e0e1abc358804f0eea1f441c484ee81131dec1248770810b1dec2d1859d0b22020615f877080f720fc010883a80eb0bfc07540718912014a035c0b1035100ee01d8002803f017c00f400180020782031c1b302dd0106020871e80bb007438940418e42134c38c403d80be02cc5b481170236028201dc0c3017100be003805c80530f8c071836e8033242c48984430f3d00260148351000e002400c88ad0232214c33586231c0a223200cc02905721464003800909a6183400c888a801300a428c855d00120c7c1058cee801300bc0dd8e07005214640048007011a13bc163812d0aba00ec0d983011b421834677852909a60c6c453811d01fa181c0608038807722342698d66805f00a40178519000e358c01d8477110900ee004800706023814306861d04f20582014c009005100be0038519005e35a4273888d0e2a228a017c5a908b6122c23e80eb032a08e44444029800e1b944584009801200a470d800703be147407b833508ee108432486231c0a22342738d6880531574004813b036a001c1a8802f005200ec44680710cc218e442884f907b606e400782e7076a139c04382e5075a0d8c2f4403b86a204ec00382b1060204643f44029800e1b5c158830100521fa2017c0b50c0d002600380eb01e60c34004855d02760c7c3878bad05320a7c15880df10dd002600380eb01e60c342ae85c1063e2eb43218069001200bc35481eb0d5a14ac03d837f044900be079830d0dae0ac42ff85af0c4217c423486df005e200436e40098c8600242ae831f01d60d4405a804b01360a3c0448aa48063022c0748d830195008e01c84ee803f0724001401d89ce16ac28c801f013e142c2c0801c803f14642c285830d220e6200ec6830acd00661ed8120802701a4633400f800e003c2a5800f011a13ba007c013030204ec00c800702920a6402f80130232000c17782c7003a015c02d804914d603c407980eb0372063c09c80bd02ee0ba4007401d8026006402f800702320a6400182ef027606040a480491b5229ac08680f3041204e40754019800e07f414c801300be012408c82ef03da04ec00c801d00161894075401d90de1ca445a888c8033012409d818109421fc4281866b10de31ac43940138b42004c00c8c5108dd006606d80130006016c709801318a23644068831f04160892009c0d1000606f402b805b0032314400e820b063e001c07580130332066c0f18141039e2eb400f80f305fa217c66f401f8e6215ac3954013803a0064068831f00be082c0f680030026054c0e1843f003e0b62009c0d1003a0c7c009803b0046)) (q (ReplayFast.packedGroup 6 0x5c01780cc802f008c00883e300120f2c00b80270f6a24d44a482eb0ab611cc01f4027802e008c0048041009a009c02a8d688083005429980cc804f005c011803d0e1a002400a83cb009a015402d805109660114079865f0ca201041ba802700b2135c01c877080b700f438683cb0eba1d6c385874f011e16dc29e82f502621d5c3308555014a01fc1cb896a80ab00f438683cb00aa1d743ad870b0e9e023c2db853d05ea04c43ab865f0e9a15541684055807a1c341e584b30cbe1854028827301e609ac3e187ab0d3e023c3de4051879600f438684b30cc2029443d811100a202a43e180550f75014649f8055127101361668473011e1f0a020c7c30f56023c6ff87bc804f0dd46074017804600f4386840b00220f8c004855d079624143a086b90d6e1e7c47c890f08e60c8c2db853d0cc6197c33386370ca2009c352808f1216067458e855506f2013402084d109ea005c172838f09960d9a026c009004600443cf8473007a1c34487853d0cbe19441e5855d08160f8c48287410d721adc01386a5011e06741ba801500b235a401c838f100e013457b40418a46143426240278cc61a4c26c84d300820b4a011c023004e13ba020c5910a4a149c0f34027800e005401c81cd005e08aa011c009079606dc22d842480271fa400940118046001c00880270af21654101807d02ba0df4223848300d20e842e740278022002400a805b00a216f4020806f0a5e13f4013404185d2001c18b8313079606dc6c88013011e0102028c00900b6004400a81cd05d20f2c0db8007062e004c028848306f90146028800680b7001c008802308b625fc40980270b1201f4028c21d055100fe2db82048023005402881cd07ee004422d803e80230ba40058007005e16f4004803d079606dc02d8011120e1e7c47c85b709ee04c409a874d12161d143aa405b80120ba41e581b70016001c01785bd0046016c4a7893d0f821d6c05485eb014a194433089fd0b5a256c3a285ce80b7002417483cb036e001c017800b007a1c342de88790cbe198432880a500b61d4c385874f030e27f40c687450ead016e1e5803d00161c3400488790cbe19442db82e9036e001c01785bd18661eac3db89fd0f7a1d140348755043a0daa028c023000e057442b81f700a101666618c95071e329a011c015004501061ba803d0e1a001c1e58d3b06fe087c32182e9174206dc28f8521008a03cc4968df7078d002600484ee805f0c4c2a94009802a00e401e87fc800f002401e80150796001c096806d05de01040c0800b027606d4075816b0b6e11cc1988661014a02a401788750ab2016402d886f032e223c34584b5010e0ba443e8db9077600e442b405b800e0bbc0208181007a04ec004800b01d600bc1e5816b0b6e01b423981b50662198405280a910ea156402c86b5110e09f402a888e80b3023414f819710dd00be15887e680130bbc01e80150796001c017813b008206042508471036a002445783e310a2220c27c80ad13e20ce40164051809e2e82021c1b905ce00f61f2801507ce0144021803d080607d2028c051007a010c1f383e5002a01640ec82aa80b300f402183e707ca00542228347017501462778043802a00e415a403d87ce07b200ac003037e152c00a400983da0604004802e80631efc079890c802b005406281f1000607cc27782e10ba21bcc0b240158006015c06280c10192005401880830c7d0056062863f0006015c02d80c10192020c028818d002a00c406c84148043327c58f401b80560352002c22d1042017441a80050c96006c3bd871f108216ec021400580361dec38f88470b5e0014420847500790016001806300361dec02e88350e3e00142ba81370b4620b4419867d10ca188441c861900420162031c01b0ef6017441a800300c6001409b848908fa14544198847107a17fc0c2857680c7116c00d877b0e3e21042dd803c8037006c00285a28037019438f82bf101e0c04702861d0c361a4c33a801b0e05017638f806b108200142d1805d16a2211c38a880e80bb1c7c00285a30b6a1dec021c01b007b08e44074005800a018c277884100c600f40338834807b04b403185bb0e3e06cc021805d107200f400d81b706620ba433583f70c46211c702880e80d7018c033c71f101e0a84236877b00cb002c42340638c221c7a002c0050a950176410880f00c6170402e4063901e208438f88410b760ac4001812902661dea02ec71f1c36192c0f586ad0ef6211c41e845b055d00f625783cb007a1712021c01b0e3e0014420812d00060a646e187ed0cc60ba42f386bb00f2230a002c00305321c7c0d98b5d026e010c4198839000a017441a4005905a1c7c088801b10660014031877b01ea049c2f185e506760294053818b02ae021c13f40638e3e002c4238647101d010e0018137106617040de82990a260fac02e8043058901762e08e1b0d0a01743bd81b1108d01762e08e1b0d0a07ac3bd884700b315dc41e404f80ca08bc07982ce80970be463d40458eb61f04079890e808301b402088ad009621ac398888d008a229c298805900ea013c2df81d50ab2181c18c864b0129013e435804b111a016403a80eb008a229c398804f116222cc18f8195012a37c44544059808a229c025888d0e6221ac02788b1001622cc70283010a32186c33a8715114637c445484650ad1) (q (ReplayFast.packedGroup 5 0xe0038001001e033a000c00103da001c1514001801e002c000800d026e24cc0f683d707aa1d9c01282b100060014003803904a9003600581ed07ae000c00280010166030c048803b00ae002c0f683d7012e0264003801f043a07c410d8d8301ce07ec04e87a70715000600581ed07ae0f3404880990f8e253c3b1800103220874006400183da002c3e781bd07ae0f343b1894f01321f1c00380d3043a0004006c037123d000e0f681dd025a000c00583d5079a0f5c3fe813711c2253a005c00b0092001c1518010801700340054011801207b2006c1c70005002e0038b028013001c02f8372800f0024003820d0015001e0e3800680130054004852f00de152a005c015019900260048015000e00345fe800b10b2133c0088013002e08d442b4017801200540fa4013802a002c42c800900220a4c00681b910fa067a008c013002a001c0068bfd001202bc005887d10b204ac256831104b21a5414a801500510026004801501dd002600a803900260554003800d17fa02bc005887d10b204ac10c8011001200f42c4836f008e094425683110d2a10a426785fa802700540058043001b002c31f8009002200f4300849b085200440058009000e00f472f8013001a0f8c6c8829d043d0036015806902060034009811f002a00b2009c0110056018401e800b0012125c3268633096d0046019800b800e087400380bf0132031c00d8091001200f41e5800b00222eb4009801700e60f144774017802a072c0258bad000e031c05f8009144a0074138821b006a33e472986a700ee074c10b4013892e327c35f40118016001c05f8099018e006c004803d07960c1c2508013092e327c00880fa8027001c04c800901ba07e47294011860e1c3424b820f193e0cc415d865f01620cac32887550e120062005c007017e0264063801b0122025c004803d002a00e40378d8703ca002c06e8147092e327c02780fa8017001c04b8091002a01bc6c381e5053202fc04c80c70036002401e83cb175a01cc005845b041e10ac0a380ed0d7d002e00380bf0132031c00d8bad012e024400a806f1b0e07940978039053200f4386808700120f2c0058045002212841988661014a25ac3e284e7089633ca008c0310eb1002e00380bf0132031c00d8bad007a1c3404383cb036e075c61f86210be2056c12287788013002c0048143000d002e00482990a95002601e8015079600240088017001601a401182e9002601bc0e6852f004e014c2ab8227036e1d545f08bbd01f60ea4010402785d201a41f180150796116c0f481b7077a1d5410a81ec8047002c00b803d002a127c2de80cc802f001c0c48007002a) (ReplayFast.packedGroup 1 0x3c2002400181ed00160f5c003800115b2033c00f81f103da0adc2d3809d09dd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18982 : (runProg 6 (evenMask 217) (s18982,get4 s18982 0) p18982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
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
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h44 h76 h82 h87 h88 h90 h96 h102 h108 h114 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u82 Z2571 82) 113) 114)
  have u118 := (R u114 (R u113 (R u82 Z2574 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2576 82) 113) 114)
  have u98 := (R u114 (R u113 (R u82 Z2577 82) 113) 114)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18982 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5220 u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z1072 u81 81) u87 87) u117 117),Z6308,(R (R (R Z1072 u81 81) u87 87) u117 117),(R (R (R Z1072 u81 81) u87 87) u117 117)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7348 u44 44) u108 108),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3506⟩,⟨⟨(R u65 Z238 65),(R Z5363 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1369,(R Z6672 u122 122),Z1369,Z1369⟩,⟨Z2378,(R Z7641 u118 118),Z2378,Z2378⟩,Z3823⟩,⟨⟨Z503,(R (R Z5529 u90 90) u120 120),Z503,Z503⟩,⟨Z1513,(R Z6861 u118 118),Z1513,Z1513⟩,⟨(R u24 Z2872 24),(R (R Z7739 u98 98) u118 118),(R u24 Z2872 24),(R u24 Z2872 24)⟩,(R Z4886 u120 120)⟩,⟨⟨Z723,(R Z5780 u120 120),Z723,Z723⟩,⟨(R (R (R Z1920 u97 97) u102 102) u117 117),Z7061,(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R (R Z1920 u97 97) u102 102) u117 117)⟩,(R u63 Z3237 63),(R Z5073 u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5265 u96 96) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1130 24),(R (R Z6476 u44 44) u108 108),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2162 u44 44),(R (R Z7397 u118 118) u122 122),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3618⟩,⟨⟨(R Z297 u102 102),Z5399,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1398,(R (R Z6712 u118 118) u122 122),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7663,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3874⟩,⟨⟨Z579,(R Z5568 u90 90),Z579,Z579⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6898 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2990 u50 50),(R (R (R (R Z7760 u44 44) u98 98) u108 108) u116 116),(R Z2990 u50 50),(R Z2990 u50 50)⟩,(R Z4935 u76 76)⟩,⟨⟨(R u79 Z751 79),(R Z5867 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1939 38),(R (R Z7113 u44 44) u108 108),(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R u127 Z3260 127),(R Z5105 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5307 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1198 24),(R Z6532 u122 122),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2300,(R (R (R Z7448 u44 44) u98 98) u108 108),Z2300,Z2300⟩,Z3697⟩,⟨⟨Z386,(R (R (R Z5428 u87 87) u90 90) u120 120),Z386,Z386⟩,⟨Z1414,(R Z6783 u98 98),Z1414,Z1414⟩,⟨Z2504,(R (R Z7686 u116 116) u122 122),Z2504,Z2504⟩,Z4751⟩,⟨⟨(R u79 Z657 79),(R Z5662 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1788,(R Z6979 u116 116),Z1788,Z1788⟩,⟨(R Z3096 u44 44),(R Z7813 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R (R Z4968 u76 76) u90 90) u96 96)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6028 u122 122),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2016,(R (R Z7135 u98 98) u118 118),Z2016,Z2016⟩,(R u127 Z3296 127),(R (R Z5145 u96 96) u120 120)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5329 u90 90) u96 96),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1289,(R Z6600 u122 122),Z1289,Z1289⟩,⟨(R u38 Z2353 38),Z7584,(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3759⟩,⟨⟨(R u65 Z437 65),(R (R Z5485 u87 87) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1495,(R (R Z6834 u44 44) u108 108),Z1495,Z1495⟩,⟨(R u49 Z2719 49),(R Z7711 u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z4795⟩,⟨⟨Z702,(R Z5749 u96 96),Z702,Z702⟩,⟨Z1831,Z7012,Z1831,Z1831⟩,⟨Z3195,(R (R (R Z7844 u44 44) u108 108) u118 118),Z3195,Z3195⟩,(R (R Z5018 u76 76) u120 120)⟩,⟨⟨(R u24 Z976 24),Z6120,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2050,(R Z7168 u118 118),Z2050,Z2050⟩,Z3420,Z5189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5225 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1078 24),(R (R Z6332 u44 44) u108 108),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R (R Z7357 u44 44) u98 98) u108 108),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3547⟩,⟨⟨(R u38 Z262 38),(R Z5368 u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1377,(R (R (R Z6678 u44 44) u108 108) u116 116),Z1377,Z1377⟩,⟨Z2386,(R Z7645 u98 98),Z2386,Z2386⟩,Z3842⟩,⟨⟨(R Z510 u90 90),(R (R Z5535 u90 90) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1517,(R Z6873 u122 122),Z1517,Z1517⟩,⟨(R u24 Z2878 24),(R (R Z7745 u98 98) u116 116),(R u24 Z2878 24),(R u24 Z2878 24)⟩,(R Z4905 u76 76)⟩,⟨⟨(R u15 Z731 15),(R Z5787 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1927 38),(R Z7067 u122 122),(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u127 Z3248 127),Z5078⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5271,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u24 Z1186 24),(R Z6492 u122 122),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),(R Z7424 u98 98),(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,Z3633⟩,⟨⟨(R u15 Z315 15),(R Z5409 u120 120),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1402,(R Z6728 u116 116),Z1402,Z1402⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7668 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3881⟩,⟨⟨(R Z589 u44 44),(R Z5583 u90 90),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6930 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z3024 63),(R (R Z7764 u98 98) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4941 u76 76) u96 96)⟩,⟨⟨(R u79 Z757 79),(R Z5947 u118 118),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1943 38),(R Z7118 u98 98),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u63 Z3265 63),(R Z5114 u90 90)⟩⟩,⟨⟨⟨Z141,Z5312,Z141,Z141⟩,⟨(R u24 Z1202 24),(R (R (R Z6551 u44 44) u98 98) u108 108),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2327,(R Z7466 u118 118),Z2327,Z2327⟩,Z3715⟩,⟨⟨Z397,(R (R Z5451 u87 87) u120 120),Z397,Z397⟩,⟨(R (R Z1444 u76 76) u90 90),Z6807,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2598 49),(R Z7690 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z4777⟩,⟨⟨Z669,(R (R Z5714 u96 96) u120 120),Z669,Z669⟩,⟨(R Z1813 u97 97),Z6985,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R (R Z7825 u44 44) u108 108) u118 118),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩,(R (R Z4980 u76 76) u96 96)⟩,⟨⟨(R u114 (R u82 Z906 82) 114),Z6054,(R u114 (R u82 Z906 82) 114),(R u114 (R u82 Z906 82) 114)⟩,⟨Z2029,(R Z7150 u118 118),Z2029,Z2029⟩,Z3319,Z5151⟩⟩,⟨⟨⟨(R Z193 u76 76),(R Z5335 u90 90),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1295,(R Z6623 u118 118),Z1295,Z1295⟩,⟨Z2358,(R (R Z7600 u44 44) u108 108),Z2358,Z2358⟩,Z3763⟩,⟨⟨(R u65 Z447 65),(R Z5493 u87 87),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1500,(R Z6838 u122 122),Z1500,Z1500⟩,⟨Z2768,(R Z7717 u122 122),Z2768,Z2768⟩,(R (R Z4799 u87 87) u90 90)⟩,⟨⟨Z706,Z5761,Z706,Z706⟩,⟨Z1851,Z7018,Z1851,Z1851⟩,⟨Z3200,(R (R (R (R Z7848 u44 44) u108 108) u118 118) u122 122),Z3200,Z3200⟩,(R (R Z5054 u76 76) u120 120)⟩,⟨⟨(R u24 Z988 24),Z6140,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R (R Z2077 u102 102) u120 120),(R (R Z7172 u118 118) u122 122),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,Z3437,Z5196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5236 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1086,(R Z6412 u98 98),Z1086,Z1086⟩,⟨Z2143,(R (R Z7378 u44 44) u108 108),Z2143,Z2143⟩,Z3575⟩,⟨⟨Z276,(R Z5372 u96 96),Z276,Z276⟩,⟨Z1389,(R (R (R Z6683 u44 44) u108 108) u118 118),Z1389,Z1389⟩,⟨(R Z2395 u102 102),(R (R Z7649 u98 98) u116 116),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3859⟩,⟨⟨(R u15 Z519 15),(R (R Z5540 u90 90) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1534,(R (R Z6882 u116 116) u122 122),Z1534,Z1534⟩,⟨(R u49 Z2930 49),(R Z7750 u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R (R Z4922 u76 76) u87 87)⟩,⟨⟨(R u79 Z743 79),(R Z5835 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1931 38),Z7078,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u127 Z3252 127),Z5087⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5288,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1190 24),Z6504,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R Z2212 u44 44),(R Z7434 u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3642⟩,⟨⟨(R u79 Z331 79),(R Z5415 u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1406,Z6739,Z1406,Z1406⟩,⟨(R Z2475 u44 44),(R (R Z7673 u44 44) u108 108),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z4123⟩,⟨⟨(R u15 Z621 15),(R Z5606 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6960,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z3063 127),(R (R (R Z7768 u98 98) u118 118) u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4949 u76 76) u120 120)⟩,⟨⟨(R u15 Z762 15),Z5988,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1984,(R Z7126 u118 118),Z1984,Z1984⟩,(R u63 Z3269 63),(R Z5135 u120 120)⟩⟩,⟨⟨⟨Z165,(R (R Z5316 u87 87) u96 96),Z165,Z165⟩,⟨Z1259,(R (R Z6562 u98 98) u118 118),Z1259,Z1259⟩,⟨Z2339,(R (R (R Z7481 u44 44) u108 108) u118 118),Z2339,Z2339⟩,Z3733⟩,⟨⟨(R Z403 u88 88),(R (R Z5458 u87 87) u96 96),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1470,(R Z6819 u98 98),Z1470,Z1470⟩,⟨Z2653,(R (R Z7695 u98 98) u118 118),Z2653,Z2653⟩,Z4783⟩,⟨⟨Z690,(R Z5733 u96 96),Z690,Z690⟩,⟨Z1818,(R Z6994 u98 98),Z1818,Z1818⟩,⟨(R u63 Z3127 63),(R (R Z7831 u116 116) u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z5002 u76 76) u96 96)⟩,⟨⟨Z941,Z6066,Z941,Z941⟩,⟨(R u38 Z2033 38),(R (R Z7158 u44 44) u108 108),(R u38 Z2033 38),(R u38 Z2033 38)⟩,Z3328,Z5173⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5349 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1304,(R (R Z6635 u44 44) u108 108),Z1304,Z1304⟩,⟨(R u38 Z2362 38),(R Z7617 u122 122),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3771⟩,⟨⟨Z459,(R (R Z5507 u87 87) u120 120),Z459,Z459⟩,⟨Z1504,(R (R (R Z6843 u44 44) u98 98) u108 108),Z1504,Z1504⟩,⟨Z2806,(R Z7727 u116 116),Z2806,Z2806⟩,(R Z4811 u87 87)⟩,⟨⟨Z715,Z5770,Z715,Z715⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R (R Z7028 u44 44) u108 108) u116 116),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z3219,(R (R (R Z7852 u116 116) u118 118) u122 122),Z3219,Z3219⟩,(R Z5062 u96 96)⟩,⟨⟨(R u82 Z999 82),Z6156,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2083,(R Z7330 u118 118),Z2083,Z2083⟩,Z3456,Z5207⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5258 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1107 82),(R Z6448 u122 122),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2153,(R Z7387 u122 122),Z2153,Z2153⟩,Z3613⟩,⟨⟨Z287,Z5381,Z287,Z287⟩,⟨Z1394,(R (R (R Z6688 u44 44) u108 108) u122 122),Z1394,Z1394⟩,⟨(R Z2399 u102 102),(R (R Z7655 u44 44) u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3863⟩,⟨⟨(R u79 Z555 79),(R (R Z5548 u90 90) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6891 u98 98),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2978,(R Z7755 u98 98),Z2978,Z2978⟩,(R Z4927 u76 76)⟩,⟨⟨(R u79 Z747 79),Z5849,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1935 38),Z7100,(R u38 Z1935 38),(R u38 Z1935 38)⟩,(R u127 Z3256 127),(R Z5098 u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5300 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1194 24),Z6520,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R Z2238 u108 108),Z7440,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3672⟩,⟨⟨(R u24 Z369 24),(R (R (R Z5420 u87 87) u90 90) u96 96),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1410,(R Z6747 u122 122),Z1410,Z1410⟩,⟨(R Z2479 u44 44),(R (R (R Z7680 u44 44) u108 108) u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R (R Z4379 u90 90) u96 96)⟩,⟨⟨(R u79 Z646 79),(R Z5657 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,Z6974,Z1765,Z1765⟩,⟨Z3086,(R Z7800 u116 116),Z3086,Z3086⟩,(R (R (R Z4955 u76 76) u87 87) u96 96)⟩,⟨⟨(R u79 Z786 79),(R (R Z6011 u44 44) u108 108),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2006,(R Z7131 u98 98),Z2006,Z2006⟩,(R u63 Z3273 63),(R Z5141 u96 96)⟩⟩,⟨⟨⟨Z174,(R (R Z5324 u87 87) u120 120),Z174,Z174⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R Z6582 u44 44) u108 108),(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,⟨Z2347,Z7567,Z2347,Z2347⟩,Z3739⟩,⟨⟨(R u1 Z414 1),(R (R Z5463 u87 87) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1480,(R Z6828 u122 122),Z1480,Z1480⟩,⟨Z2667,(R Z7702 u116 116),Z2667,Z2667⟩,Z4789⟩,⟨⟨Z694,(R Z5737 u96 96),Z694,Z694⟩,⟨Z1824,(R (R Z6999 u98 98) u118 118),Z1824,Z1824⟩,⟨(R u127 Z3154 127),(R Z7839 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z5008 u76 76) u96 96)⟩,⟨⟨(R (R Z967 u81 81) u115 115),Z6088,(R (R Z967 u81 81) u115 115),(R (R Z967 u81 81) u115 115)⟩,⟨(R u38 Z2044 38),(R (R (R Z7164 u44 44) u108 108) u116 116),(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z3359,Z5183⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5356,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1314 u18 18),(R (R Z6656 u44 44) u108 108),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u38 Z2366 38),Z7636,(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3794⟩,⟨⟨Z478,(R (R Z5521 u90 90) u96 96),Z478,Z478⟩,⟨Z1508,Z6849,Z1508,Z1508⟩,⟨(R u63 Z2815 63),(R (R Z7732 u118 118) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4852 u96 96)⟩,⟨⟨Z719,Z5774,Z719,Z719⟩,⟨(R u38 Z1879 38),(R (R Z7035 u116 116) u122 122),(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R (R Z3228 u118 118) u122 122),Z5069⟩,⟨⟨Z1048,(R (R Z6274 u44 44) u108 108),Z1048,Z1048⟩,⟨Z2108,(R Z7343 u98 98),Z2108,Z2108⟩,Z3498,(R Z5212 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5221 u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1074 u81 81) u117 117),(R Z6310 u98 98),(R (R Z1074 u81 81) u117 117),(R (R Z1074 u81 81) u117 117)⟩,⟨(R Z2131 u97 97),Z7349,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3517⟩,⟨⟨(R u65 Z239 65),(R Z5365 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1370,(R (R Z6674 u44 44) u108 108),Z1370,Z1370⟩,⟨Z2380,(R Z7642 u122 122),Z2380,Z2380⟩,Z3827⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5531 u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1514,(R (R Z6864 u44 44) u108 108),Z1514,Z1514⟩,⟨(R u24 Z2874 24),(R Z7741 u98 98),(R u24 Z2874 24),(R u24 Z2874 24)⟩,(R Z4901 u120 120)⟩,⟨⟨(R u15 Z726 15),(R Z5783 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z1922 u97 97) u102 102) u117 117),Z7062,(R (R (R Z1922 u97 97) u102 102) u117 117),(R (R (R Z1922 u97 97) u102 102) u117 117)⟩,(R u63 Z3238 63),(R Z5074 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5266 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1183 24),Z6480,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2169,(R (R Z7418 u44 44) u108 108),Z2169,Z2169⟩,Z3619⟩,⟨⟨(R Z298 u102 102),(R Z5400 u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1399,Z6713,Z1399,Z1399⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7664 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3875⟩,⟨⟨Z586,(R (R Z5569 u90 90) u120 120),Z586,Z586⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6899 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2991 u50 50),(R (R (R (R Z7761 u44 44) u98 98) u108 108) u118 118),(R Z2991 u50 50),(R Z2991 u50 50)⟩,(R Z4936 u76 76)⟩,⟨⟨(R u79 Z753 79),(R Z5870 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1940 38),Z7114,(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u127 Z3261 127),(R Z5108 u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5309,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1199 24),(R Z6538 u98 98),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2318,(R (R Z7450 u98 98) u116 116),Z2318,Z2318⟩,Z3699⟩,⟨⟨Z390,(R (R Z5429 u87 87) u90 90),Z390,Z390⟩,⟨Z1429,Z6786,Z1429,Z1429⟩,⟨(R Z2505 u108 108),(R (R Z7687 u118 118) u122 122),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z4768⟩,⟨⟨(R u79 Z658 79),(R Z5706 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1796,(R Z6980 u118 118),Z1796,Z1796⟩,⟨(R Z3097 u44 44),(R (R Z7815 u116 116) u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R (R Z4969 u76 76) u90 90)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6030,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2025,(R (R Z7136 u98 98) u122 122),Z2025,Z2025⟩,(R (R Z3316 u96 96) u120 120),(R Z5146 u96 96)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5330 u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1291,(R (R Z6610 u44 44) u108 108),Z1291,Z1291⟩,⟨Z2355,(R Z7586 u118 118),Z2355,Z2355⟩,Z3760⟩,⟨⟨(R u65 Z440 65),(R Z5490 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1496,Z6835,Z1496,Z1496⟩,⟨(R u38 Z2756 38),(R (R Z7713 u44 44) u108 108),(R u38 Z2756 38),(R u38 Z2756 38)⟩,(R Z4796 u120 120)⟩,⟨⟨Z703,(R (R Z5750 u96 96) u120 120),Z703,Z703⟩,⟨Z1834,(R Z7014 u118 118),Z1834,Z1834⟩,⟨Z3196,(R (R (R Z7845 u44 44) u108 108) u122 122),Z3196,Z3196⟩,(R (R Z5033 u76 76) u120 120)⟩,⟨⟨(R u24 Z977 24),(R Z6130 u98 98),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2063,(R Z7169 u122 122),Z2063,Z2063⟩,Z3432,(R Z5190 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5228 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1079 24),(R Z6348 u122 122),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2136,(R (R Z7360 u98 98) u118 118),Z2136,Z2136⟩,Z3553⟩,⟨⟨(R u38 Z267 38),(R Z5369 u96 96),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1381,(R (R (R Z6679 u44 44) u108 108) u116 116),Z1381,Z1381⟩,⟨Z2387,(R Z7646 u98 98),Z2387,Z2387⟩,Z3847⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5537 u90 90) u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1518,(R (R (R Z6875 u44 44) u108 108) u116 116),Z1518,Z1518⟩,⟨Z2880,(R (R Z7746 u98 98) u118 118),Z2880,Z2880⟩,(R (R Z4910 u76 76) u96 96)⟩,⟨⟨(R u15 Z732 15),Z5788,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1928 38),Z7071,(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u127 Z3249 127),Z5081⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5272,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u24 Z1187 24),(R Z6494 u98 98),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R (R Z2187 u98 98) u122 122),Z7427,(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,Z3637⟩,⟨⟨(R u15 Z318 15),Z5411,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1403,(R Z6729 u118 118),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7670 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3885⟩,⟨⟨(R Z590 u44 44),(R (R Z5584 u90 90) u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u24 Z1617 24),(R Z6931 u122 122),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u63 Z3025 63),(R (R Z7765 u98 98) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4944 u76 76)⟩,⟨⟨Z758,Z5960,Z758,Z758⟩,⟨(R u38 Z1944 38),Z7121,(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u63 Z3266 63),(R Z5127 u96 96)⟩⟩,⟨⟨⟨Z159,(R (R Z5313 u87 87) u90 90),Z159,Z159⟩,⟨(R u24 Z1205 24),(R (R (R Z6552 u44 44) u98 98) u108 108),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2328,(R (R Z7469 u44 44) u108 108),Z2328,Z2328⟩,Z3716⟩,⟨⟨(R Z400 u88 88),(R (R Z5454 u87 87) u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z6813 u44 44) u108 108),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2608 49),(R (R (R Z7692 u44 44) u98 98) u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z4779⟩,⟨⟨Z671,(R Z5715 u96 96),Z671,Z671⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z6989 u116 116),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z7826 u44 44) u108 108) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩,(R (R Z4988 u76 76) u120 120)⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),Z6060,(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z2030,(R Z7155 u116 116),Z2030,Z2030⟩,Z3320,Z5153⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5337 u90 90) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1298,(R Z6624 u118 118),Z1298,Z1298⟩,⟨(R u38 Z2359 38),(R Z7610 u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3764⟩,⟨⟨(R u65 Z449 65),(R Z5502 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1501,(R Z6839 u98 98),Z1501,Z1501⟩,⟨(R u38 Z2769 38),(R (R (R Z7724 u44 44) u108 108) u116 116),(R u38 Z2769 38),(R u38 Z2769 38)⟩,(R (R Z4802 u87 87) u96 96)⟩,⟨⟨Z711,Z5762,Z711,Z711⟩,⟨(R (R (R Z1865 u98 98) u108 108) u116 116),(R Z7019 u116 116),(R (R (R Z1865 u98 98) u108 108) u116 116),(R (R (R Z1865 u98 98) u108 108) u116 116)⟩,⟨Z3201,(R (R Z7849 u116 116) u118 118),Z3201,Z3201⟩,(R Z5058 u87 87)⟩,⟨⟨(R u24 Z989 24),(R (R Z6150 u44 44) u108 108),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R (R Z2079 u102 102) u120 120),Z7296,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,Z3451,(R Z5197 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5245,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1090 24),(R (R Z6430 u44 44) u108 108),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2144,(R Z7380 u116 116),Z2144,Z2144⟩,Z3579⟩,⟨⟨Z281,Z5375,Z281,Z281⟩,⟨Z1390,(R (R (R Z6684 u44 44) u108 108) u118 118),Z1390,Z1390⟩,⟨(R Z2396 u102 102),(R (R Z7650 u98 98) u118 118),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3860⟩,⟨⟨(R u15 Z531 15),(R (R Z5541 u90 90) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1535,(R (R Z6883 u118 118) u122 122),Z1535,Z1535⟩,⟨(R u49 Z2932 49),(R (R Z7751 u98 98) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4923 u76 76) u90 90)⟩,⟨⟨(R u79 Z744 79),(R Z5836 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1932 38),(R Z7080 u118 118),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u127 Z3253 127),(R (R Z5088 u87 87) u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5289 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1191 24),Z6512,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2214 u44 44),Z7436,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3644⟩,⟨⟨(R u79 Z335 79),(R Z5416 u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1407,Z6742,Z1407,Z1407⟩,⟨(R Z2476 u44 44),(R Z7677 u122 122),(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R Z4301 u120 120)⟩,⟨⟨(R u15 Z622 15),(R Z5614 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6969 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z3071,(R (R Z7777 u44 44) u108 108),Z3071,Z3071⟩,(R Z4950 u76 76)⟩,⟨⟨(R u15 Z764 15),(R Z5992 u98 98),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2001,(R Z7127 u122 122),Z2001,Z2001⟩,(R u63 Z3270 63),Z5137⟩⟩,⟨⟨⟨Z166,(R Z5317 u87 87),Z166,Z166⟩,⟨Z1260,(R (R Z6564 u98 98) u118 118),Z1260,Z1260⟩,⟨Z2343,(R (R (R Z7482 u44 44) u108 108) u122 122),Z2343,Z2343⟩,Z3735⟩,⟨⟨(R Z404 u88 88),(R (R Z5460 u87 87) u96 96),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1471,Z6822,Z1471,Z1471⟩,⟨Z2664,(R (R Z7696 u98 98) u122 122),Z2664,Z2664⟩,(R Z4784 u87 87)⟩,⟨⟨Z691,(R Z5734 u96 96),Z691,Z691⟩,⟨Z1819,(R (R (R Z6996 u44 44) u98 98) u108 108),Z1819,Z1819⟩,⟨(R u63 Z3128 63),(R (R Z7832 u118 118) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z5004 u76 76) u96 96)⟩,⟨⟨Z951,(R (R Z6082 u44 44) u108 108),Z951,Z951⟩,⟨Z2038,Z7159,Z2038,Z2038⟩,Z3351,Z5174⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5351,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,(R (R Z6636 u44 44) u108 108),Z1307,Z1307⟩,⟨(R u38 Z2363 38),(R (R (R Z7624 u44 44) u108 108) u116 116),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3773⟩,⟨⟨Z471,(R (R Z5510 u90 90) u96 96),Z471,Z471⟩,⟨Z1505,(R (R Z6845 u98 98) u116 116),Z1505,Z1505⟩,⟨(R u63 Z2808 63),(R Z7728 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,(R (R Z4815 u90 90) u96 96)⟩,⟨⟨Z716,(R Z5771 u120 120),Z716,Z716⟩,⟨(R (R (R Z1870 u98 98) u108 108) u116 116),(R (R (R Z7029 u44 44) u108 108) u118 118),(R (R (R Z1870 u98 98) u108 108) u116 116),(R (R (R Z1870 u98 98) u108 108) u116 116)⟩,(R (R Z3224 u118 118) u122 122),Z5066⟩,⟨⟨(R u82 Z1010 82),(R Z6163 u118 118),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2084,Z7332,Z2084,Z2084⟩,Z3458,(R (R Z5208 u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5261 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1108 82),(R Z6454 u98 98),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2154,(R (R (R Z7390 u44 44) u108 108) u118 118),Z2154,Z2154⟩,Z3615⟩,⟨⟨Z294,Z5390,Z294,Z294⟩,⟨Z1395,(R Z6695 u118 118),Z1395,Z1395⟩,⟨(R Z2400 u102 102),(R Z7657 u116 116),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3864⟩,⟨⟨(R u79 Z556 79),(R Z5550 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6893,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2981,(R (R Z7756 u98 98) u116 116),Z2981,Z2981⟩,(R Z4931 u76 76)⟩,⟨⟨(R u79 Z748 79),(R Z5851 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1936 38),Z7107,(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u127 Z3257 127),(R (R Z5099 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5302,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1195 24),(R Z6525 u118 118),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R Z2240 u108 108),(R Z7441 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3680⟩,⟨⟨(R u24 Z372 24),(R (R Z5421 u87 87) u90 90),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1411,Z6768,Z1411,Z1411⟩,⟨Z2494,(R (R (R Z7681 u44 44) u108 108) u122 122),Z2494,Z2494⟩,(R (R Z4736 u76 76) u87 87)⟩,⟨⟨(R u79 Z647 79),(R Z5659 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1770,Z6975,Z1770,Z1770⟩,⟨Z3093,(R Z7801 u118 118),Z3093,Z3093⟩,(R (R (R Z4963 u76 76) u87 87) u120 120)⟩,⟨⟨(R u79 Z788 79),(R (R Z6012 u44 44) u108 108),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2007,(R (R (R Z7132 u44 44) u98 98) u108 108),Z2007,Z2007⟩,(R u63 Z3274 63),(R Z5142 u96 96)⟩⟩,⟨⟨⟨Z179,(R Z5325 u87 87),Z179,Z179⟩,⟨(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R Z6583 u44 44) u108 108),(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R (R Z1285 u81 81) u90 90) u121 121)⟩,⟨Z2348,Z7571,Z2348,Z2348⟩,Z3741⟩,⟨⟨(R u1 Z415 1),(R Z5466 u87 87),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1481,(R Z6829 u98 98),Z1481,Z1481⟩,⟨(R Z2669 u50 50),(R Z7703 u118 118),(R Z2669 u50 50),(R Z2669 u50 50)⟩,Z4792⟩,⟨⟨Z695,(R (R Z5744 u96 96) u120 120),Z695,Z695⟩,⟨Z1825,(R (R Z7000 u98 98) u122 122),Z1825,Z1825⟩,⟨(R u127 Z3166 127),(R (R Z7840 u116 116) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R (R Z5009 u76 76) u96 96) u120 120)⟩,⟨⟨(R (R (R Z969 u81 81) u87 87) u115 115),(R Z6095 u118 118),(R (R (R Z969 u81 81) u87 87) u115 115),(R (R (R Z969 u81 81) u87 87) u115 115)⟩,⟨Z2047,(R (R (R Z7165 u44 44) u108 108) u118 118),Z2047,Z2047⟩,Z3378,Z5186⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5359,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,Z6660,Z1341,Z1341⟩,⟨(R u38 Z2368 38),(R (R Z7638 u44 44) u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3799⟩,⟨⟨Z483,(R Z5522 u90 90),Z483,Z483⟩,⟨Z1510,(R (R Z6851 u44 44) u108 108),Z1510,Z1510⟩,⟨(R u63 Z2826 63),(R Z7734 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R (R Z4856 u96 96) u120 120)⟩,⟨⟨Z720,Z5775,Z720,Z720⟩,⟨Z1885,(R (R Z7036 u118 118) u122 122),Z1885,Z1885⟩,(R (R Z3229 u118 118) u122 122),(R Z5070 u120 120)⟩,⟨⟨Z1057,(R (R Z6276 u44 44) u108 108),Z1057,Z1057⟩,⟨Z2110,Z7344,Z2110,Z2110⟩,Z3500,(R Z5215 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5222 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z1075 u81 81) u87 87) u117 117),(R Z6312 u98 98),(R (R (R Z1075 u81 81) u87 87) u117 117),(R (R (R Z1075 u81 81) u87 87) u117 117)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z7351 u118 118),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3519⟩,⟨⟨Z244,(R Z5366 u96 96),Z244,Z244⟩,⟨Z1371,(R (R Z6675 u44 44) u108 108),Z1371,Z1371⟩,⟨Z2381,(R Z7643 u98 98),Z2381,Z2381⟩,Z3829⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5532 u90 90) u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1515,(R Z6866 u116 116),Z1515,Z1515⟩,⟨(R u24 Z2875 24),(R (R (R Z7743 u44 44) u98 98) u108 108),(R u24 Z2875 24),(R u24 Z2875 24)⟩,(R Z4902 u120 120)⟩,⟨⟨(R u15 Z727 15),Z5785,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z7063 u44 44) u108 108),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R u63 Z3241 63),Z5076⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z5267 u96 96),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u24 Z1184 24),(R Z6486 u118 118),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R (R (R Z2183 u98 98) u108 108) u122 122),(R Z7421 u118 118),(R (R (R Z2183 u98 98) u108 108) u122 122),(R (R (R Z2183 u98 98) u108 108) u122 122)⟩,Z3620⟩,⟨⟨(R Z299 u102 102),Z5401,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1400,Z6720,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7665 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3878⟩,⟨⟨(R Z587 u44 44),(R Z5571 u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6921,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z3019 63),(R (R (R (R Z7762 u44 44) u98 98) u108 108) u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R (R Z4937 u76 76) u87 87)⟩,⟨⟨(R u79 Z754 79),(R Z5872 u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1941 38),(R Z7115 u116 116),(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u127 Z3263 127),(R Z5111 u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5310 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1200 24),(R Z6546 u98 98),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2319,(R (R Z7451 u98 98) u118 118),Z2319,Z2319⟩,Z3703⟩,⟨⟨Z392,(R (R Z5440 u87 87) u120 120),Z392,Z392⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6790 u116 116),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R (R u49 Z2524 49) u50 50),(R Z7688 u98 98),(R (R u49 Z2524 49) u50 50),(R (R u49 Z2524 49) u50 50)⟩,(R Z4769 u87 87)⟩,⟨⟨(R u79 Z659 79),(R Z5710 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1798,(R Z6982 u98 98),Z1798,Z1798⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R Z7817 u118 118) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩,(R (R (R Z4976 u76 76) u90 90) u120 120)⟩,⟨⟨(R u82 Z902 82),Z6032,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z2027,(R Z7142 u116 116),Z2027,Z2027⟩,Z3317,(R Z5147 u96 96)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z5332 u90 90),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1292,(R (R Z6611 u44 44) u108 108),Z1292,Z1292⟩,⟨(R u38 Z2356 38),(R Z7587 u122 122),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3761⟩,⟨⟨(R u65 Z441 65),(R (R Z5491 u87 87) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1497,(R Z6836 u116 116),Z1497,Z1497⟩,⟨(R u38 Z2761 38),(R Z7715 u116 116),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z4797⟩,⟨⟨Z704,(R (R Z5751 u96 96) u120 120),Z704,Z704⟩,⟨Z1837,(R Z7015 u122 122),Z1837,Z1837⟩,⟨Z3197,(R (R (R (R Z7846 u44 44) u108 108) u116 116) u118 118),Z3197,Z3197⟩,(R (R Z5039 u76 76) u120 120)⟩,⟨⟨Z980,(R Z6132 u98 98),Z980,Z980⟩,⟨Z2065,(R (R Z7170 u116 116) u118 118),Z2065,Z2065⟩,Z3433,(R Z5193 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5230 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1080 24),Z6408,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2141,(R (R Z7361 u98 98) u122 122),Z2141,Z2141⟩,Z3561⟩,⟨⟨Z268,(R (R Z5370 u96 96) u120 120),Z268,Z268⟩,⟨Z1382,(R (R (R Z6680 u44 44) u108 108) u116 116),Z1382,Z1382⟩,⟨Z2390,(R (R (R Z7647 u44 44) u98 98) u108 108),Z2390,Z2390⟩,Z3848⟩,⟨⟨Z512,(R (R Z5538 u90 90) u96 96),Z512,Z512⟩,⟨Z1519,(R (R (R Z6876 u44 44) u108 108) u118 118),Z1519,Z1519⟩,⟨(R u49 Z2920 49),(R (R Z7747 u98 98) u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4917 u76 76)⟩,⟨⟨(R u15 Z741 15),(R Z5820 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1929 38),(R Z7072 u98 98),(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R u127 Z3250 127),Z5084⟩⟩,⟨⟨⟨Z88,(R Z5274 u120 120),Z88,Z88⟩,⟨(R u24 Z1188 24),(R Z6496 u98 98),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R (R (R Z2188 u98 98) u108 108) u122 122),(R (R Z7429 u44 44) u108 108),(R (R (R Z2188 u98 98) u108 108) u122 122),(R (R (R Z2188 u98 98) u108 108) u122 122)⟩,Z3639⟩,⟨⟨(R u15 Z320 15),(R Z5412 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1404,Z6737,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7671 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3886⟩,⟨⟨(R Z591 u44 44),(R (R Z5585 u90 90) u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1629,Z6935,Z1629,Z1629⟩,⟨(R u127 Z3050 127),(R (R (R Z7766 u98 98) u116 116) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4945 u76 76)⟩,⟨⟨(R u15 Z759 15),Z5980,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1950 38),(R (R Z7123 u44 44) u108 108),(R u38 Z1950 38),(R u38 Z1950 38)⟩,(R u63 Z3267 63),Z5128⟩⟩,⟨⟨⟨Z161,(R Z5314 u87 87),Z161,Z161⟩,⟨Z1235,(R Z6556 u98 98),Z1235,Z1235⟩,⟨Z2329,(R Z7471 u116 116),Z2329,Z2329⟩,Z3718⟩,⟨⟨Z401,(R (R Z5456 u87 87) u96 96),Z401,Z401⟩,⟨Z1452,(R Z6816 u118 118),Z1452,Z1452⟩,⟨(R u49 Z2609 49),(R Z7693 u98 98),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z4780⟩,⟨⟨Z688,(R Z5716 u96 96),Z688,Z688⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z6990 u118 118),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7828 u118 118),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,(R Z4989 u76 76)⟩,⟨⟨Z917,(R Z6062 u98 98),Z917,Z917⟩,⟨(R u38 Z2031 38),(R Z7156 u118 118),(R u38 Z2031 38),(R u38 Z2031 38)⟩,Z3324,(R Z5154 u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5339 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1300,(R Z6628 u122 122),Z1300,Z1300⟩,⟨Z2360,(R (R Z7613 u44 44) u108 108),Z2360,Z2360⟩,Z3765⟩,⟨⟨(R u65 Z450 65),(R (R Z5503 u87 87) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1502,(R Z6841 u98 98),Z1502,Z1502⟩,⟨(R u38 Z2773 38),(R (R (R Z7725 u44 44) u108 108) u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩,(R Z4806 u87 87)⟩,⟨⟨Z712,Z5764,Z712,Z712⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z7020 u118 118),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z3203,(R (R Z7850 u116 116) u122 122),Z3203,Z3203⟩,(R Z5059 u90 90)⟩,⟨⟨Z990,(R (R Z6151 u44 44) u108 108),Z990,Z990⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z7305 u118 118),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,Z3452,Z5198⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z5247 u96 96),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u24 Z1091 24),(R (R Z6432 u44 44) u108 108),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2145,(R Z7381 u118 118),Z2145,Z2145⟩,Z3589⟩,⟨⟨Z284,Z5378,Z284,Z284⟩,⟨Z1392,(R (R (R Z6686 u44 44) u108 108) u122 122),Z1392,Z1392⟩,⟨Z2397,(R (R Z7651 u98 98) u122 122),Z2397,Z2397⟩,Z3861⟩,⟨⟨(R u79 Z550 79),(R Z5544 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1536,Z6885,Z1536,Z1536⟩,⟨Z2972,(R (R Z7752 u98 98) u118 118),Z2972,Z2972⟩,(R Z4924 u76 76)⟩,⟨⟨(R u79 Z745 79),Z5843,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1933 38),Z7095,(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u127 Z3254 127),(R Z5090 u87 87)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5295 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1192 24),(R (R Z6514 u44 44) u108 108),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2229,Z7437,Z2229,Z2229⟩,Z3649⟩,⟨⟨Z353,Z5417,Z353,Z353⟩,⟨Z1408,(R Z6745 u116 116),Z1408,Z1408⟩,⟨(R Z2477 u44 44),(R (R Z7678 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R Z4303 u120 120)⟩,⟨⟨(R u15 Z634 15),(R Z5653 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 Z1723 38),Z6971,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z3073,(R Z7779 u116 116),Z3073,Z3073⟩,(R Z4951 u76 76)⟩,⟨⟨(R u15 Z765 15),Z5994,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2002,(R Z7128 u98 98),Z2002,Z2002⟩,(R u63 Z3271 63),(R Z5138 u96 96)⟩⟩,⟨⟨⟨Z167,(R Z5320 u87 87),Z167,Z167⟩,⟨Z1273,(R (R Z6566 u98 98) u122 122),Z1273,Z1273⟩,⟨Z2344,(R (R Z7486 u116 116) u118 118),Z2344,Z2344⟩,Z3737⟩,⟨⟨(R Z405 u88 88),(R (R (R Z5461 u87 87) u96 96) u120 120),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1478,(R (R Z6824 u44 44) u108 108),Z1478,Z1478⟩,⟨Z2665,Z7698,Z2665,Z2665⟩,(R Z4785 u90 90)⟩,⟨⟨Z692,(R (R Z5735 u96 96) u120 120),Z692,Z692⟩,⟨Z1821,(R Z6997 u98 98),Z1821,Z1821⟩,⟨(R u63 Z3140 63),(R (R (R Z7834 u44 44) u108 108) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z5005 u76 76) u96 96)⟩,⟨⟨(R (R (R Z965 u81 81) u87 87) u115 115),(R (R Z6083 u44 44) u108 108),(R (R (R Z965 u81 81) u87 87) u115 115),(R (R (R Z965 u81 81) u87 87) u115 115)⟩,⟨(R u38 Z2041 38),(R Z7160 u116 116),(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3352,(R Z5175 u120 120)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5352 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1309 u18 18),(R (R Z6654 u44 44) u108 108),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2364,(R Z7633 u98 98),Z2364,Z2364⟩,Z3774⟩,⟨⟨Z472,(R (R Z5518 u90 90) u120 120),Z472,Z472⟩,⟨Z1506,(R (R Z6846 u98 98) u118 118),Z1506,Z1506⟩,⟨(R u63 Z2811 63),(R (R Z7730 u116 116) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,(R Z4819 u90 90)⟩,⟨⟨Z717,Z5772,Z717,Z717⟩,⟨Z1871,(R Z7032 u118 118),Z1871,Z1871⟩,(R (R Z3225 u118 118) u122 122),Z5067⟩,⟨⟨(R (R Z1021 u88 88) u116 116),(R Z6164 u118 118),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2104,(R (R Z7338 u44 44) u108 108),Z2104,Z2104⟩,Z3460,(R Z5210 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5263 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1119 82),Z6458,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2155,(R (R (R Z7391 u44 44) u108 108) u122 122),Z2155,Z2155⟩,Z3616⟩,⟨⟨(R Z295 u102 102),Z5393,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1396,(R Z6696 u118 118),Z1396,Z1396⟩,⟨Z2401,Z7660,Z2401,Z2401⟩,Z3866⟩,⟨⟨(R u79 Z557 79),(R Z5562 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z6896 u44 44) u108 108),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2984,(R (R Z7758 u98 98) u122 122),Z2984,Z2984⟩,(R Z4932 u76 76)⟩,⟨⟨(R u79 Z749 79),Z5853,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1937 38),(R Z7108 u98 98),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u127 Z3258 127),(R Z5103 u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5304 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1196 24),(R Z6527 u118 118),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2241,(R Z7442 u118 118),Z2241,Z2241⟩,Z3682⟩,⟨⟨Z380,(R (R Z5424 u87 87) u90 90),Z380,Z380⟩,⟨Z1412,(R Z6777 u118 118),Z1412,Z1412⟩,⟨(R Z2502 u108 108),(R Z7683 u118 118),(R Z2502 u108 108),(R Z2502 u108 108)⟩,(R (R Z4740 u76 76) u96 96)⟩,⟨⟨(R u79 Z648 79),(R (R Z5660 u96 96) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1786,(R (R Z6977 u44 44) u108 108),Z1786,Z1786⟩,⟨(R Z3094 u44 44),(R (R (R Z7809 u44 44) u108 108) u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z4964 u76 76) u87 87)⟩,⟨⟨(R u79 Z793 79),Z6016,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2009,(R Z7133 u98 98),Z2009,Z2009⟩,(R u127 Z3291 127),(R Z5143 u96 96)⟩⟩,⟨⟨⟨Z180,(R Z5326 u87 87),Z180,Z180⟩,⟨(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R Z6584 u44 44) u108 108),(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R (R Z1286 u81 81) u90 90) u121 121)⟩,⟨(R u38 Z2350 38),(R Z7577 u122 122),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3756⟩,⟨⟨(R u1 Z426 1),(R Z5469 u87 87),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1490,Z6831,Z1490,Z1490⟩,⟨(R Z2670 u50 50),Z7708,(R Z2670 u50 50),(R Z2670 u50 50)⟩,Z4793⟩,⟨⟨Z696,(R Z5746 u96 96),Z696,Z696⟩,⟨Z1828,Z7009,Z1828,Z1828⟩,⟨Z3177,(R (R Z7841 u116 116) u122 122),Z3177,Z3177⟩,(R (R Z5010 u76 76) u96 96)⟩,⟨⟨Z970,(R Z6096 u118 118),Z970,Z970⟩,⟨Z2048,(R (R (R Z7166 u44 44) u108 108) u122 122),Z2048,Z2048⟩,Z3412,(R Z5187 u120 120)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5360 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1364,(R Z6667 u118 118),Z1364,Z1364⟩,⟨Z2375,Z7639,Z2375,Z2375⟩,Z3800⟩,⟨⟨Z484,(R Z5525 u90 90),Z484,Z484⟩,⟨Z1511,(R Z6853 u116 116),Z1511,Z1511⟩,⟨(R (R (R (R Z2855 u87 87) u115 115) u117 117) u120 120),(R (R (R Z7736 u44 44) u98 98) u108 108),(R (R (R (R Z2855 u87 87) u115 115) u117 117) u120 120),(R (R (R (R Z2855 u87 87) u115 115) u117 117) u120 120)⟩,(R Z4857 u96 96)⟩,⟨⟨Z721,(R Z5776 u120 120),Z721,Z721⟩,⟨(R (R (R Z1918 u97 97) u102 102) u117 117),Z7057,(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R (R Z1918 u97 97) u102 102) u117 117)⟩,(R u63 Z3232 63),Z5071⟩,⟨⟨(R (R Z1070 u81 81) u87 87),Z6280,(R (R Z1070 u81 81) u87 87),(R (R Z1070 u81 81) u87 87)⟩,⟨Z2113,Z7345,Z2113,Z2113⟩,Z3501,(R Z5218 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5224 u90 90) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R (R Z6330 u44 44) u108 108),Z1076,Z1076⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7356 u98 98),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3521⟩,⟨⟨Z247,(R Z5367 u96 96),Z247,Z247⟩,⟨Z1375,(R (R Z6676 u44 44) u108 108),Z1375,Z1375⟩,⟨Z2384,(R Z7644 u98 98),Z2384,Z2384⟩,Z3830⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5534 u90 90) u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1516,(R Z6867 u118 118),Z1516,Z1516⟩,⟨(R u24 Z2877 24),(R Z7744 u98 98),(R u24 Z2877 24),(R u24 Z2877 24)⟩,(R Z4904 u76 76)⟩,⟨⟨(R u15 Z728 15),(R Z5786 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1925 38),(R Z7066 u118 118),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u63 Z3247 63),(R Z5077 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5269,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1185 24),(R Z6488 u118 118),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R (R Z2184 u98 98) u108 108),Z7423,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,Z3632⟩,⟨⟨Z300,(R Z5405 u120 120),Z300,Z300⟩,⟨Z1401,(R Z6721 u98 98),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7666 u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3879⟩,⟨⟨(R Z588 u44 44),(R (R Z5581 u90 90) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6927 u44 44) u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z3023 63),(R (R Z7763 u98 98) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R (R Z4938 u76 76) u90 90)⟩,⟨⟨(R u79 Z755 79),(R (R Z5934 u44 44) u108 108),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1942 38),(R Z7117 u122 122),(R u38 Z1942 38),(R u38 Z1942 38)⟩,Z3264,(R (R Z5112 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5311 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1201 24),(R Z6548 u98 98),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2326,(R (R Z7452 u98 98) u122 122),Z2326,Z2326⟩,Z3708⟩,⟨⟨Z394,(R (R Z5443 u87 87) u96 96),Z394,Z394⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z6791 u118 118),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2597 49),(R Z7689 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R Z4773 u96 96)⟩,⟨⟨(R u79 Z660 79),(R Z5713 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6984,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R (R Z7824 u44 44) u108 108) u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩,(R (R Z4977 u76 76) u90 90)⟩,⟨⟨(R u114 (R u82 Z903 82) 114),Z6052,(R u114 (R u82 Z903 82) 114),(R u114 (R u82 Z903 82) 114)⟩,⟨Z2028,Z7148,Z2028,Z2028⟩,Z3318,Z5149⟩⟩,⟨⟨⟨(R Z192 u76 76),(R Z5333 u90 90),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1294,(R (R Z6612 u44 44) u108 108),Z1294,Z1294⟩,⟨(R u38 Z2357 38),(R (R Z7595 u98 98) u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3762⟩,⟨⟨(R u65 Z446 65),(R Z5492 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1499,(R Z6837 u118 118),Z1499,Z1499⟩,⟨(R u38 Z2767 38),(R Z7716 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z4798⟩,⟨⟨Z705,(R Z5752 u96 96),Z705,Z705⟩,⟨(R Z1839 u44 44),(R (R Z7017 u44 44) u108 108),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z3199,(R (R (R (R Z7847 u44 44) u108 108) u116 116) u122 122),Z3199,Z3199⟩,(R (R Z5051 u76 76) u120 120)⟩,⟨⟨(R u24 Z987 24),Z6134,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2074,(R (R Z7171 u116 116) u122 122),Z2074,Z2074⟩,Z3434,(R Z5194 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5232 u90 90) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1085,(R Z6410 u98 98),Z1085,Z1085⟩,⟨Z2142,(R Z7375 u118 118),Z2142,Z2142⟩,Z3566⟩,⟨⟨Z275,(R Z5371 u96 96),Z275,Z275⟩,⟨Z1388,(R (R (R Z6682 u44 44) u108 108) u118 118),Z1388,Z1388⟩,⟨Z2393,(R Z7648 u98 98),Z2393,Z2393⟩,Z3854⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5539 u90 90) u96 96) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1520,(R (R (R Z6877 u44 44) u108 108) u122 122),Z1520,Z1520⟩,⟨(R u49 Z2921 49),(R (R (R Z7749 u44 44) u98 98) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R Z4918 u76 76) u120 120)⟩,⟨⟨(R u79 Z742 79),(R Z5832 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1930 38),Z7074,(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u127 Z3251 127),(R Z5085 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5276,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1189 24),Z6500,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2204,(R Z7432 u118 118),Z2204,Z2204⟩,Z3641⟩,⟨⟨(R u79 Z328 79),Z5414,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1405,(R Z6738 u98 98),Z1405,Z1405⟩,⟨Z2454,(R Z7672 u122 122),Z2454,Z2454⟩,Z4121⟩,⟨⟨Z618,(R (R Z5605 u96 96) u120 120),Z618,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6944 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z3051 127),(R (R (R Z7767 u98 98) u116 116) u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4947 u76 76)⟩,⟨⟨(R u15 Z761 15),Z5982,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1977,(R Z7125 u116 116),Z1977,Z1977⟩,(R u63 Z3268 63),Z5134⟩⟩,⟨⟨⟨Z164,(R Z5315 u87 87),Z164,Z164⟩,⟨Z1236,(R (R Z6558 u98 98) u116 116),Z1236,Z1236⟩,⟨Z2330,(R Z7472 u118 118),Z2330,Z2330⟩,Z3719⟩,⟨⟨(R Z402 u88 88),(R (R Z5457 u87 87) u96 96),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1465,Z6818,Z1465,Z1465⟩,⟨(R u49 Z2610 49),(R (R Z7694 u98 98) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R Z4781 u120 120)⟩,⟨⟨Z689,(R (R Z5729 u96 96) u120 120),Z689,Z689⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z6993 u98 98),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R Z7830 u116 116) u118 118),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩,(R (R Z4991 u76 76) u96 96)⟩,⟨⟨Z940,(R Z6064 u98 98),Z940,Z940⟩,⟨(R u38 Z2032 38),(R Z7157 u122 122),(R u38 Z2032 38),(R u38 Z2032 38)⟩,Z3327,(R Z5169 u120 120)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5341 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1301,(R (R Z6634 u44 44) u108 108),Z1301,Z1301⟩,⟨Z2361,(R Z7616 u118 118),Z2361,Z2361⟩,Z3767⟩,⟨⟨(R u65 Z452 65),(R (R Z5506 u87 87) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1503,(R Z6842 u98 98),Z1503,Z1503⟩,⟨(R Z2775 u50 50),(R (R (R Z7726 u44 44) u108 108) u122 122),(R Z2775 u50 50),(R Z2775 u50 50)⟩,(R (R Z4810 u87 87) u120 120)⟩,⟨⟨Z714,(R Z5765 u120 120),Z714,Z714⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R Z7027 u44 44) u108 108),(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,⟨Z3213,(R (R Z7851 u118 118) u122 122),Z3213,Z3213⟩,Z5060⟩,⟨⟨(R u82 Z998 82),(R (R Z6152 u44 44) u108 108),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z7327 u44 44) u108 108),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3454,(R Z5205 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5255 u120 120),Z35,Z35⟩,⟨(R u24 Z1092 24),(R Z6444 u118 118),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2146,(R (R Z7383 u44 44) u108 108),Z2146,Z2146⟩,Z3596⟩,⟨⟨Z285,(R Z5379 u120 120),Z285,Z285⟩,⟨Z1393,(R (R (R Z6687 u44 44) u108 108) u122 122),Z1393,Z1393⟩,⟨(R Z2398 u102 102),Z7653,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3862⟩,⟨⟨(R u79 Z551 79),(R Z5547 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1546,Z6889,Z1546,Z1546⟩,⟨Z2977,(R (R (R Z7754 u44 44) u98 98) u108 108),Z2977,Z2977⟩,(R (R Z4926 u76 76) u96 96)⟩,⟨⟨(R u79 Z746 79),(R Z5847 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1934 38),Z7096,(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u127 Z3255 127),(R (R Z5091 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5297,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1193 24),(R (R Z6516 u44 44) u108 108),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2235,(R (R Z7439 u44 44) u108 108),Z2235,Z2235⟩,Z3654⟩,⟨⟨(R u24 Z365 24),(R (R Z5419 u87 87) u90 90),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1409,(R Z6746 u118 118),Z1409,Z1409⟩,⟨Z2478,(R (R (R Z7679 u44 44) u108 108) u116 116),Z2478,Z2478⟩,(R (R Z4377 u90 90) u96 96)⟩,⟨⟨(R u79 Z645 79),(R Z5656 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1736 u50 50),(R Z6972 u98 98),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z3082,(R (R (R Z7788 u44 44) u108 108) u116 116),Z3082,Z3082⟩,(R (R (R Z4952 u76 76) u87 87) u90 90)⟩,⟨⟨(R u15 Z768 15),(R (R Z6010 u44 44) u108 108),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2004,(R Z7129 u98 98),Z2004,Z2004⟩,(R u63 Z3272 63),(R Z5140 u96 96)⟩⟩,⟨⟨⟨Z173,(R Z5323 u87 87),Z173,Z173⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z6568 u98 98) u122 122),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2345,(R (R Z7488 u118 118) u122 122),Z2345,Z2345⟩,Z3738⟩,⟨⟨Z406,(R (R Z5462 u87 87) u96 96),Z406,Z406⟩,⟨Z1479,(R Z6826 u116 116),Z1479,Z1479⟩,⟨Z2666,(R (R Z7700 u44 44) u108 108),Z2666,Z2666⟩,(R Z4788 u96 96)⟩,⟨⟨Z693,(R Z5736 u96 96),Z693,Z693⟩,⟨Z1822,(R (R Z6998 u98 98) u116 116),Z1822,Z1822⟩,⟨(R u127 Z3153 127),(R (R (R Z7836 u44 44) u108 108) u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z5007 u76 76) u96 96)⟩,⟨⟨(R (R (R Z966 u81 81) u87 87) u115 115),(R (R Z6084 u44 44) u108 108),(R (R (R Z966 u81 81) u87 87) u115 115),(R (R (R Z966 u81 81) u87 87) u115 115)⟩,⟨(R u38 Z2042 38),(R Z7162 u122 122),(R u38 Z2042 38),(R u38 Z2042 38)⟩,Z3357,Z5177⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5353,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1310 u18 18),(R (R Z6655 u44 44) u108 108),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u38 Z2365 38),Z7635,(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3793⟩,⟨⟨Z475,(R Z5519 u90 90),Z475,Z475⟩,⟨Z1507,(R (R Z6847 u98 98) u122 122),Z1507,Z1507⟩,⟨(R u63 Z2814 63),(R (R Z7731 u116 116) u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R (R Z4823 u90 90) u120 120)⟩,⟨⟨Z718,Z5773,Z718,Z718⟩,⟨(R u38 Z1873 38),(R (R Z7034 u116 116) u118 118),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R Z3226 u122 122),Z5068⟩,⟨⟨Z1046,(R Z6168 u122 122),Z1046,Z1046⟩,⟨Z2107,(R Z7341 u118 118),Z2107,Z2107⟩,Z3467,(R (R Z5211 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z5264 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z6474 u44 44) u108 108),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2156,(R (R Z7395 u116 116) u118 118),Z2156,Z2156⟩,Z3617⟩,⟨⟨(R Z296 u102 102),(R Z5394 u120 120),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1397,(R Z6700 u122 122),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7662 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3868⟩,⟨⟨(R Z562 u76 76),(R (R Z5563 u90 90) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6897,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R Z2989 u50 50),(R (R (R Z7759 u44 44) u98 98) u108 108),(R Z2989 u50 50),(R Z2989 u50 50)⟩,(R (R Z4934 u76 76) u120 120)⟩,⟨⟨(R u79 Z750 79),Z5865,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1938 38),Z7112,(R u38 Z1938 38),(R u38 Z1938 38)⟩,(R u127 Z3259 127),(R (R Z5104 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5306,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1197 24),(R Z6528 u118 118),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2295,(R Z7446 u98 98),Z2295,Z2295⟩,Z3684⟩,⟨⟨Z383,(R (R Z5427 u87 87) u90 90),Z383,Z383⟩,⟨Z1413,Z6782,Z1413,Z1413⟩,⟨(R Z2503 u108 108),(R (R Z7685 u116 116) u118 118),(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R (R Z4748 u76 76) u120 120)⟩,⟨⟨(R u79 Z656 79),(R Z5661 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1787,Z6978,Z1787,Z1787⟩,⟨(R Z3095 u44 44),(R (R (R Z7810 u44 44) u108 108) u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R (R Z4966 u76 76) u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6023 u118 118),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2010,(R (R Z7134 u98 98) u116 116),Z2010,Z2010⟩,(R u127 Z3293 127),(R Z5144 u96 96)⟩⟩,⟨⟨⟨Z186,(R Z5328 u90 90),Z186,Z186⟩,⟨(R (R Z1287 u81 81) u121 121),(R Z6595 u118 118),(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,⟨Z2352,Z7581,Z2352,Z2352⟩,Z3758⟩,⟨⟨(R u65 Z434 65),(R (R Z5470 u87 87) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1494,Z6832,Z1494,Z1494⟩,⟨(R u49 Z2707 49),(R Z7710 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z4794⟩,⟨⟨Z697,(R (R Z5747 u96 96) u120 120),Z697,Z697⟩,⟨Z1830,(R (R Z7011 u44 44) u108 108),Z1830,Z1830⟩,⟨Z3194,(R (R (R Z7843 u44 44) u108 108) u116 116),Z3194,Z3194⟩,(R (R Z5011 u76 76) u96 96)⟩,⟨⟨(R u24 Z975 24),(R Z6100 u122 122),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2049,(R Z7167 u116 116),Z2049,Z2049⟩,Z3418,Z5188⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5362,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1366,(R Z6668 u118 118),Z1366,Z1366⟩,⟨Z2377,(R Z7640 u116 116),Z2377,Z2377⟩,Z3810⟩,⟨⟨Z492,(R Z5528 u90 90),Z492,Z492⟩,⟨Z1512,Z6856,Z1512,Z1512⟩,⟨Z2871,(R (R Z7738 u98 98) u116 116),Z2871,Z2871⟩,(R Z4858 u96 96)⟩,⟨⟨Z722,Z5777,Z722,Z722⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7058 u98 98),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u63 Z3233 63),Z5072⟩,⟨⟨(R (R (R Z1071 u81 81) u87 87) u117 117),(R Z6292 u122 122),(R (R (R Z1071 u81 81) u87 87) u117 117),(R (R (R Z1071 u81 81) u87 87) u117 117)⟩,⟨Z2122,Z7346,Z2122,Z2122⟩,Z3505,(R (R Z5219 u87 87) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18982 ok18982)
